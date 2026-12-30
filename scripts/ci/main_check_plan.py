#!/usr/bin/env python3
"""MAIN CHECK PLAN, lrefresh 20261230, manager item 1 of 12-30. Used by main-check.yml on the runner and by main_check_watch.py on the PC.
WHY: a folder build cut at the 350 minute job limit reads as cancelled on GitHub, so the whole run read as cancelled, its finished folders were thrown
away, the next run diffed from an older main and grew, 12, 21, 32 folders, and the cut folder began again from nothing.
RULE: a folder has a verdict only if its build ended by itself. Cut, cancelled, never started or no toolchain is NONE, never a pass and never a break.
  main_check_plan.py plan BEFORE AFTER   print folders=[...] for the build matrix: changed since the last read run, plus its folders without a verdict
  main_check_plan.py build FOLDER MIN S  build it for at most MIN minutes in stage S, build or finish; cut or killed without a Lean error keeps it for finish
  main_check_plan.py left                print folders=[...] of this run whose build was cut and kept, for the finish matrix"""
import json, os, re, subprocess, sys, urllib.request
KEPT = "Keep the unfinished build"; BUILD = "Build the folder"
def verdicts(jobs):
    """folder -> OK, FAIL or NONE, from a run's jobs; a finish job overrides its build job"""
    out = {}
    for stage in ("build", "finish"):
        for j in jobs:
            m = re.fullmatch(stage + r" \((\S+)\)", j["name"])
            if not m: continue
            st = {s["name"]: s.get("conclusion") for s in j.get("steps") or []}
            c = j.get("conclusion")
            if st.get(KEPT) not in (None, "skipped"): v = "NONE"
            elif c == "success": v = "OK"
            elif c == "failure" and st.get(BUILD) == "failure": v = "FAIL"
            else: v = "NONE"
            out[m.group(1)] = v
    return out
def picked(r):
    """a run started by hand for named folders covers no main"""
    return (r.get("display_title") or "").startswith("main-check picked")
def last_read(runs, jobs_of):
    """newest completed run of main whose plan job finished and that covers its main: (run, verdicts) or (None, {})"""
    for r in runs:
        if r["status"] != "completed" or r["conclusion"] not in ("success", "failure", "cancelled") or picked(r): continue
        js = jobs_of(r["id"])
        if not any(j["name"] == "plan" and j.get("conclusion") == "success" for j in js): continue
        v = verdicts(js)
        # cancelled before GitHub made the folder jobs: it covered nothing, look further back
        if r["conclusion"] == "cancelled" and not v: continue
        return r, v
    return None, {}
def _api(p):
    q = urllib.request.Request(f"https://api.github.com/repos/{os.environ['GITHUB_REPOSITORY']}/{p}", headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(q, timeout=60) as x: return json.load(x)
def jobs_of(rid):
    out = []
    for pg in range(1, 5):
        js = _api(f"actions/runs/{rid}/jobs?per_page=100&page={pg}")["jobs"]; out += js
        if len(js) < 100: break
    return out
def git(*a):
    p = subprocess.run(["git", *a], capture_output=True, text=True); return p.returncode, p.stdout
def plan(before, after):
    say = lambda s: print(s, file=sys.stderr, flush=True)
    carry = []
    r, v = last_read(_api("actions/workflows/main-check.yml/runs?branch=main&status=completed&per_page=50")["workflow_runs"], jobs_of)
    if r:
        last = r["head_sha"]; carry = [f for f, x in v.items() if x == "NONE"]
        if before != last and git("merge-base", "--is-ancestor", last, before or after)[0] == 0: say(f"MAIN CHECK folding in pushes since {last}"); before = last
        say(f"MAIN CHECK last read run {r['id']} {r['conclusion']}, folders without a verdict: {' '.join(carry) or 'none'}")
    if not before or git("cat-file", "-e", before + "^{commit}")[0]: before = git("rev-parse", after + "^")[1].strip()
    ch = git("diff", "--name-only", before, after, "--", "LeanLab/LeanLab")[1].split() if before else []
    fs = {l.split("/")[2] for l in ch if l.count("/") >= 3 and l.endswith(".lean") and "/old/" not in l} | set(carry)
    fs = [f for f in sorted(fs) if os.path.isdir(os.path.join("LeanLab/LeanLab", f))]
    # folders without a verdict last time go first, so a run that dies early still settles them
    fs.sort(key=lambda f: (f not in carry, f)); fs = fs[:250]
    say(f"MAIN CHECK {before}..{after} folders: {fs}"); return fs
def left():
    a = _api(f"actions/runs/{os.environ['GITHUB_RUN_ID']}/artifacts?per_page=100")["artifacts"]
    return sorted({x["name"][len("kept-"):] for x in a if x["name"].startswith("kept-")})
def build(f, minutes, stage):
    """exit 0 built, 1 broken; a cut or killed build is no verdict: exit 0 with output cut=1, and the steps after it say so. A module that failed before a cut in
    the finish stage is a real break: exit 1 with a CUT line, so the reader keeps the older rows of modules it did not reach."""
    import signal, threading
    mods = []
    for dp, dn, fn in os.walk(os.path.join("LeanLab/LeanLab", f)):
        dn[:] = [d for d in dn if d not in ("old", "build")]
        # a path with a hyphen is no Lean module, lrefresh 20261119T1150Z
        mods += [os.path.relpath(os.path.join(dp, x), "LeanLab")[:-5].replace(os.sep, ".") for x in fn if x.endswith(".lean")]
    mods = sorted(m for m in mods if "-" not in m)
    say = lambda s: print(s, flush=True)
    say(f"MAIN CHECK building {f}: {len(mods)} modules, {stage}, at most {minutes} min")
    q = subprocess.Popen(["lake", "build"] + mods, cwd="LeanLab", stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace", start_new_session=True)
    late, bad, err = [], 0, []
    def stop(): late.append(1); os.killpg(q.pid, signal.SIGKILL)
    t = threading.Timer(float(minutes) * 60, stop); t.daemon = True; t.start()
    for l in q.stdout:
        if l.startswith("\u2714"): continue
        print(l, end="", flush=True)
        if l.startswith("\u2716"): bad += 1
        if "error:" in l and len(err) < 3: err.append(" ".join(l.split())[:200])
    rc = q.wait(); t.cancel()
    cut = bool(late) or (rc != 0 and not err)
    if rc == 0 and not late: v = f"MAIN CHECK OK {f}"
    elif cut and not (stage == "finish" and bad): v = f"MAIN CHECK NO VERDICT {f}: " + (f"cut after {minutes} min" if late else f"lake ended with {rc} and no error line") + ", " + ("kept for the finish job" if stage == "build" else "the next run takes it again")
    else: v = f"MAIN CHECK FAIL {f}: " + " ".join(err)[:400] + (" MAIN CHECK CUT, later modules not reached" if cut else "")
    say(v)
    for k, s in (("GITHUB_STEP_SUMMARY", v), ("GITHUB_OUTPUT", "cut=1" if " NO VERDICT " in v else "cut=0")):
        if os.environ.get(k): open(os.environ[k], "a").write(s + "\n")
    return 1 if " FAIL " in v else 0
if __name__ == "__main__":
    if sys.argv[1] == "build": sys.exit(build(*sys.argv[2:5]))
    pick = [f for f in os.environ.get("PICK", "").replace(",", " ").split() if re.fullmatch(r"[\w.-]+", f)]
    fs = left() if sys.argv[1] == "left" else [f for f in pick if os.path.isdir(os.path.join("LeanLab/LeanLab", f))] if pick else plan(sys.argv[2], sys.argv[3])
    print("folders=" + json.dumps(fs))
