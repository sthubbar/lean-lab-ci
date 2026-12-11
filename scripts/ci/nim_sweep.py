#!/usr/bin/env python3
"""NIM SWEEP, a free proving lane on the public mirror sthubbar/lean-lab-ci. Written by lrefresh 20261210 with Steve live.
Runs in .github/workflows/nim-sweep.yml, one matrix shard per job, so it adds no load to the PC. Kept in scripts/ci/ of the
Lean Lab folder; ci_mirror.py deploys it beside sweep.py, whose site discovery, compile and push helpers it imports.
  nim_sweep.py list N                     print every candidate file and its NIM shard
  nim_sweep.py shard I N OUTDIR RUNID     try up to NIM_SITES sorry sites of shard I of N, write OUTDIR/RUNID-I.json
  nim_sweep.py summary RUNID OUTDIR       read every nim-results/RUNID-*.json on sweep-results, write and push the summary
Per site: one chat request to NVIDIA NIM, the top rung of the model ladder, asking for a Lean 4 tactic block only; the reply
replaces that one sorry token and the copy is compiled with lake env lean. The site is kept only when the copy has no error,
the sorry token is gone and the reply holds no sorry, admit, axiom, native_decide, exact? or apply?. A failed site gets one
more request on the next rung. Pacing is hard: at most NIM_RPM requests a minute per job, 6 by default, since the NIM account
peaks near its 40 a minute limit from the PC lanes. Results use the tactic sweep item format, on branch sweep-results under
nim-results/, which sweep_import.py turns into sweepnim/ branches that the gate judges as lane SWEEP.
Its shard function hashes with a NIM salt and it skips declarations the tactic sweep already closed, so the two lanes
do not split the same files the same way or redo each other's finds."""
import hashlib, json, os, re, sys, time, urllib.error, urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sweep as SW
API = "https://integrate.api.nvidia.com/v1/chat/completions"
# Rungs of RUNS/model_ladder.json, PC side, with the leading nvidia/ dropped; ultra is an OpenClaw name, the API gets high.
RUNGS = [tuple(r.split(":")) for r in os.environ.get("NIM_RUNGS", "mistralai/mistral-large-4-1t-a52b:low,z-ai/glm-5.3-flash:high").split(",") if r]
RPM = int(os.environ.get("NIM_RPM", "6")); MAX_SITES = int(os.environ.get("NIM_SITES", "10"))
DEADLINE = int(os.environ.get("NIM_DEADLINE", "13800"))  # no new site after 230 min of the 300 min job
CTX_CHARS = 40000  # about 12k tokens of file context
BAD = re.compile(r"\bsorry\b|\badmit\b|\baxiom\b|native_decide|exact\?|apply\?|\bset_option\b")
STATS = {"requests": 0, "http429": 0, "http_other": 0, "empty": 0, "tried": 0, "compiled": 0, "closed_sites": 0, "closed_decls": 0}
SENT = []
def say(s): print(s, flush=True)
def summary_line(s):
    say(s); f = os.environ.get("GITHUB_STEP_SUMMARY")
    if f:
        with open(f, "a", encoding="utf-8") as fh: fh.write(s + "\n\n")
def nim_shard(p, n): return int(hashlib.sha1(("nim-sweep:" + p).encode()).hexdigest(), 16) % n
def pace():
    """hard cap: never more than RPM request starts in any 60 s, and at least 60/RPM s apart"""
    while True:
        t = time.time(); recent = [x for x in SENT if t - x < 60]
        gap = (SENT[-1] + 60.0 / RPM - t) if SENT else 0
        if len(recent) < RPM and gap <= 0: break
        time.sleep(max(0.5, gap, (recent[0] + 60 - t) if len(recent) >= RPM else 0))
    SENT.append(time.time())
def ask(model, effort, prompt):
    """one streamed chat request, read the way free_think.py reads NIM: text deltas, or Mistral content chunk lists. Returns text, error"""
    key = os.environ.get("NVIDIA_API_KEY", "")
    if not key: return "", "no NVIDIA_API_KEY"
    body = {"model": model, "messages": [{"role": "user", "content": prompt}], "max_tokens": 32768, "stream": True}
    if effort and effort != "none": body["reasoning_effort"] = effort
    for tries in range(2):
        pace(); STATS["requests"] += 1
        req = urllib.request.Request(API, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + key,
                                     "Content-Type": "application/json", "User-Agent": "Mozilla/5.0 LeanLab nim-sweep"})
        try:
            out, fin, t0 = [], "", time.time()
            with urllib.request.urlopen(req, timeout=300) as r:
                for raw in r:
                    l = raw.decode("utf-8", "replace").strip()
                    if not l.startswith("data:") or l == "data: [DONE]": continue
                    try: c = json.loads(l[5:])
                    except ValueError: continue
                    if c.get("error"): return "", "stream error " + str(c["error"])[:120]
                    for ch in c.get("choices") or []:
                        d = ch.get("delta") or {}; fin = ch.get("finish_reason") or fin
                        if isinstance(d.get("content"), list):
                            out += [p.get("text") or "" for p in d["content"] if p.get("type") == "text"]
                        else: out.append(d.get("content") or "")
                    if time.time() - t0 > 900: return "", "over 15 min, cut"
            txt = "".join(out).strip()
            if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {fin or 'none'}"
            return txt, None
        except urllib.error.HTTPError as e:
            msg = e.read().decode("utf-8", "replace")[:160].replace(key, "KEY")
            if e.code == 429:
                STATS["http429"] += 1; say(f"NIM 429 on {model}, wait 60 s"); time.sleep(60); continue
            STATS["http_other"] += 1; return "", f"HTTP {e.code} {msg}"
        except Exception as e: return "", f"{type(e).__name__} {str(e)[:120]}".replace(key, "KEY")
    return "", "429 twice"
def context(lines, lo, hi, site):
    head = "\n".join(lines[:lo]); dec = list(lines[lo:hi + 1]); dec[site - lo] = dec[site - lo] + "  -- <<< PROVE THIS sorry"
    if len(head) > CTX_CHARS: head = "\n".join(lines[:40])[:6000] + "\n-- ... file text cut ...\n" + head[-(CTX_CHARS - 6000):]
    return head, "\n".join(dec)
def prompt_for(path, lines, lo, hi, site, kind, prev):
    head, dec = context(lines, lo, hi, site)
    p = (f"You are proving one goal in a Lean 4 file that uses Mathlib. File {path}.\n\nFile text before the declaration:\n```lean\n{head}\n```\n\n"
         f"The declaration, the marked sorry is the one to replace:\n```lean\n{dec}\n```\n\n"
         "Reply with ONLY a Lean 4 tactic block that proves the goal at the marked sorry, inside one ```lean code block, with no `by` "
         "at the start and no other text. Never use sorry, admit, axiom, native_decide, exact?, apply? or set_option. "
         "Do not restate the theorem. Use only names from Mathlib and the file above.")
    if prev: p += f"\n\nAn earlier attempt failed with this Lean error, avoid it:\n{prev[:1500]}"
    return p
def extract(txt):
    m = re.findall(r"```(?:lean4?|)\s*\n(.*?)```", txt, re.S)
    t = (m[-1] if m else txt).strip("\n")
    t = re.sub(r"^\s*by\s*\n", "", t); t = re.sub(r"^\s*by\s+", "", t) if "\n" not in t.strip() else t
    ls = [l.rstrip() for l in t.split("\n") if l.strip()]
    if not ls: return None
    base = min(len(l) - len(l.lstrip()) for l in ls)
    return [l[base:] for l in ls]
def substitute(line, col, kind, tac):
    """new text for the site line; one line tactic stays inline as sweep.put does, more lines go below at a deeper indent"""
    after = line[col + 5:]
    if len(tac) == 1: return line[:col] + ("by " if kind == "term" else "") + tac[0] + after
    if after.strip(): return None
    pre = line[:col].rstrip() if kind != "block" else ""
    ind = (len(line) - len(line.lstrip()) + 2) if kind != "block" else col
    if kind == "block": return "\n".join(" " * ind + t for t in tac)
    return pre + (" by" if kind == "term" else "") + "\n" + "\n".join(" " * ind + t for t in tac)
def tactic_closed():
    """declarations the tactic sweep already closed, read from its results on sweep-results, so this lane does not redo them"""
    got = set()
    if SW.git("fetch", "-q", "--depth", "1", "origin", "+refs/heads/sweep-results:refs/remotes/origin/sweep-results")[0]: return got
    for nm in SW.git("ls-tree", "--name-only", "refs/remotes/origin/sweep-results", "results/")[1].split():
        if not re.match(r"results/\d+-\d+\.json$", nm): continue
        try: j = json.loads(SW.git("show", f"refs/remotes/origin/sweep-results:{nm}")[1])
        except ValueError: continue
        got |= {(x["file"], x["declaration"]) for x in j.get("items", [])}
    return got
def try_site(path, lines, ds, base_ok, i, site, tmp):
    col, kind, d = site; lo, hi = SW.dec_range(ds, d, len(lines)); prev = None
    for r, (model, effort) in enumerate(RUNGS[:2]):
        txt, err = ask(model, effort, prompt_for(path, lines, lo, hi, i, kind, prev))
        tag = f"{model.split('/')[-1]} {effort}"
        if err: prev = None; summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} no answer, {err}"); continue
        tac = extract(txt)
        if not tac or any(BAD.search(t) for t in tac):
            prev = "the reply was empty or used a banned word"; summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} banned or empty reply"); continue
        new = substitute(lines[i], col, kind, tac)
        if new is None: summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} multi line reply at an inline site"); prev = "reply must be one line here"; continue
        trial = list(lines); trial[i] = new
        cp = os.path.join(tmp, "Nim_" + re.sub(r"\W", "_", path) + ".lean"); os.makedirs(tmp, exist_ok=True)
        open(cp, "w", encoding="utf-8").write("\n".join(trial))
        m = SW.compile_(cp)
        if m is None: summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} compile over the cap"); prev = "compile timed out"; continue
        errs = [tx for ln, sv, tx in m if sv == "error"]
        if errs:
            prev = " ".join(errs[0].split()); summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} error, {prev[:160]}"); continue
        STATS["compiled"] += 1
        nds = SW.decls(SW.mask("\n".join(trial).split("\n")))
        closed = not any(ln - 1 == d[0] or (SW.owner(nds, ln - 1) or (None,))[0] == d[0] for ln, sv, tx in m if sv == "warning" and SW.SORRY.search(tx))
        summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} COMPILED, site closed, declaration {'closed' if closed else 'still has other sorry'}")
        return {"folder": path.split("/")[2], "file": path, "declaration": d[2], "tactic": f"nim {tag}", "line": i + 1,
                "old": lines[i], "new": new, "lane": "nim-sweep", "declaration_closed": closed, "rung": r + 1}
    return None
def shard(i, n, outdir, run):
    os.makedirs(outdir, exist_ok=True); sha = SW.git("rev-parse", "HEAD")[1]; T0 = time.time()
    if not os.environ.get("NVIDIA_API_KEY"):
        summary_line(f"NIM SWEEP NO KEY shard {i}: secret NVIDIA_API_KEY is not set on this repo, nothing tried"); return None
    done_by_tactic = tactic_closed()
    files = [p for p in SW.lean_files() if nim_shard(p, n) == i]
    files = [p for p in files if "sorry" in open(p, encoding="utf-8", errors="replace").read()]
    slot = time.strftime("%Y%m%d%H", time.gmtime())  # rotate the file order each run, so runs walk different files
    files.sort(key=lambda p: hashlib.sha1((slot + p).encode()).hexdigest())
    say(f"NIM SHARD {i} of {n}: {len(files)} files with sorry, mirror {sha[:10]}, rungs {RUNGS[:2]}, {RPM} req/min, up to {MAX_SITES} sites")
    items, per = [], []
    def write():
        res = {"run_id": run, "shard": i, "shards": n, "mirror_sha": sha, "lane": "nim-sweep", "items": items, "files": per,
               "summary": dict(STATS, files=len(per), declarations_closed=len({(x["file"], x["declaration"]) for x in items if x["declaration_closed"]}),
                               sites=len(items), skipped=sum(1 for x in per if x["result"].startswith("SKIP")), seconds=int(time.time() - T0))}
        f = os.path.join(outdir, f"{run}-{i}.json"); json.dump(res, open(f, "w"), indent=1); return f
    for p in files:
        if STATS["tried"] >= MAX_SITES or time.time() - T0 > DEADLINE: break
        lines = open(p, encoding="utf-8").read().split("\n")
        if len(lines) > SW.MAX_LINES: continue
        S, ds = SW.sites(lines)
        S = {k: v for k, v in S.items() if (p, v[2][2]) not in done_by_tactic}
        if not S: continue
        s0 = time.time(); ok, why = SW.build_imports(lines)
        if not ok: per.append({"file": p, "result": f"SKIP imports failed: {why}"}); summary_line(f"NIM FILE {p}: SKIP imports, {why[:120]}"); continue
        base = SW.compile_(p)
        if base is None or any(sv == "error" for ln, sv, tx in base):
            per.append({"file": p, "result": "SKIP base compile has errors or hit the cap"}); summary_line(f"NIM FILE {p}: SKIP base compile errors or cap"); continue
        W0 = SW.warned(base, ds); S = {k: v for k, v in S.items() if v[2][0] in W0}; got = 0
        for k, site in sorted(S.items()):
            if STATS["tried"] >= MAX_SITES or time.time() - T0 > DEADLINE: break
            STATS["tried"] += 1
            try: x = try_site(p, lines, ds, True, k, site, os.path.join(outdir, "tmp"))
            except Exception as e: x = None; summary_line(f"NIM SITE {p} line {k + 1}: ERROR {type(e).__name__} {str(e)[:160]}")
            if x:
                items.append(x); got += 1; STATS["closed_sites"] += 1
                break  # one closed site per file per run: a second edit would need the first in place
        per.append({"file": p, "result": f"{got} sites closed", "seconds": int(time.time() - s0)}); write()
    STATS["closed_decls"] = len({(x["file"], x["declaration"]) for x in items if x["declaration_closed"]})
    f = write()
    summary_line(f"NIM RESULT shard {i}: tried {STATS['tried']} sites, compiled {STATS['compiled']}, closed {STATS['closed_sites']} sites and "
                 f"{STATS['closed_decls']} declarations, {STATS['requests']} requests, {STATS['http429']} 429s, {STATS['http_other']} other HTTP errors, "
                 f"{STATS['empty']} empty, {int(time.time() - T0)} s")
    return f
def summary(run, outdir):
    os.makedirs(outdir, exist_ok=True)
    if SW.git("fetch", "-q", "--depth", "1", "origin", "+refs/heads/sweep-results:refs/remotes/origin/sweep-results")[0]: say("NIM SUMMARY no sweep-results branch"); return 0
    names = [x for x in SW.git("ls-tree", "--name-only", "refs/remotes/origin/sweep-results", "nim-results/")[1].split() if re.match(rf"nim-results/{run}-\d+\.json$", x)]
    tot = {"run_id": run, "lane": "nim-sweep", "shards_reported": 0, "closed": []}
    for nm in sorted(names):
        try: j = json.loads(SW.git("show", f"refs/remotes/origin/sweep-results:{nm}")[1])
        except ValueError: continue
        tot["shards_reported"] += 1
        for k, v in j["summary"].items():
            if isinstance(v, int): tot[k] = tot.get(k, 0) + v
        tot["closed"] += [f"{x['file']} {x['declaration']} line {x['line']} by {x['tactic']}" for x in j["items"]]
    f = os.path.join(outdir, f"{run}-summary.json"); json.dump(tot, open(f, "w"), indent=1)
    say(f"NIM RUN {run}: " + ", ".join(f"{k} {v}" for k, v in tot.items() if isinstance(v, int)))
    for c in tot["closed"]: say("- " + c)
    if not tot["shards_reported"]: return 0
    return SW.push(f, f"nim-results/{run}-summary.json", f"nim sweep summary {run}")
if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["list"]:
        for p in SW.lean_files():
            if "sorry" in open(p, encoding="utf-8", errors="replace").read(): say(f"{nim_shard(p, int(a[1]))}\t{p}")
    elif a[:1] == ["shard"]: shard(int(a[1]), int(a[2]), a[3], a[4])
    elif a[:1] == ["push"]: sys.exit(SW.push(a[1], a[2], "nim sweep " + a[2]))
    elif a[:1] == ["summary"]: sys.exit(summary(a[1], a[2]))
    else: print(__doc__)
