#!/usr/bin/env python3
"""BUILT CACHE, lrefresh 20261231, escalation 639f8f9704aa. Runs on the lean-lab-ci runner, in lean-gate.yml and main-check.yml.
WHY: GitHub keeps 10 GB of caches per repository and the ten nightly groups are about 30 GB, so on 12-31 only g7, g8 and g9 were left. A BS2022GRH branch, group 3,
started from the g8 cache, compiled 836 modules from nothing and was cut at the 350 minute limit twice; with its own group the same folder took 834 s on 12-29.
RULE: the nightly also uploads each group's compiled modules as artifact built-gN, which has no such limit. A job whose own group is not in the cache takes the newest one.
  built_cache.py get gN- MATCHED_KEY   put the newest built-gN in LeanLab/.lake/build, unless MATCHED_KEY is already of that group. Never fails the job."""
import json, os, re, shutil, subprocess, sys, urllib.request
def newest(arts):
    # only the nightly of main writes these; an artifact of the same name from a branch run is not taken
    a = [x for x in arts if not x.get("expired") and (x.get("workflow_run") or {}).get("head_branch") == "main"]
    return max(a, key=lambda x: x["created_at"]) if a else None
def get(g, matched):
    m = re.fullmatch(r"g(\d+)-?", g or "")
    if not m: return "BUILT CACHE no group for this folder, nothing to do"
    if f"-g{m.group(1)}-" in (matched or ""): return f"BUILT CACHE own group g{m.group(1)} came from the cache"
    name = f"built-g{m.group(1)}"; repo = os.environ["GITHUB_REPOSITORY"]; tmp = os.path.join(os.environ["RUNNER_TEMP"], "built")
    q = urllib.request.Request(f"https://api.github.com/repos/{repo}/actions/artifacts?name={name}&per_page=30", headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"], "Accept": "application/vnd.github+json"})
    with urllib.request.urlopen(q, timeout=60) as x: a = newest(json.load(x)["artifacts"])
    if not a: return f"BUILT CACHE COLD no {name} kept, the build starts from another group"
    run = str(a["workflow_run"]["id"]); os.makedirs(tmp, exist_ok=True)
    subprocess.run(["gh", "run", "download", run, "-R", repo, "-n", name, "-D", tmp], check=True, timeout=900)
    new = os.path.join(tmp, "new"); os.makedirs(new, exist_ok=True)
    subprocess.run(["bash", "-o", "pipefail", "-c", 'zstd -dc "$0" | tar -C "$1" -xf -', os.path.join(tmp, "built.tar.zst"), new], check=True, timeout=1200)
    if not os.path.isdir(os.path.join(new, "build")): return f"BUILT CACHE COLD {name} of run {run} holds no build folder"
    here = "LeanLab/.lake/build"; os.makedirs("LeanLab/.lake", exist_ok=True)
    if os.path.isdir(here): shutil.move(here, os.path.join(tmp, "other-group"))
    shutil.move(os.path.join(new, "build"), here)
    return f"BUILT CACHE RESTORED {name} of run {run}, {a['size_in_bytes'] // 10**6} MB, {a['created_at']}"
if __name__ == "__main__":
    try: print(get(sys.argv[2], sys.argv[3] if len(sys.argv) > 3 else ""), flush=True)
    except Exception as e: print("BUILT CACHE COLD", type(e).__name__, str(e)[:200], flush=True)
