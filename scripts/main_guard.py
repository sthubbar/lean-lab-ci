#!/usr/bin/env python3
"""Pre-push guard for main, run by .githooks/pre-push. Git feeds one line a ref: local_ref local_sha remote_ref remote_sha.
Compares the tree about to become main with the tree main holds now, and refuses the push when the change looks like an accident.
Why: on 2026-11-11 a push from a scratch clone with an empty index, 4fa95d4d3, was a valid fast forward that deleted 27674 files.
Always refused: deleting main, a push that is not a fast forward, a repository copied or cloned inside this one.
Refused unless LEANLAB_BULK_OK=1: more than MAX_DELETED lost files or more than MAX_CHANGED added or edited files. A file moved without
an edit is neither lost nor changed, however many move. Going back to the tree of a recent commit may restore any number of files.
Switched on for cloud sessions by .claude/hooks/session-start.sh. A session opened above several repositories does not run that hook.
Not seen: writes through the GitHub API, which is how gate_merge.py and claim_unit.py work, --no-verify, and a stale index that undoes
fewer files than the limits."""
import collections, os, subprocess, sys
MAX_DELETED, MAX_CHANGED = 25, 400
ZERO = "0" * 40
NOWIN = 0x08000000 if os.name == "nt" else 0  # no console window, should it ever run on Windows

def git(*a):
    r = subprocess.run(["git", *a], capture_output=True, timeout=300, creationflags=NOWIN)
    return r.returncode, r.stdout.decode("utf-8", "replace")

def changes(old, new):
    """(status, new mode, old blob, new blob, path) for every path that differs."""
    rc, o = git("diff", "--raw", "--no-renames", "--no-abbrev", "-z", old, new)
    if rc: raise SystemExit("MAIN GUARD: git diff failed, push refused")
    f = o.split("\0")
    return [(h.split()[4][0], h.split()[1], h.split()[2], h.split()[3], p) for h, p in zip(f[0::2], f[1::2])]

def nested(p):
    if "/old/" in "/" + p: return False  # retiring a stray copy is allowed
    return p.startswith("lean-lab/") or "/LeanLab/LeanLab/" in p or p.endswith("/LeanLab/lean-toolchain")

def judge(new, old):
    """Why the push must stop, or an empty string."""
    if new == ZERO: return "it deletes main"
    if git("cat-file", "-e", old + "^{commit}")[0]: return "main has moved; fetch origin main and merge it first"
    if git("merge-base", "--is-ancestor", old, new)[0]: return "it is not a fast forward and would discard commits on main"
    ch = changes(old, new)
    links = [p for st, mode, a, b, p in ch if mode == "160000"]
    if links: return f"it adds a clone inside the repository, {links[0]}"
    # a blob that leaves one path and arrives at another is a move; each arrival cancels one departure
    came = collections.Counter(b for st, mode, a, b, p in ch if st == "A")
    left = collections.Counter(a for st, mode, a, b, p in ch if st == "D")
    moved = came & left; m1, m2 = moved.copy(), moved.copy(); gone, fresh = [], []
    for st, mode, a, b, p in ch:
        if st == "D":
            if m1[a]: m1[a] -= 1
            else: gone.append(p)
        elif st == "A" and m2[b]: m2[b] -= 1
        else: fresh.append((st, p))
    copies = [p for st, p in fresh if st == "A" and nested(p)]
    if copies: return f"it adds {len(copies)} files of a repository copied inside itself, first {copies[0]}"
    if os.environ.get("LEANLAB_BULK_OK") == "1": return ""
    how = ". If Steve ordered this bulk change, set LEANLAB_BULK_OK=1 for this one push"
    if len(gone) > MAX_DELETED: return f"it deletes {len(gone)} files, first {gone[0]}{how}"
    if len(fresh) > MAX_CHANGED:
        trees = git("log", "-50", "--format=%T", old)[1].split()
        if git("rev-parse", new + "^{tree}")[1].strip() not in trees: return f"it adds or edits {len(fresh)} files{how}"
    return ""

def main():
    for line in sys.stdin:
        f = line.rsplit(None, 3)  # a local ref such as :/some words holds spaces
        if not line.strip(): continue
        if len(f) != 4: sys.exit("MAIN GUARD: cannot read the push, refused")
        if f[2] != "refs/heads/main" or f[3] == ZERO: continue
        why = judge(f[1], f[3])
        if why: sys.exit(f"MAIN GUARD: push to main refused, {why}.")

if __name__ == "__main__": main()
