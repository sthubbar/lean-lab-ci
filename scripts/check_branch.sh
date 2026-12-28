#!/bin/bash
# Lean Lab self-check, run by every agent before it publishes a branch.
# Usage: bash scripts/check_branch.sh <Folder>[,<Folder2>] <TAG>
#   Two folders joined by a comma are checked together, added 2026-10-22 by lean-jules for Steve: the old version treated "A,B" as one folder.
#   <Folder> is the folder under LeanLab/LeanLab, for example Ternary78
#   <TAG> is the agent and task, for example GEMINI-task01 or CODEX-task09
# Writes LeanLab/LeanLab/<Folder>/build/<TAG>-CHECK.txt and prints PASS or FAIL.
# Added 2026-10-21 by Steve with Claude, so reviewers read one file instead of redoing the work.
set -uo pipefail
FOLDER="${1:?folder}"; TAG="${2:?tag}"
# ROOT, lrefresh 20261121T0500Z: the repository the caller stands in, so a copy run from /tmp checks the caller's worktree;
# the old path-based root became / for such a copy, a gap the Helfgott burst hit 11-20. CHECK_ROOT overrides.
ROOT="${CHECK_ROOT:-$(git rev-parse --show-toplevel 2>/dev/null || (cd "$(dirname "$0")/.." && pwd))}"; cd "$ROOT"
export PATH="$HOME/.elan/bin:$PATH"
FOLDER=$(echo "$FOLDER" | tr -d " " | sed -E "s#(^|,)(\./)?(LeanLab/)*#\1#g; s#/(,|$)#\1#g"); F1="${FOLDER%%,*}"
OUT="LeanLab/LeanLab/$F1/build/$TAG-CHECK.txt"; mkdir -p "$(dirname "$OUT")"
git fetch -q origin main 2>/dev/null
# CHECK_BASE override, lrefresh 2026-10-29 on lmerge findings 10-24 and 10-25: an audit on a worktree of new main found no
# changed files and passed empty. Audits run: CHECK_BASE=<pre-run main sha> bash scripts/check_branch.sh <Folder> GATE-AUDIT
BASE="${CHECK_BASE:-$(git merge-base HEAD origin/main 2>/dev/null || git merge-base HEAD main 2>/dev/null || echo "")}"
python3 -I - "$FOLDER" "$TAG" "$BASE" "$OUT" <<'PY'
import subprocess, sys, re, os, tempfile, time
from shlex import quote  # a file name from a branch never reaches the shell unquoted, D9 6a
folder, tag, base, out = sys.argv[1:5]
prefix = tag.split("-")[0]
R = []; fails = 0
def rep(ok, msg):
    global fails
    if ok is False: fails += 1
    R.append(("PASS " if ok is True else "FAIL " if ok is False else "WARN ") + msg)
def sh(cmd, cwd=None, timeout=3600, serial=False):
    # SERIAL BY ENVIRONMENT, project thread 20261227: "LEAN_NUM_THREADS=1 lake build" is not a command in the Windows cmd.exe, so on the PC every
    # serial retry printed "operable program or batch file", hid the real build error, and the pre-gate of free_tick.py let the branch through.
    # over the limit the whole process group ends and the caller sees exit 124; before, the exception ended this script with no RESULT line
    p = subprocess.Popen(cmd, shell=True, cwd=cwd, env=dict(os.environ, LEAN_NUM_THREADS="1") if serial else None, stdout=subprocess.PIPE, stderr=subprocess.PIPE, encoding="utf-8", errors="replace", start_new_session=os.name != "nt", creationflags=0x08000000 if os.name == "nt" else 0)
    try: o, e = p.communicate(timeout=timeout); return p.returncode, o + e
    except subprocess.TimeoutExpired:
        if os.name == "nt": p.kill()
        else: os.killpg(p.pid, 9)
        o, e = p.communicate(); return 124, o + e + f"\nstopped, over {timeout} s"
if not base:
    rep(False, "no merge base with origin/main; run git fetch origin main first"); base = "HEAD~1"
_, files = sh(f"git diff --name-only --no-renames {base} HEAD"); _, wt = sh("git status --porcelain -uall")
changed = sorted(set(f for f in files.split() if f) | set(l[3:].strip() for l in wt.splitlines() if l[3:].strip())); changed = [f for f in changed if f != out]
mines = tuple(f"LeanLab/LeanLab/{x}/" for x in folder.split(",") if x); mine = mines
outside = [f for f in changed if not f.startswith(mine) and f != "LOG.md"]
rep(not outside, "only your folder and LOG.md changed" + ("" if not outside else ": outside files " + ", ".join(outside)))
# LOG SIZE, job D1 20261225: 66 of the 917 logs main gained in 14 days were over a million bytes. A WARN, since no worker prompt says it yet.
biglogs = [f"{f} {os.path.getsize(f)} bytes" for f in changed if f.endswith((".log", ".jsonl")) and "/old/" not in f and os.path.exists(f) and os.path.getsize(f) > 1000000]
rep(True if not biglogs else None, "no log or jsonl over 1000000 bytes" + ("" if not biglogs else ": " + ", ".join(biglogs) + "; commit a trimmed receipt, rule LOG SIZE in AGENTS.md"))
binaries = [f for f in changed if re.search(r"\.(pdf|zip|tar|gz|png|jpg|djvu|ps)$", f, re.I)]
rep(not binaries, "no downloads or binaries committed" + ("" if not binaries else ": " + ", ".join(binaries)))
_, st = sh("git status --porcelain -uall"); st = "\n".join(l for l in st.splitlines() if not l.endswith(os.path.basename(out))); rep(not st.strip(), "everything committed" if not st.strip() else "uncommitted changes remain, commit before publishing")
leans = [f for f in changed if f.endswith(".lean") and f.startswith(mine) and os.path.exists(f)]
def read(f): return open(f, encoding="utf-8", errors="replace").read()
def sorries(text): return len(re.findall(r"\bsorry\b", re.sub(r"--[^\n]*|/-.*?-/", "", text, flags=re.S)))
before = after = 0
for f in leans:
    after += sorries(read(f))
    rc, old = sh(f"git show {quote(base + ':' + f)}"); before += sorries(old) if rc == 0 else 0
# OPEN DECLARATIONS, job D4 20261225: a declaration that holds sorry is judged by name and by its own doc comment. Before, a second sorry
# borrowed the LEAF comment of the theorem above it, a sorry in a def or instance was not seen, and closing one sorry paid for a new one.
MOD = r"(?:(?:public|meta|private|protected|noncomputable|nonrec|local|scoped|unsafe|partial)\s+)*"
IN = r"(?:(?:open|omit|include|set_option)\b[^\n]*?\bin\s+)*"
LOOSE = re.compile(r"(?<![\w.'`])(?:theorem|lemma|def|abbrev|instance|example|opaque)[ \t]+([^\s:({\[]*)")
DEC = re.compile(r"^[ \t]*" + IN + r"(?:@\[[^\]]*\]\s*)*" + MOD + r"(theorem|lemma|def|abbrev|instance|example|structure|class|opaque|inductive)\b[ \t]*([^\s:({\[]*)", re.M)
def blank(t): return re.sub(r"--[^\n]*|/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m.group()), t, flags=re.S)
def scan(t):
    """kind, short name, own doc comment, code with comments blanked, for each declaration."""
    b = blank(t); ms = list(DEC.finditer(b)); o = []
    for i, m in enumerate(ms):
        head = t[:m.start()].rstrip(); d = head.rfind("/--") if head.endswith("-/") else -1
        doc = head[d:] if d != -1 and head.find("-/", d) == len(head) - 2 else ""
        o.append((m.group(1), m.group(2).split(".")[-1], doc, b[m.start():ms[i + 1].start() if i + 1 < len(ms) else len(b)]))
    return o
def unread(t):
    """Declarations DEC does not see, such as section theorem x on one line: no rule below would judge them. Main has none."""
    b = blank(t); seen = {m.start(1) for m in DEC.finditer(b)}
    line = lambda m: b[b.rfind("\n", 0, m.start()) + 1:m.start()]
    return [m.group(1) or "unnamed" for m in LOOSE.finditer(b) if m.start() not in seen and line(m).count("[") == line(m).count("]") and line(m).count('"') % 2 == 0]
def is_open(x): return bool(re.search(r"\bsorry\b", x[3]))
base_decl = {f: scan(o) for f in leans for rc, o in [sh(f"git show {quote(base + ':' + f)}")] if rc == 0}
was = {x[1] for v in base_decl.values() for x in v}; was_open = {x[1] for v in base_decl.values() for x in v if is_open(x)}
hidden = [f"{n} in {f}" for f in leans for n in unread(read(f))]
rep(not hidden, "every declaration starts its own line" + ("" if not hidden else ": the checks cannot read " + ", ".join(hidden[:8])))
# DECOMPOSE rule, Steve live 2026-10-27 via lrefresh: new sorries are allowed only in NEW files and only on
# theorems whose doc comment starts with LEAF; an existing file may never gain a sorry.
new_files = [f for f in leans if sh(f"git cat-file -e {quote(base + ':' + f)}")[0] != 0]
leaf_new = bad_new = 0; bo = ao = 0
for f in leans:
    tx = read(f); had = [x[1] for x in base_decl.get(f, []) if is_open(x)]  # open in this same file before, each name as often as it was open
    for x in scan(tx):
        if not is_open(x): continue
        if x[1] in had: had.remove(x[1]); continue
        if f in new_files and x[0] in ("theorem", "lemma") and re.match(r"/--\s*LEAF", x[2]): leaf_new += 1
        else: bad_new += 1
    if f not in new_files:
        ao += sorries(tx); rc, old_t = sh(f"git show {quote(base + ':' + f)}"); bo += sorries(old_t) if rc == 0 else 0
rep(ao <= bo and bad_new == 0, f"sorry count in changed files {before} before, {after} after; existing files {bo} to {ao}; new files {leaf_new} LEAF sorries allowed, {bad_new} sorries not marked LEAF, or new in an existing file")
# DEPENDENTS, job D4 20261225: a changed or removed definition was built in its own file only, so what other files prove about it was never
# rechecked. When a non-theorem declaration of an existing file changed, every file that imports it, at any depth, is built too.
def rest(v): return {" ".join(re.split(r"\n[ \t]*(?:noncomputable[ \t]+)?(?:section|namespace|end)\b", x[3])[0].split()) for x in v if x[0] not in ("theorem", "lemma", "example")}
def lake(mods, timeout=3600):
    """lake build, and once more on one thread when it ran out of memory"""
    c = "lake build " + " ".join(map(quote, mods)); rc, log = sh(c, cwd="LeanLab", timeout=timeout)
    if rc and re.search(r"\b137\b|Killed|out of memory|signal 9|SIGKILL", log): rc, log = sh(c, cwd="LeanLab", timeout=timeout, serial=True)
    return rc, log
def broken_before(mods):
    """The modules that do not build at the base either. Only on a CI runner, since it puts the base files in place for a while."""
    if not os.environ.get("CI"): return set()
    now = {f: open(f, "rb").read() for f in leans}
    try:
        for f in leans:
            if f in base_decl: open(f, "wb").write(subprocess.run(["git", "show", f"{base}:{f}"], capture_output=True).stdout)
        return {m for m in mods if lake([m])[0]}
    finally:
        for f, t in now.items(): open(f, "wb").write(t)
todo = [f for f in base_decl if rest(base_decl[f]) - rest(scan(read(f)))]; deps = []; front = list(todo)
if todo:
    _, imp = sh("git grep -E -e '^ *(public +)?import +LeanLab' HEAD -- 'LeanLab/LeanLab/*.lean'"); up = {}
    for l in imp.splitlines():
        m = re.match(r"HEAD:(.*?\.lean): *(?:public +)?import +(\S+)", l)
        if m and "/old/" not in m.group(1): up.setdefault(m.group(2), []).append(m.group(1))
    while front:
        for q in up.get("LeanLab." + front.pop(0)[len("LeanLab/LeanLab/"):-5].replace("/", "."), []):
            if q not in deps and q not in leans: deps.append(q); front.append(q)  # nearest first
    cap = int(os.environ.get("CHECK_DEPS_MAX", "200"))
    dm = ["LeanLab." + q[len("LeanLab/LeanLab/"):-5].replace("/", ".") for q in deps]
    if len(dm) > cap: rep(None, f"{len(dm)} files import a changed definition, the nearest {cap} are built here, the nightly main build covers the rest"); dm = dm[:cap]
    rc, log = lake(dm, 10800) if dm else (0, "")
    if rc:
        lost = [m for m in dm if re.search(r"^- " + re.escape(m) + r"$", log, re.M)]; old = broken_before(lost)
        if lost and set(lost) <= old: rc = 0; rep(None, "already broken before this branch: " + ", ".join(sorted(old))[:400])
    rep(rc == 0, f"{len(dm)} files that import a changed definition build, exit {rc}" + ("" if rc == 0 else ": " + " | ".join([l for l in log.splitlines() if "error" in l][:3] or log.strip().splitlines()[-1:])[:400]))
names = []; late = []
for f in leans:
    mod = "LeanLab." + f[len("LeanLab/LeanLab/"):-5].replace("/", ".")
    serial = os.environ.get("CHECK_SERIAL") == "1"
    rc, log = sh(f"lake build {quote(mod)}", cwd="LeanLab", serial=serial)
    # TIME LIMIT RETRY, lrefresh 20261227T1310Z: on CI SchoenfeldThetaBlocksZ3v8 hit the 3600 s limit and 20 closures were turned back for it alone. What lake
    # finished is kept, so one more run goes on from there. The build still has to pass.
    if rc == 124 and os.environ.get("CI"): rc, log = sh(f"lake build {quote(mod)}", cwd="LeanLab", serial=serial); log = "second run after the time limit. " + log
    # OOM RETRY, lrefresh 2026-10-29 on lmerge findings: big certificate modules, MuStar55Cert and Akeno2026, were killed
    # with exit 137 on 7 GB. Lake 4.35 has no -j; LEAN_NUM_THREADS=1 builds one module at a time, single-threaded, tested 2026-10-29.
    if rc != 0 and not serial and re.search(r"\b137\b|Killed|out of memory|signal 9|SIGKILL", log):
        rc, log = sh(f"lake build {quote(mod)}", cwd="LeanLab", serial=True); log = "OOM retry, serial build. " + log
    # LATE BUILD, project thread 20261228: claude/opus-wave-wirb was refused because its first module, SchoenfeldThetaBlocksZ3v8, ran out of time twice, though a later
    # module of the same branch that imports it then built. A module still out of time on CI is asked for once more after the others, when lake keeps what they built.
    if rc == 124 and os.environ.get("CI"): late.append(mod)
    else: rep(rc == 0, f"lake build {mod} exit {rc}" + ("" if rc == 0 else ": " + log.strip().splitlines()[-1][:200] if log.strip() else ""))
    ns = []; text = re.sub(r"/-.*?-/", "", read(f), flags=re.S)
    for line in text.splitlines():
        m = re.match(r"\s*namespace\s+(\S+)", line)
        if m: ns.append(m.group(1)); continue
        m = re.match(r"\s*end\s+(\S+)\s*$", line)
        if m and ns and ns[-1] == m.group(1): ns.pop(); continue
        # job D4 20261225: a theorem after open X in, a second attribute or nonrec, and every def, was never sent to #print axioms
        m = re.match(r"\s*" + IN + r"(?:@\[[^\]]*\]\s*)*(" + MOD + r")(?:theorem|lemma|def|abbrev)\s+([^\s:({\[]+)", line)
        if m and "private" not in m.group(1): names.append((mod, m.group(2)[7:] if m.group(2).startswith("_root_.") else ".".join(ns + [m.group(2)])))
for mod in late:
    rc, log = sh(f"lake build {quote(mod)}", cwd="LeanLab", serial=os.environ.get("CHECK_SERIAL") == "1")
    rep(rc == 0, f"lake build {mod} exit {rc}, asked again after the other modules" + ("" if rc == 0 else ": " + (log.strip().splitlines() or [""])[-1][:200]))
if names:
    mods = sorted(set(m for m, _ in names))
    src = "\n".join(f"import {m}" for m in mods) + "\n" + "\n".join(f"#print axioms {n}" for _, n in names) + "\n"
    # one fixed file in /tmp let two gates on one machine read each other's axiom list; a fresh folder for each run
    axf = os.path.join(tempfile.mkdtemp(prefix="axcheck-"), "AxCheck.lean"); open(axf, "w").write(src)
    rc, ax = sh(f"lake env lean {axf}", cwd="LeanLab")
    ok3 = {"propext", "Classical.choice", "Quot.sound"}
    # MULTILINE AXIOMS, lrefresh 20261120T2300Z: Lean wraps a long axiom list over several lines, so the old one-line read missed a sorryAx
    # or Lean.ofReduceBool on a continuation line and printed PASS; the cited-wall session saw it on initial_segment_bound 11-20.
    lines = [" ".join(m.group(0).split()) for m in re.finditer(r"[^\n]*?(?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", ax)]
    bad = [l for l in lines if "depends on axioms" in l and not set(re.findall(r"[\w.]+", l.split("depends on axioms")[1])) <= ok3]
    rep(len(lines) >= len(names), f"#print axioms ran for {len(lines)} of {len(names)} theorems" + ("" if rc == 0 else f", lean exit {rc}"))
    # lproof 2026-11-01 PROPOSAL: was WARN for every foreign axiom, so Lean.ofReduceBool passed CI; now only a sorryAx from an open LEAF is a WARN.
    worse = [l for l in bad if set(re.findall(r"[\w.]+", l.split("depends on axioms")[1])) - ok3 - {"sorryAx"}]
    rep(False if worse else None if bad else True, "axioms only propext, Classical.choice, Quot.sound" if not bad else f"{len(bad)} theorems use other axioms, label them CONDITIONAL or sorry: " + " | ".join(b.strip()[:160] for b in (worse or bad)[:8]))
    # SORRY CHAIN, job D4 20261225: a new or newly closed declaration with no sorry of its own that still rests on one must say CONDITIONAL.
    now = {x[1]: x for f in leans for x in scan(read(f))}
    chain = [n for n in (re.match(r"'([^']*(?:'[^' ]*)*)' depends", l) for l in bad if "sorryAx" in l) if n]
    chain = [n for n in (c.group(1).split(".")[-1] for c in chain) if n in now and not is_open(now[n]) and (n not in was or n in was_open) and not re.search(r"(?i)\bconditional\b", now[n][2])]
    # A WARN, not a FAIL: 108 of 109 merged December splits had a parent without the word, and the lane prompts kept on the PC do not ask for it
    # yet. Set CHECK_LABEL_FROM to a UTC day, 20270115 for example, once they do.
    late = time.strftime("%Y%m%d", time.gmtime()) >= os.environ.get("CHECK_LABEL_FROM", "99999999")
    rep(True if not chain else False if late else None, "every closed proof that rests on an open sorry says CONDITIONAL" + ("" if not chain else ": not labelled " + ", ".join(chain[:12])))
    R.append("AXIOMS\n" + "\n".join(lines))
    stm = any(f in {m + "STATEMENTS.md" for m in mines} for f in changed)
    rep(stm, "STATEMENTS.md updated with twins for new theorems")
rep(any(f in {m + "PROGRESS.md" for m in mines} for f in changed), "PROGRESS.md updated")
_, dl = sh(f"git diff {base} HEAD -- LOG.md")
rep(any(l.startswith("+" + prefix) for l in dl.splitlines()), f"LOG.md has a line starting {prefix}")
prose = [l[1:] for f in changed if f.endswith(".md") for l in sh(f"git diff {base} HEAD -- {quote(f)}")[1].splitlines() if l.startswith("+") and not l.startswith("+++")]
dash = [l for l in prose if "—" in l or "–" in l]
rep(not dash, "no em or en dashes in added prose" + ("" if not dash else f": {len(dash)} lines"))
summary = ("RESULT PASS" if fails == 0 else f"RESULT FAIL, {fails} failed checks") + f"  {tag}  folder {folder}  base {base[:9]}"
open(out, "w").write(summary + "\n" + "\n".join(R) + "\n"); print(summary); print("\n".join(r for r in R if not r.startswith("AXIOMS")))
PY
