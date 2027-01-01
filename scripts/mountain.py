#!/usr/bin/env python3
"""Lean Lab MOUNTAIN: the one shared list of open proof work, generated from main. Written 2026-10-25 by lean-refresh with Steve live.
Usage, from the repo root:  python3 scripts/mountain.py [REF]      default REF origin/main
Scans every LeanLab/LeanLab/**/*.lean at REF for theorem or lemma declarations whose proof contains sorry.
Classes:
  CITED  a published result entered without proof on purpose: doc comment or section says cited, not proved in the lab,
         quoted, taken from the paper; or the file is a Statements.lean; or the doc names a paper id P0nnn; or the
         theorem is just `theorem x : PaperProp := by sorry`. A doc comment naming a lab unit, Unit U-nnnn, is OPEN unless it says cited itself.
  OPEN   any other sorry: a sealed statement waiting for a proof; this is the mountain. A ROUTE row of an ACTIVE target is always OPEN
Writes MOUNTAIN.md: one row per FILE with open sorries, sorted by fewest open sorries first, which is the unit a
prover takes; claims are per file since 2026-10-26, CLAIMS/<Folder>/<FileStem>. Workers never edit statements: scripts/seal_check.py.
"""
import os, re, subprocess, sys, collections
USAGE = "Usage, from the repo root: python3 scripts/mountain.py [REF]    default REF origin/main. Writes MOUNTAIN.md."
# Fixed 2026-11-01 by lean-refresh: a --help call once ran a scan of a ref named --help and wrote an empty MOUNTAIN.md.
# Any flag, or more than one argument, prints usage and exits 0 without writing a file.
_args = sys.argv[1:]
if len(_args) > 1 or any(a.startswith("-") for a in _args):
    print(USAGE); sys.exit(0)
REF = _args[0] if _args else "origin/main"
NOWIN = 0x08000000 if os.name == "nt" else 0   # never a git.exe window on Steve's PC, Steve live 2026-12-25
def git(*a):   # no shell, so it runs on Windows too; a failed call ends the run and leaves the old MOUNTAIN.md
    r = subprocess.run(["git", *a], capture_output=True, encoding="utf-8", errors="replace", timeout=600, creationflags=NOWIN)
    if r.returncode: print(f"WARNING mountain.py: git {' '.join(a)[:120]} failed: {r.stderr.strip()[:200]}; MOUNTAIN.md not written"); sys.exit(1)
    return r.stdout
SIDE = ("KaplanPolo2023", "CarneiroMilinovich2024")  # Steve live 2026-11-05, architect only, research/SIDE-PAPERS-20261105.md
files = [(f, m.split()[2]) for m, f in (e.split("\t", 1) for e in git("ls-tree", "-r", "-z", REF, "--", "LeanLab/LeanLab").split("\0") if e) if f.endswith(".lean") and "/old/" not in f and f.split("/")[2] not in SIDE]
def texts():   # one git process reads every file; one per file meant some 14,000 a run
    p = subprocess.Popen(["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, creationflags=NOWIN)
    for f, sha in files:
        p.stdin.write((sha + "\n").encode()); p.stdin.flush(); h = p.stdout.readline().split()
        d = p.stdout.read(int(h[2]) + 1)[:-1] if len(h) == 3 else b""
        if len(h) != 3 or len(d) != int(h[2]): print(f"WARNING mountain.py: cannot read {f}; MOUNTAIN.md not written"); sys.exit(1)
        yield f, d.decode("utf-8", "replace").replace("\r\n", "\n")
    p.stdin.close(); p.wait()
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s:({\[]+)", re.M)
# a body ends at the next top level command, so a sorry in a following def is not charged to the theorem. theorem and lemma are not
# listed: the ones DECL misses, such as nonrec theorem, stay in the block above so their sorry is not lost.
END = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*(?:def|instance|example|structure|class|inductive|abbrev|axiom|opaque|namespace|section|end|mutual)\b", re.M)
rows = []; tot = collections.Counter(); citedby = collections.Counter()
# RETIRED STEPS, lean-purr 20261215T0545Z, Steve live: RUNS/retired_steps.tsv lists route statements found FALSE, VACUOUS, UNFAITHFUL or OFF-ROUTE.
# A retired declaration is no open work, so it is left out of every row, the OPEN count and the file count; a file whose open sorries are all
# retired gets no row at all. Missing or unreadable file: nothing retired. Old copy scripts/old/20261215-purr-mountain.py.
import os
try:
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)))); import labpaths; RET = labpaths.retired_steps()
except Exception: RET = set()
nret = 0
# ROUTE ROWS ARE OPEN WORK, lrefresh 20261231: a leaf comment that names its paper id or says published made 24 of the 26 ROUTE rows of ACTIVE targets CITED, so the steps the
# lab most needs were on no MOUNTAIN row and the ROUTE FIRST rung of omos_tick.js never saw them. A ROUTE row of RUNS/decompose_wanted.tsv whose target is ACTIVE is OPEN whatever its
# comment says; retired and REFUTED ones stay out. Unreadable list: the comment rules alone, as before. Old copy scripts/old/20261231S-mountain.py.
try:
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import split_mode; ROUTE = split_mode.route_units()
except Exception as e: print(f"WARNING mountain.py: ROUTE rows unreadable, comment rules only: {str(e)[:120]}"); ROUTE = set()
nroute = 0
# A published result entered without proof on purpose. Fixed 2026-10-25 after lean-jules found that files write
# cited, Cited., not proved in the lab, quoted in, or mark the whole Statements.lean file as paper statements.
CITED_RE = re.compile(r"\bcited\b|not proved in the lab|\bquoted\b|taken from the paper|\bpublished\b|paper\W+cited", re.I)
for f, t in texts():
    t2 = re.sub(r"(?<![/-])--(?!-)[^\n]*", "", t)
    ms = list(DECL.finditer(t2))
    opens, cited = [], 0
    head = t[:1500]
    file_cited = f.endswith("/Statements.lean") or bool(re.search(r"sorry[^.]{0,40}marks a statement taken from the paper|statements? taken from the paper", head, re.I))
    for i, m in enumerate(ms):
        end = ms[i + 1].start() if i + 1 < len(ms) else len(t2)
        body = re.sub(r"/-.*?-/", "", t2[m.start():end], flags=re.S)
        cut = END.search(body, len(m.group(0)))
        if cut: body = body[:cut.start()]
        if not re.search(r"\bsorry\b", body): continue
        # never past the theorem above: its doc is not ours. A "theorem of ..." line inside a comment matches DECL and is no theorem.
        above = next((x.end() for x in reversed(ms[:i]) if t2.rfind("/-", 0, x.start()) <= t2.rfind("-/", 0, x.start())), 0)
        doc = t2[max(above, m.start() - 600):m.start()]
        d = doc.rfind("/--"); docs = doc[d:] if d != -1 and "-/" in doc[d:] else ""
        sec = t2[:m.start()]; s = sec.rfind("/-!"); section = sec[s:s+300] if s != -1 else ""
        if re.match(r"/--\s*REFUTED\b", docs): continue  # architect U-1614: a leaf a kernel check refuted is no work for a prover; audit theorem named in its doc
        unit = re.search(r"\bUnit U-\d+", docs)
        paper_main = re.search(r"\bP\d{4}\b", docs) or re.match(r"(?:theorem|lemma)\s+\S+\s*:\s*[A-Z][\w.]*\s*:=\s*by\s+sorry", body.strip())
        is_cited = bool(CITED_RE.search(docs) or (not unit and (CITED_RE.search(section) or file_cited or paper_main)))
        if is_cited and (f.split("LeanLab/LeanLab/", 1)[-1][:-5], m.group(2)) in ROUTE: is_cited = False; nroute += 1
        if is_cited: cited += 1
        elif (f.split("LeanLab/LeanLab/", 1)[-1][:-5], m.group(2)) in RET: nret += 1
        else: opens.append(m.group(2))
    tot["cited"] += cited; tot["open"] += len(opens); citedby[f.split("/")[2]] += cited  # lrefresh 20261105T1150Z
    if opens:
        folder = f.split("/")[2]
        rows.append((len(opens), folder, f, opens))
rows.sort()
out = ["# MOUNTAIN, open proof work on main", "",
       f"Generated by scripts/mountain.py from {REF}. Do not edit by hand; rerun it. OPEN sorries {tot['open']}, CITED sorries {tot['cited']}, files with open work {len(rows)}. Retired steps left out {nret}.",
       "A unit is one FILE. Claim the file with claim_unit.py, unit <Folder>/<FileStem>, when you start, prove as many OPEN sorries as you can, never edit a statement: seal_check.py must say SEAL PASS. CITED sorries are published results and are not units.", "",
       "| Open | Folder | File | Declarations |", "|---|---|---|---|"]
for n, folder, f, opens in rows:
    out.append(f"| {n} | {folder} | {f.split('LeanLab/LeanLab/')[1]} | {', '.join(opens[:8])}{' ...' if len(opens) > 8 else ''} |")
out += ["", "CITED by folder: " + ", ".join(f"{k} {v}" for k, v in citedby.most_common() if v)]  # lrefresh 20261105T1150Z, lcodex 1859Z: DECOMPOSE picks read this, from main, never the stale PC mirror
if not rows:
    # Guard added 2026-11-01: never overwrite MOUNTAIN.md with an empty table, a bad REF or a failed git call gives zero rows.
    print(f"WARNING mountain.py: zero rows from {REF}, files scanned {len(files)}; MOUNTAIN.md not written"); sys.exit(1)
with open("MOUNTAIN.md.tmp", "w", encoding="utf-8", newline="\n") as w: w.write("\n".join(out) + "\n")
os.replace("MOUNTAIN.md.tmp", "MOUNTAIN.md")
print(f"OPEN {tot['open']} CITED {tot['cited']} FILES {len(rows)} ROUTE rows kept OPEN {nroute}")
