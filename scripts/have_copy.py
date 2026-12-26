#!/usr/bin/env python3
"""have_copy.py, lrefresh 20261120T0045Z, Steve live: check the lab already holds a paper before filing a NEEDS_COPY.md request.
Usage: python3 scripts/have_copy.py <word> [<word> ...]   e.g. Wu 1993, or a DOI such as 10.1093/qmath/44.1.109
Matches file names in copies/ and papers/, then the first 4000 characters of every copies/*.txt; every word must match. Prints hits, exit 0 if any, 1 if none."""
import os, sys, glob, re, unicodedata
# lscout 20261125T0443Z: fold accents, so Teravainen finds the Teräväinen copy P0076.txt
def fold(s): return "".join(c for c in unicodedata.normalize("NFKD", s) if not unicodedata.combining(c))
YR = re.compile(r"(?<!\d)(1[6-9]\d\d|20\d\d)(?!\d)")
H = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
w = [fold(x.lower()) for x in sys.argv[1:]]
if not w: print(__doc__); sys.exit(2)
hits = []
qy = [x for x in w if YR.fullmatch(x)]  # lrefresh 20261123T1200Z: a year filters, a file whose name carries other years only is no match
for f in sorted(glob.glob(os.path.join(H, "copies", "*")) + glob.glob(os.path.join(H, "papers", "*"))):
    n = fold(os.path.basename(f).lower())
    ny = YR.findall(n)
    if qy and ny and not any(y in ny for y in qy): continue
    if all(x in n for x in w): hits.append(f); continue
    if f.endswith(".txt"):
        try: t = open(f, encoding="utf-8", errors="ignore").read(4000).lower(); t = fold(t)
        except OSError: continue
        if all(x in t for x in w): hits.append(f)
# PAPERS.md P NUMBERS, lrefresh 20261212, Steve live: the 12-12 finish scan filed 5 copy requests for papers already saved as copies/P0082,
# P0064, P0087, P0072, P0030, named only by P number. Match the PAPERS.md row, authors year title, with German ue oe ae folded too.
def tl(s): return fold(s.lower()).replace("ue", "u").replace("oe", "o").replace("ae", "a")
try:
    for row in open(os.path.join(H, "PAPERS.md"), encoding="utf-8", errors="ignore"):
        m = re.match(r"\|\s*(P\d{4})\s*\|", row)
        if not m: continue
        if all(tl(x) in tl(row) for x in w):
            for f in sorted(glob.glob(os.path.join(H, "copies", m.group(1) + "*")) + glob.glob(os.path.join(H, "papers", m.group(1) + "*"))):
                if f not in hits: hits.append(f)
except OSError: pass
for h in hits: print("HAVE", os.path.relpath(h, H))
# lscout 20261129T1236Z: a book chapter copy such as P0069.txt has no year in its name or first 4000 chars, so Baker 1997 said NONE; retry without the year before NONE
if not hits and qy:
    wn = [x for x in w if x not in qy]
    for f in sorted(glob.glob(os.path.join(H, "copies", "*.txt")) + glob.glob(os.path.join(H, "papers", "*.txt"))):
        try: t = fold(open(f, encoding="utf-8", errors="ignore").read(4000).lower())
        except OSError: continue
        if wn and all(x in t for x in wn) and not YR.findall(fold(os.path.basename(f).lower())): hits.append(f)
    for h in hits: print("HAVE? no year in file name, check", os.path.relpath(h, H))
if not hits: print("NONE: file the request in NEEDS_COPY.md INTAKE")
sys.exit(0 if hits else 1)
