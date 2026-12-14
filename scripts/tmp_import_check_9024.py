import os, re, sys

ROOT = r"C:\Users\sthub\git-repos\lean-lab-free-nv-7-home\LeanLab\LeanLab"
BAD = {"HelfgottMajor/SPLIT_book_count_band_count_le",
       "HelfgottMajor/SPLIT_book_count_band_very_low_mult_le",
       "HelfgottMajor/SPLIT_book_count_band_above_one_mult_le",
       "HelfgottMajor/Feed1122VeryLowNoZero",
       "HelfgottMajor/Feed1122VeryLowRepair",
       "HelfgottMajor/Feed1122VeryLowRepair2"}

def imports_of(mod):
    path = os.path.join(ROOT, *mod.split("/")) + ".lean"
    if not os.path.exists(path):
        return None
    out = []
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.match(r"^import\s+([A-Za-z0-9_.]+)", line)
            if m:
                t = m.group(1)
                if t.startswith("LeanLab."):
                    t = t[len("LeanLab."):]
                    out.append(t.replace(".", "/"))
    return out

def reaches_bad(mod, seen=None):
    if seen is None:
        seen = set()
    if mod in seen:
        return False
    seen.add(mod)
    if mod in BAD:
        return True
    imps = imports_of(mod)
    if imps is None:
        return False
    return any(reaches_bad(i, seen) for i in imps)

targets = sys.argv[1:]
for t in targets:
    mod = "HelfgottMajor/" + t
    imps = imports_of(mod)
    missing = [i for i in (imps or []) if imports_of(i) is None]
    print(f"{t}: reaches_cycle_files={reaches_bad(mod)} missing_imports={missing}")
