#!/usr/bin/env python3
"""AXIOM RECEIPTS on a free runner, lrefresh 20261223, H-13. Runs in the offload workflow of sthubbar/lean-lab-ci, kind script:
  target scripts/axiom_receipts_run.py, args one or more of: U C M K, or dir:<Folder>, or dir:<Folder>:<i>/<n>
Builds each module, then prints every theorem in it whose axioms are not only propext, Classical.choice, Quot.sound, private ones too.
One line a module: RECEIPT, NOT BUILT, NOT RUN. dir: takes the live files of a folder with no sorry token. Writes nothing to the repo.
U, C, M, K are the 84 files that lanes T1 and T2 of W9000 could not run: U ChirreHagen2025, C ChenDoubleSieve, M the ones that ran out of memory, K task7974."""
import os, re, subprocess, sys, time
G = {
    "U": """ChirreHagen2025.U1348GoldbachU6806Sp ChirreHagen2025.U6759DiagSpS4 ChirreHagen2025.U6759DiagSpS5 ChirreHagen2025.U6759DiagSpS6 ChirreHagen2025.U6759DiagSpS7 ChirreHagen2025.U6759Goldbach ChirreHagen2025.U6759Theorem2Sp ChirreHagen2025.U6806DiagASpS1 ChirreHagen2025.U6806DiagASpS2 ChirreHagen2025.U6806DiagASpS3 ChirreHagen2025.U6806DiagB ChirreHagen2025.U6806DiagBSpS1 ChirreHagen2025.U6806DiagBSpS2 ChirreHagen2025.U6806DiagBSpS3 ChirreHagen2025.U6806DiagC ChirreHagen2025.U6806DiagCSpS1 ChirreHagen2025.U6806DiagCSpS2 ChirreHagen2025.U6806DiagCSpS3 ChirreHagen2025.U6806Goldbach ChirreHagen2025.U6806GoldbachHSW ChirreHagen2025.U6806Theorem2 ChirreHagen2025.U6806Theorem2Sp""",
    "M": """task504.Task504Leaves AlmostPrimes.DudekAll ChenDoubleSieve.Task587KernelFive ChenDoubleSieve.Task587Row3ThirteenSupply ChenDoubleSieve.Task587TailFive ChenDoubleSieve.Task587TailFiveData""",
    "C": """ChenDoubleSieve.Burst9Matrix ChenDoubleSieve.Burst9Psi2 ChenDoubleSieve.Burst9Psi2Scalar ChenDoubleSieve.Burst9Top ChenDoubleSieve.Decomp275g ChenDoubleSieve.Decomp315b ChenDoubleSieve.Decomp315c ChenDoubleSieve.Decomp315d ChenDoubleSieve.Decomp315e ChenDoubleSieve.Decomp347d ChenDoubleSieve.Decomp347e ChenDoubleSieve.Decomp347f ChenDoubleSieve.Decomp347g ChenDoubleSieve.Decomp347h ChenDoubleSieve.Decomp347i ChenDoubleSieve.Decomp348p ChenDoubleSieve.Decomp349RemainderBV ChenDoubleSieve.Decomp349aMass ChenDoubleSieve.Decomp349aSplitBasic ChenDoubleSieve.Decomp349bCoprimeRemoval ChenDoubleSieve.Decomp349bFreeSum ChenDoubleSieve.Decomp349bIntegralEval ChenDoubleSieve.Decomp349bSplitSum ChenDoubleSieve.Decomp349bSwitchExceptions ChenDoubleSieve.Decomp349bSwitchExceptionsSum ChenDoubleSieve.Decomp349bSwitching ChenDoubleSieve.Decomp349cBoundaryMass ChenDoubleSieve.Decomp349cOpenRiemannSplit ChenDoubleSieve.Decomp349cPairTendsto ChenDoubleSieve.Feed1122_Burst9Matrix_entry_0_4 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_0 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_1 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_2 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_1_3 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_0 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_1 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_2 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_2_3 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_3_0 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0 ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left ChenDoubleSieve.Feed1122_Decomp275b_integral_evaluation ChenDoubleSieve.Feed1122_Decomp275b_negative_estimates ChenDoubleSieve.Feed1122_Decomp275b_positive_estimates ChenDoubleSieve.Feed1122_Decomp315a_first_half ChenDoubleSieve.Feed1122_Decomp315b_lower_F0 ChenDoubleSieve.Feed1122_Decomp315b_lower_F4 ChenDoubleSieve.Feed1122_Decomp315b_lower_F5""",
    "K": """task7974.DecompLeavesA7974 task7974.DecompLeavesB7974 task7974.OffsetCover7974 task7974.RowF7974 task7974.Theorem2Row200 task7974.ChunksC7974 task7974.ChunksD17974 task7974.ChunksD27974""",
}
T0 = time.time(); TOTAL = 19000; EACH = 5400; os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "LeanLab"))
CHK = """import Lean
import LeanLab.%s
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `LeanLab.%s | throwError "no module"
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0; let mut bad := 0
  for c in env.header.moduleData[i.toNat]!.constNames do
    if let some (.thmInfo _) := env.find? c then
      unless (privateToUserName? c |>.getD c).isInternal do
        n := n + 1
        let ax := (← liftCoreM (collectAxioms c)).toList.filter (!std.contains ·)
        unless ax.isEmpty do bad := bad + 1; IO.println s!"BAD {c} {ax}"
  IO.println s!"RECEIPT LeanLab.%s theorems {n} bad {bad}"
"""
def folder(a):
    p = a.split(":"); i, n = (map(int, p[2].split("/")) if len(p) > 2 else (1, 1)); out = []
    for d, ds, fs in os.walk("LeanLab/" + p[1]):
        ds[:] = sorted(x for x in ds if not re.fullmatch(r"_?old|retired|archived?|build|work|\.lake", x, re.I))
        for f in sorted(fs):
            if f.endswith(".lean") and not re.search(r"\bsorry\b", open(os.path.join(d, f), encoding="utf-8", errors="replace").read()): out.append(os.path.join(d, f)[len("LeanLab/"):-5].replace(os.sep, "."))
    return out[i - 1::n]
def run(cmd, left):   # timeout ends the whole process group, so no lean child keeps the pipe open
    r = subprocess.run(["timeout", "-k", "10", str(int(max(5, min(EACH, left))))] + cmd, capture_output=True, encoding="utf-8", errors="replace", creationflags=0x08000000 if os.name == "nt" else 0); return r.returncode, r.stdout + r.stderr
def main(args):
    mods = [m for a in args for m in (folder(a) if a.startswith("dir:") else G[a].split())]; t = {"clean": 0, "bad": 0, "not": 0}; print(len(mods), "modules", flush=True)
    for m in mods:
        left = TOTAL - (time.time() - T0)
        if left < 60: print("NOT RUN", m, "total time limit"); t["not"] += 1; continue
        s = time.time(); rc, o = run(["lake", "build", "LeanLab." + m], left)
        if rc: print("NOT RUN" if rc in (124, 137, -9) or "exit code 137" in o or "Killed" in o else "NOT BUILT", m, "rc", rc, " ".join(l for l in o.splitlines() if "error" in l)[:400], flush=True); t["not"] += 1; continue
        open("/tmp/chk.lean", "w").write(CHK.replace("%s", m)); rc, o = run(["lake", "env", "lean", "/tmp/chk.lean"], TOTAL - (time.time() - T0))
        g = re.search(r"RECEIPT .* bad (\d+)", o); t["not" if rc or not g else "clean" if g.group(1) == "0" else "bad"] += 1
        print(o.strip()[-3000:] if g else f"NOT RUN {m} check rc {rc} {o[-300:]}", f"| {time.time() - s:.0f} s", flush=True)
    print("TOTAL", t); return 1 if t["bad"] or t["not"] or not mods else 0
if __name__ == "__main__": sys.exit(main(sys.argv[1:]))
