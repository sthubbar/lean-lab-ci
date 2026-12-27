/-
AI wrote this Lean code, Claude Opus 5.5, opus-wave BS2B, 2026-12-27.
VERBATIM COPY of the statement of `thetaBlock_80` in SchoenfeldXiBlocksS76.lean and of the
definition `thetaBlock` it uses, because that module imports every theta block and its
import closure is far too large to build here. The proof is the one line wiring the target
needs, delegating to `thetaBlock_80_z3v8` of Block80Z3v8.lean, whose windows are kernel
checked certificates in ChunksB80A..DZ3v8.lean. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.Block80Z3v8

namespace LeanLab.BS2022GRH.SPLIT_BS2B_thetaBlock_80
open Real Finset

/-- VERBATIM COPY of `LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock`. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED, VERBATIM COPY of the LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 80: the sum
of log p over primes p in [80000000, 81000000) is 1001698.6988344647 to ten places. MEDIUM -/
theorem thetaBlock_80 : (1001698.698834 : ℝ) ≤ thetaBlock 80000000 81000000 ∧
    thetaBlock 80000000 81000000 ≤ 1001698.698835 := by
  simpa only [thetaBlock] using LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_80_z3v8

end LeanLab.BS2022GRH.SPLIT_BS2B_thetaBlock_80
