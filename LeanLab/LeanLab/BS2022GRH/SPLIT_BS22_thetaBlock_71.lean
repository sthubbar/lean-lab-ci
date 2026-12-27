/-
AI wrote this Lean code, Claude Opus 5.5, opus-wave BS22, 2026-12-27.
VERBATIM COPY of the statement of `thetaBlock_71` in SchoenfeldXiBlocksS76.lean and of the
definition `thetaBlock` it uses, because that module imports every theta block and its
import closure is far too large to build here. The proof is the one line wiring the target
needs, delegating to `thetaBlock_71_z3v8` of Block71Z3v8.lean, whose windows are kernel
checked certificates in ChunksB71A..DZ3v8.lean. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.Block71Z3v8

namespace LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_71
open Real Finset

/-- VERBATIM COPY of `LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock`. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED, VERBATIM COPY of the LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 71: the sum
of log p over primes p in [71000000, 72000000) is 999839.7518547045 to ten places. MEDIUM -/
theorem thetaBlock_71 : (999839.751854 : ℝ) ≤ thetaBlock 71000000 72000000 ∧
    thetaBlock 71000000 72000000 ≤ 999839.751855 := by
  simpa only [thetaBlock] using LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_71_z3v8

end LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_71
