/-
AI wrote this Lean code, Claude Opus 5.5, opus-wave BS22, 2026-12-27.
VERBATIM COPY of the statement of `thetaBlock_77` in SchoenfeldXiBlocksS76.lean and of the
definition `thetaBlock` it uses, because that module imports every theta block and its
import closure is far too large to build here. The proof is the one line wiring the target
needs, delegating to `thetaBlock_77_z3v8` of Block77Z3v8.lean, whose windows are kernel
checked certificates in ChunksB77A..DZ3v8.lean. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.Block77Z3v8

namespace LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_77
open Real Finset

/-- VERBATIM COPY of `LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock`. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED, VERBATIM COPY of the LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 77: the sum
of log p over primes p in [77000000, 78000000) is 999281.3665147131 to ten places. MEDIUM -/
theorem thetaBlock_77 : (999281.366514 : ℝ) ≤ thetaBlock 77000000 78000000 ∧
    thetaBlock 77000000 78000000 ≤ 999281.366515 := by
  simpa only [thetaBlock] using LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_77_z3v8

end LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_77
