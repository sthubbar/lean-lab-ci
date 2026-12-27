/-
AI wrote this Lean code, Claude Opus 5.5, opus-wave BS22, 2026-12-27.
VERBATIM COPY of the statement of `thetaBlock_49` in SchoenfeldXiBlocksS76.lean and of the
definition `thetaBlock` it uses, because that module imports every theta block and its
import closure is far too large to build here. The proof is the one line wiring the target
needs, delegating to `thetaBlock_49_z3v8` of Block49Z3v8.lean, whose windows are kernel
checked certificates in ChunksB49A..DZ3v8.lean. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.Block49Z3v8

namespace LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_49
open Real Finset

/-- VERBATIM COPY of `LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock`. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED, VERBATIM COPY of the LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 49: the sum
of log p over primes p in [49000000, 50000000) is 1002861.6588058724 to ten places. MEDIUM -/
theorem thetaBlock_49 : (1002861.658805 : ℝ) ≤ thetaBlock 49000000 50000000 ∧
    thetaBlock 49000000 50000000 ≤ 1002861.658806 := by
  simpa only [thetaBlock] using LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_49_z3v8

end LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_49
