/-
AI wrote this Lean code, Claude Opus 5.5, opus-wave BS22, 2026-12-27.
VERBATIM COPY of the statement of `thetaBlock_66` in SchoenfeldXiBlocksS76.lean and of the
definition `thetaBlock` it uses, because that module imports every theta block and its
import closure is far too large to build here. The proof is the one line wiring the target
needs, delegating to `thetaBlock_66_z3v8` of Block66Z3v8.lean, whose windows are kernel
checked certificates in ChunksB66A..DZ3v8.lean. Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.Block66Z3v8

namespace LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_66
open Real Finset

/-- VERBATIM COPY of `LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock`. -/
noncomputable def thetaBlock (a b : ℕ) : ℝ := ∑ p ∈ (Ico a b).filter Nat.Prime, log p

/-- PROVED, VERBATIM COPY of the LEAF: Schoenfeld 1976 p. 340 line 1, θ 10⁸ = 99987730.0180, block 66: the sum
of log p over primes p in [66000000, 67000000) is 1002298.1033095358 to ten places. MEDIUM -/
theorem thetaBlock_66 : (1002298.103309 : ℝ) ≤ thetaBlock 66000000 67000000 ∧
    thetaBlock 66000000 67000000 ≤ 1002298.103310 := by
  simpa only [thetaBlock] using LeanLab.BS2022GRH.SchoenfeldXiBlocksS76.thetaBlock_66_z3v8

end LeanLab.BS2022GRH.SPLIT_BS22_thetaBlock_66
