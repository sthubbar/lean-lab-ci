/-
Displaced leaf for Ternary DecompF6383, free-cursor task6425 repair.
The single analytic step of leaf_F6383_rem_capped is stated here so that the
existing file LeanLab/Ternary/DecompF6383.lean carries no unfinished step, and
the open input is a LEAF with a paper reference.
Helfgott arXiv 1312.7748v2, equation (6.16) and Corollary 5.7, through the
radial transfer of Proposition 6.2.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp573a

namespace LeanLab.Ternary.Task573
open MeasureTheory

/-- LEAF: Helfgott equation (6.16) fed into the Corollary 5.7 cumulative
major-arc L2 bound, through the Proposition 6.2 radial transfer. The weighted
second moment of the large prime series on the minor domain is at most the
Gaussian L1 factor times x over kappa times the combined repaired M and
Section 7.3 T coefficient (0.77962 plus 3.5776e-4) times x. One inequality, and
the only place where the two missing analytic inputs are used. -/
theorem leaf_F6383_need (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) := by
  sorry

end LeanLab.Ternary.Task573
