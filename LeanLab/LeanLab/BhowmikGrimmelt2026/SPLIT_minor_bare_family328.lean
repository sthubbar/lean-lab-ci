/-
Split of the bare minor family estimate `minor_bare_family328` of Decomp328b.

The family second moment of the bare minor coefficient is already available with logarithm
power nine. Its power part is already the target power part: `(X^2/R + X^(8/5)) * X` equals
`(R^-1 + X^(-2/5)) * X^3` with `R = X^ϑ`. The whole gap to logarithm power five therefore
sits in the pointwise minor arc bound for the prime sum, which the available route supplies
with logarithm power four and the target needs with logarithm power two.

The leaves are: the sharper pointwise bound for the unsmoothed sum, its transfer through the
smoothing by parts to the smoothed sum, and the power bookkeeping that rewrites the power
nine expression into the printed power part.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp328b
import LeanLab.BhowmikGrimmelt2026.MinorLogFive930

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- The bare minor family has the printed power budget with logarithm power five, assembled
from the three leaves above and the fixed scale family second moment. -/
theorem minor_bare_family328_split {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∑ N ∈ Finset.Icc 1 X, ‖minorBare328 ϕ X N ϑ‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  simpa only [minorBare328, minorBare525] using minor_bare_all_log5_930 hϕ ϑ hϑ hϑ'

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.split_leaf_ssum_minor_log2
#print axioms LeanLab.BhowmikGrimmelt2026.split_leaf_sphi_minor_log2
#print axioms LeanLab.BhowmikGrimmelt2026.split_leaf_power_identity
#print axioms LeanLab.BhowmikGrimmelt2026.minor_bare_family328_split
