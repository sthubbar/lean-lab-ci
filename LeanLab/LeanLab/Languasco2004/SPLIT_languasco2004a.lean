/-
Split of the short interval exceptional set bound at the fixed numerical parameter
delta = 1/1000 into its positivity check, its range check and the analytic estimate at
that fixed parameter. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the numerical parameter delta equal to one thousandth is positive. -/
theorem leaf_languasco2004a_delta_positive : (0 : ℝ) < (1 : ℝ) / 1000 := by
  norm_num

/-- LEAF: at delta equal to one thousandth, the lower endpoint exponent
7/24 + 7 delta of the short interval range stays strictly below one. -/
theorem leaf_languasco2004a_delta_range :
    7 / 24 + 7 * ((1 : ℝ) / 1000) < 1 := by
  norm_num

/-- LEAF: the exceptional set count in a short interval has the stated power saving
bound at the fixed parameter delta equal to one thousandth. -/
theorem leaf_languasco2004a_short_interval_estimate :
    PS EH (7 / 24 + 7 * ((1 : ℝ) / 1000)) (((1 : ℝ) / 1000) / 600) := by
  sorry

/-- Assembly of the short interval theorem from the parameter checks and the fixed
parameter estimate. -/
theorem languasco2004a_split : Theorem1_8 := by
  unfold Theorem1_8 PSdelta
  refine ⟨(1 : ℝ) / 1000, leaf_languasco2004a_delta_positive,
    leaf_languasco2004a_delta_range, leaf_languasco2004a_short_interval_estimate⟩

end LeanLab.Languasco2004.EncA
