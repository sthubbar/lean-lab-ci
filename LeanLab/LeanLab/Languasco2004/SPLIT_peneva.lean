/-
Split of the short interval exceptional set bound at the fixed numerical parameter
delta = 1/1000 into its positivity check, its range check and the analytic estimate at
that fixed parameter. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA
import Mathlib.Tactic

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the numerical parameter delta equal to one thousandth is positive. -/
theorem leaf_peneva_delta_positive : (0 : ℝ) < (1 : ℝ) / 1000 := by
  norm_num

/-- LEAF: at delta equal to one thousandth, the lower endpoint exponent
1/3 + delta of the short interval range stays strictly below one. -/
theorem leaf_peneva_delta_range :
    1 / 3 + 1 * ((1 : ℝ) / 1000) < 1 := by
  norm_num

/-- LEAF: the exceptional set count in a short interval has the stated power saving
bound at the fixed parameter delta equal to one thousandth. -/
theorem leaf_peneva_short_interval_estimate :
    PS EH (1 / 3 + 1 * ((1 : ℝ) / 1000)) (((1 : ℝ) / 1000) / 1) := by
  sorry

/-- Assembly of the short interval theorem from the parameter checks and the fixed
parameter estimate. -/
theorem peneva_split : Peneva := by
  unfold Peneva PSdelta
  refine ⟨(1 : ℝ) / 1000, leaf_peneva_delta_positive,
    leaf_peneva_delta_range, leaf_peneva_short_interval_estimate⟩

#print axioms peneva_split

end LeanLab.Languasco2004.EncA
