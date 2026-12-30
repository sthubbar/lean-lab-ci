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
theorem leaf_luoYao_delta_positive : (0 : ℝ) < (1 : ℝ) / 1000 := by
  norm_num

/-- LEAF: at delta equal to one thousandth, the lower endpoint exponent
7/12 + 2 delta of the short interval range stays strictly below one. -/
theorem leaf_luoYao_delta_range :
    7 / 12 + 2 * ((1 : ℝ) / 1000) < 1 := by
  norm_num

/-- LEAF: the exceptional set count in a short interval has the stated power saving
bound at the fixed parameter delta equal to one thousandth. -/
theorem leaf_luoYao_short_interval_estimate :
    PS EH (7 / 12 + 2 * ((1 : ℝ) / 1000)) (((1 : ℝ) / 1000) / 1) := by
  sorry

/-- Assembly of the short interval theorem from the parameter checks and the fixed
parameter estimate. -/
theorem luoYao_split : Theorem1_7 := by
  unfold Theorem1_7 PSdelta
  refine ⟨(1 : ℝ) / 1000, leaf_luoYao_delta_positive,
    leaf_luoYao_delta_range, leaf_luoYao_short_interval_estimate⟩

end LeanLab.Languasco2004.EncA
