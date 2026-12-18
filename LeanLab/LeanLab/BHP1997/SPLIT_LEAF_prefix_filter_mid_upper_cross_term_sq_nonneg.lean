/-
A two-step split of squared-norm nonnegativity into monotonicity of squaring
and nonnegativity of an ordered difference.  The sealed source is unchanged.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the squaring step for ordered real numbers, with nonnegativity of the
smaller number ensuring that squaring preserves the order. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le
    (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) :
    a ^ 2 ≤ b ^ 2 := by
  rw [pow_two, pow_two]
  exact mul_self_le_mul_self ha h

/-- LEAF: the ordered-difference step, turning a real order inequality into
nonnegativity of the larger number minus the smaller number. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg
    (a b : ℝ) (h : a ≤ b) :
    0 ≤ b - a := by
  exact le_sub_iff.mpr h

/-- Assembly: square the norm comparison, then rewrite it as a nonnegative
ordered difference. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_split (P R : ℂ) (h : ‖P‖ ≤ ‖P + R‖) : 0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  apply LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg
  exact LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sq_le
    ‖P‖ ‖P + R‖ (norm_nonneg P) h

end LeanLab.BHP1997.DecompC165d
