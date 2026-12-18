/-
Split of the ordered-difference step into an equal-endpoint case and a
strict-order case.  The assembly combines those two cases without using the
sealed theorem.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the equal-endpoint step, where subtracting a real number from itself
gives a nonnegative difference. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg_eq_case
    (a : ℝ) : 0 ≤ a - a := by
  rw [sub_self]
  exact le_refl 0

/-- LEAF: the strict-order step, where the larger endpoint minus the smaller
endpoint is strictly positive. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg_lt_case
    (a b : ℝ) (h : a < b) : 0 < b - a := by
  exact sub_pos.mpr h

/-- Assembly: split the order hypothesis into equality or strict inequality and
use the corresponding leaf in each case. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg_split (a b : ℝ) (h : a ≤ b) : 0 ≤ b - a := by
  rcases h.eq_or_lt with hab | hab
  · rw [hab]
    exact LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg_eq_case b
  · exact (LEAF_prefix_filter_mid_upper_cross_term_sq_nonneg_sub_nonneg_lt_case a b hab).le

end LeanLab.BHP1997.DecompC165d
