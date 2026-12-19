/-
Split of the norm-comparison leaf into the ordered-difference conversion and
nonnegative square-comparison steps.  The assembly has the target statement
verbatim and is proved from the two leaves without using the target theorem.
The new file adds no definition and leaves every sealed statement untouched.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the ordered-difference step, converting nonnegativity of `b - a`
into the order inequality `a ≤ b` for real numbers. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sub_nonneg
    (a b : ℝ) (h : 0 ≤ b - a) : a ≤ b := by
  linarith

/-- LEAF: the square-comparison step, converting an inequality between the
squares of two nonnegative real numbers into the inequality between the numbers. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sq_le_sq
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Assembly: rewrite the nonnegative squared-norm difference as a square
inequality, then use nonnegativity of both norms to compare the norms. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_split
    (P R : ℂ) (h : 0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2) : ‖P‖ ≤ ‖P + R‖ := by
  apply LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sq_le_sq
    ‖P‖ ‖P + R‖ (norm_nonneg P) (norm_nonneg (P + R))
  exact LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sub_nonneg
    (‖P‖ ^ 2) (‖P + R‖ ^ 2) h

end LeanLab.BHP1997.DecompC165d
