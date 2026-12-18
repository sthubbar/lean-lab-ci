import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.NormedSpace.Basic

namespace LeanLab.BHP1997.DecompC165d
open Classical

/-- LEAF: the ordered‑difference step, converting nonnegativity of `b - a`
into the order inequality `a ≤ b` for real numbers. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sub_nonneg
    (a b : ℝ) (h : 0 ≤ b - a) : a ≤ b := by
  exact (sub_nonneg).mp h

/-- LEAF: the square‑comparison step, converting an inequality between the
squares of two nonnegative real numbers into the inequality between the numbers. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sq_le_sq
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have h_abs : |a| ≤ |b| := (sq_le_sq).1 h
  simpa [abs_of_nonneg ha, abs_of_nonneg hb] using h_abs

/-- Assembly: rewrite the nonnegative squared‑norm difference as a square
inequality, then use nonnegativity of both norms to compare the norms. -/
theorem LEIF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_split
    (P R : ℂ) (h : 0 ≤ ‖P + R‖ ^ 2 - ‖P‖ ^ 2) : ‖P‖ ≤ ‖P + R‖ := by
  apply
    LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sq_le_sq
      ‖P‖ ‖P + R‖ (norm_nonneg P) (norm_nonneg (P + R))
  exact
    LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_le_of_sq_diff_nonneg_le_of_sub_nonneg
      (‖P‖ ^ 2) (‖P + R‖ ^ 2) h

end LeanLab.BHP1997.DecompC165d
