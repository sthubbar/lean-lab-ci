/-
Split of the OPEN leaf `LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg`
of SPLIT_LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full into the
squared-norm expansion identity, the prefix-versus-combined norm comparison,
squaring monotonicity, and the ordered-difference conversion.  The new file adds
no definition and leaves every sealed statement untouched.  The assembly
`LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_split` has
the target statement verbatim and is proved from the new leaves with no sorry.
AI wrote the Lean code.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the algebraic squared-norm expansion step, writing twice the real part
of the cross product of the kept-prefix sum and the conjugate of the
discarded-suffix sum, plus the squared norm of the suffix sum, as the difference
of the squared norms of the combined sum and the kept-prefix sum. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_norm_expand
    (P R : ℂ) :
    2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 = ‖P + R‖ ^ 2 - ‖P‖ ^ 2 := by
  exact LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_norm_expand P R

/-- LEAF: the prefix-versus-combined norm comparison step, asserting that the
norm of the kept-prefix sum is at most the norm of the sum of the kept-prefix
and discarded-suffix sums. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full
    (P R : ℂ) : ‖P‖ ≤ ‖P + R‖ := by
  sorry

/-- LEAF: the squaring monotonicity step, turning a nonnegative order
inequality between two real numbers into the corresponding inequality between
their squares. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_sq_le
    (a b : ℝ) (ha : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  nlinarith

/-- LEAF: the ordered-difference step, turning a real order inequality into
nonnegativity of the larger number minus the smaller number. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_sub_nonneg
    (a b : ℝ) (h : a ≤ b) : 0 ≤ b - a := by
  exact sub_nonneg.mpr h

/-- Assembly: expand the cross term by the squared-norm identity, square the
prefix-versus-combined norm comparison, and rewrite the squared-norm order as
nonnegativity of the difference. -/
theorem LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_split
    (P R : ℂ) :
    0 ≤ 2 * (P * (starRingEnd ℂ) R).re + ‖R‖ ^ 2 := by
  rw [LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_norm_expand P R]
  exact LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_sub_nonneg
    (‖P‖ ^ 2) (‖P + R‖ ^ 2)
    (LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_sq_le
      ‖P‖ ‖P + R‖ (norm_nonneg P)
      (LEAF_prefix_filter_mid_upper_cross_term_prefix_le_full_cross_nonneg_prefix_le_full P R))

end LeanLab.BHP1997.DecompC165d
