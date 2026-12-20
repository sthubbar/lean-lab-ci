import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF The triangle-inequality step: write `B = A - (A - B)` and apply subadditivity
of the complex norm to obtain `‖B‖ ≤ ‖A‖ + ‖A - B‖`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_norm_le_add
    (A B : ℂ) :
    ‖B‖ ≤ ‖A‖ + ‖A - B‖ := by
  have h : A - (A - B) = B := by abel
  calc ‖B‖ = ‖A - (A - B)‖ := by rw [h]
    _ ≤ ‖A‖ + ‖A - B‖ := norm_sub_le A (A - B)

/-- LEAF The nonnegative square-monotonicity step: for nonnegative real numbers `x` and
`y` with `x ≤ y`, squaring preserves the inequality, giving `x ^ 2 ≤ y ^ 2`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_sq_le_sq_of_le
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    x ^ 2 ≤ y ^ 2 := by
  exact pow_le_pow_left₀ hx hxy 2

/-- LEAF The sum-of-squares step: for real numbers `u` and `v`, expanding
`(u + v) ^ 2` and using `0 ≤ (u - v) ^ 2` yields
`(u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_add_sq_le_two_sq
    (u v : ℝ) :
    (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
  nlinarith [sq_nonneg (u - v)]

/-- The pointwise squared-norm comparison, assembled from the triangle-inequality step,
the nonnegative square-monotonicity step and the sum-of-squares step. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_split
    (A B : ℂ) :
    ‖B‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖A - B‖ ^ 2 := by
  have hB : ‖B‖ ≤ ‖A‖ + ‖A - B‖ :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_norm_le_add A B
  have hy : 0 ≤ ‖A‖ + ‖A - B‖ := add_nonneg (norm_nonneg A) (norm_nonneg (A - B))
  have hsq : ‖B‖ ^ 2 ≤ (‖A‖ + ‖A - B‖) ^ 2 :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_sq_le_sq_of_le
      ‖B‖ (‖A‖ + ‖A - B‖) (norm_nonneg B) hy hB
  have htwo : (‖A‖ + ‖A - B‖) ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖A - B‖ ^ 2 :=
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_pointwise_sq_le_add_sq_le_two_sq
      ‖A‖ ‖A - B‖
  exact hsq.trans htwo

end LeanLab.BHP1997.DecompF8732
