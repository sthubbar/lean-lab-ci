import LeanLab.BHP1997.SPLIT_LEAF_f8732_principal_upper_window_second_reference_integral_comparison

namespace LeanLab.BHP1997.DecompF8732
open Classical Complex Decomp132 DecompC165b LeanLab.BHP1997.DecompC165d
open scoped BigOperators
open MeasureTheory

/-- LEAF Step 1: the interval integral of the pointwise sum `2 * f y + 2 * g y` is the
sum of the interval integrals of `2 * f y` and `2 * g y`, using interval integrability
of the two scaled functions. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_sum_split
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ y in a..b, (2 * f y + 2 * g y)) =
      (∫ y in a..b, 2 * f y) + (∫ y in a..b, 2 * g y) := by
  rw [intervalIntegral.integral_add (hf.const_mul 2) (hg.const_mul 2)]

/-- LEAF Step 2: the constant factor `2` pulls out of the interval integral of `2 * f y`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_left_factor
    {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    (∫ y in a..b, 2 * f y) = 2 * (∫ y in a..b, f y) := by
  rw [intervalIntegral.integral_const_mul]

/-- LEAF Step 3: the constant factor `2` pulls out of the interval integral of `2 * g y`. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_right_factor
    {g : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b) :
    (∫ y in a..b, 2 * g y) = 2 * (∫ y in a..b, g y) := by
  rw [intervalIntegral.integral_const_mul]

/-- The target integral linearity identity assembled from the sum split and the two constant
factor pulls. -/
theorem LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_split
    {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b) :
    (∫ y in a..b, (2 * f y + 2 * g y)) =
      2 * (∫ y in a..b, f y) + 2 * (∫ y in a..b, g y) := by
  rw [LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_sum_split hf hg,
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_left_factor hf,
    LEAF_f8732_principal_upper_window_second_reference_integral_comparison_integral_two_mul_add_right_factor hg]

end LeanLab.BHP1997.DecompF8732
