import LeanLab.HelfgottMajor.SPLIT_norm_main_part_ge
import LeanLab.HelfgottMajor.SPLIT_norm_LFunctionTrivChar_one_ge_near_one
import LeanLab.HelfgottMajor.RegularizedZetaDerivative748
import LeanLab.HelfgottMajor.PrincipalTenTerms748
import LeanLab.HelfgottMajor.SPLIT_norm_main_part_grid_ge
import LeanLab.HelfgottMajor.SPLIT_norm_LFunctionTrivChar_one_box_sides

/-! Grid and derivative estimates for the principal character. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Complex

/-- The ten main term grid points on the short sides meet their required lower bound. -/
theorem principal_ten_grid_lower : type_of% @SplitMainPartGrid.norm_main_part_grid_ge := by
  intro k hk y hy
  have hc : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have hp : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  apply le_trans (by norm_num : (11/10 : ℝ) ≤ 1.104)
  apply principal_ten_terms_short_side_lower <;>
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, zero_mul,
      sub_zero, add_zero, add_im, mul_im, mul_one, zero_add] <;> first | exact hy | linarith

example : type_of% @B1129S3_grid.norm_main_part_grid_ge_pos_0 :=
  principal_ten_grid_lower 0 (by decide) _ (Or.inl rfl)

example : type_of% @B1129S3_grid.norm_main_part_grid_ge_pos_1 :=
  principal_ten_grid_lower 1 (by decide) _ (Or.inl rfl)

example : type_of% @B1129S3_grid.norm_main_part_grid_ge_pos_2 :=
  principal_ten_grid_lower 2 (by decide) _ (Or.inl rfl)

example : type_of% @B1129S3_grid.norm_main_part_grid_ge_pos_3 :=
  principal_ten_grid_lower 3 (by decide) _ (Or.inl rfl)

example : type_of% @B1129S3_grid.norm_main_part_grid_ge_pos_4 :=
  principal_ten_grid_lower 4 (by decide) _ (Or.inl rfl)

example : type_of% @SplitPrincipalLowerEM.norm_main_part_ge := by
  intro s h1 h2 hi
  exact (by norm_num : (1:ℝ) ≤ 1.104).trans (principal_ten_terms_short_side_lower s h1 h2 hi)

example : type_of% @B1129S3_boxsides.norm_deriv_box_bottom := by
  intro s h1 h2 hi
  apply regularized_zeta_derivative_on_upper_box <;> linarith

example : type_of% @B1129S3_boxsides.norm_deriv_box_top := by
  intro s h1 h2 hi
  apply regularized_zeta_derivative_on_upper_box <;> linarith

example : type_of% @B1129S3_boxsides.norm_deriv_box_left := by
  intro s hr h1 h2
  apply regularized_zeta_derivative_on_upper_box <;> linarith

example : type_of% @B1129S3_boxsides.norm_deriv_box_right := by
  intro s hr h1 h2
  apply regularized_zeta_derivative_on_upper_box <;> linarith

end LeanLab.HelfgottMajor
