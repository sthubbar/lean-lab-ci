import LeanLab.HelfgottMajor.RegularizedZetaBox748
import LeanLab.HelfgottMajor.SPLIT_norm_deriv_LFunctionTrivChar_one_le_near_one
import LeanLab.HelfgottMajor.SPLIT_norm_LFunctionTrivChar_one_box_sides

/-! Estimates for the principal character from Edwards chapter 6.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex

/-- The full right border for the principal character satisfies its sealed
logarithmic derivative bound. -/
theorem principal_right_border_bound :
    type_of% @SplitStripCount.border_principal_logDeriv_le_of_one_le_re := by
  intro u hu h1
  have hr := rectangleBorder_subset_rectangle _ _ hu
  have h := (mem_Rect (by norm_num) (by norm_num) u).mp hr
  obtain ⟨_, hx, hy, hy'⟩ := h
  have hb := (regularized_zeta_right_box_bounds u h1 hx (abs_le.mpr ⟨by change -3 / 2 ≤ u.im at hy; linarith, hy'⟩)).2.2
  linarith

example : type_of% @SplitPrincipalBorder.border_principal_logDeriv_le_near_one :=
  fun u hu h1 _ => principal_right_border_bound u hu h1

example : type_of% @SplitPrincipalNearOne.norm_LFunctionTrivChar₁_one_ge_near_one := by
  intro u hl hu hi
  have ht : |u.im| ≤ 3/2 := by rcases hi with h | h <;> rw [h] <;> norm_num
  linarith [(regularized_zeta_right_box_bounds u hl (by linarith) ht).1]

example : type_of% @SplitPrincipalNearOne.norm_deriv_LFunctionTrivChar₁_one_le_near_one := by
  intro u hl hu hi
  have ht : |u.im| ≤ 3/2 := by rcases hi with h | h <;> rw [h] <;> norm_num
  linarith [(regularized_zeta_right_box_bounds u hl (by linarith) ht).2.1]

example : type_of% @SplitPrincipalDerivCauchy.norm_LFunctionTrivChar₁_one_le_box := by
  intro u hl hu _ ht
  exact regularized_zeta_rectangle_norm_le (X := 7/4) (Y := 2)
    hl (by linarith) le_rfl ht le_rfl (by norm_num) (by norm_num)

example : type_of% @B1129S3_box.norm_box_bottom := by
  intro u hl hu ht
  exact regularized_zeta_rectangle_norm_le (X := 7/4) (Y := 2)
    hl (by linarith) le_rfl (by rw [ht]; norm_num) le_rfl (by norm_num) (by norm_num)

example : type_of% @B1129S3_box.norm_box_top := by
  intro u hl hu ht
  exact regularized_zeta_rectangle_norm_le (X := 7/4) (Y := 2)
    hl (by linarith) le_rfl (by rw [ht]; norm_num) le_rfl (by norm_num) (by norm_num)

example : type_of% @B1129S3_box.norm_box_left := by
  intro u hx hl hu
  exact regularized_zeta_rectangle_norm_le (X := 7/4) (Y := 2)
    hx.ge (by linarith) le_rfl (by rw [abs_of_nonneg (by linarith)]; exact hu)
    le_rfl (by norm_num) (by norm_num)

example : type_of% @B1129S3_box.norm_box_right := by
  intro u hx hl hu
  exact regularized_zeta_rectangle_norm_le (X := 7/4) (Y := 2)
    (by linarith) (by linarith) le_rfl (by rw [abs_of_nonneg (by linarith)]; exact hu)
    le_rfl (by norm_num) (by norm_num)

/-- The sixteen midpoint values on the upper box have norm at most two. -/
theorem principal_upper_box_midpoint_bounds :
    (type_of% @B1129S3_boxsides.norm_box_bottom_grid) ∧
    (type_of% @B1129S3_boxsides.norm_box_top_grid) ∧
    (type_of% @B1129S3_boxsides.norm_box_left_grid) ∧
    (type_of% @B1129S3_boxsides.norm_box_right_grid) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k hk
  all_goals have hc : (k : ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  all_goals have hp : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  all_goals first
  | apply regularized_zeta_rectangle_norm_le (X := 31/20) (Y := 2) <;>
      norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, abs_le] <;> (first | constructor <;> linarith | linarith)
  | apply regularized_zeta_rectangle_norm_le (X := 17/10) (Y := 15/8) <;>
      norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, abs_le] <;> (first | constructor <;> linarith | linarith)

end LeanLab.HelfgottMajor
