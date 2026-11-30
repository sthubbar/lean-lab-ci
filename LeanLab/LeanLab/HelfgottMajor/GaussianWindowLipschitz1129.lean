import Mathlib

/-!
Lipschitz bound for the real main term `g(t) = √(π / cosh (π t)) exp (a t)` of the twisted
Gaussian on any part of the half line `t ≤ -1`, with constant four times `g(-1)`.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, proof of
display 4.43. The two window theorems are twins of the open leaves
`negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz` and
`negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussianWindowLipschitz1129
open Real

/-- The main term in exponential form. -/
theorem main_term_exp_form (a t : ℝ) :
    Real.sqrt (π / Real.cosh (π * t)) * Real.exp (a * t) =
      Real.sqrt π * Real.exp (a * t - Real.log (Real.cosh (π * t)) / 2) := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hs : Real.sqrt (Real.cosh (π * t)) = Real.exp (Real.log (Real.cosh (π * t)) / 2) := by
    rw [Real.exp_half, Real.exp_log hc]
  rw [Real.sqrt_div Real.pi_pos.le, hs, Real.exp_sub]
  ring

/-- The cosh comparison: `cosh π ≤ (8/7) e^{π (t+1)} cosh (π t)`. -/
theorem cosh_neg_one_le (t : ℝ) :
    Real.cosh (π * (-1 : ℝ)) ≤ 8 / 7 * Real.exp (π * (t + 1)) * Real.cosh (π * t) := by
  have h7 : (7 : ℝ) ≤ Real.exp (2 * π) := by
    have := Real.add_one_le_exp (2 * π)
    have := Real.pi_gt_three
    linarith
  have h1 : Real.exp (π * (-1 : ℝ)) * Real.exp (2 * π) = Real.exp π := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (π * (-1 : ℝ)) * 7 ≤ Real.exp π := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le
  have h3 : Real.exp (π * (t + 1)) * Real.exp (-(π * t)) = Real.exp π := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : 0 ≤ Real.exp (π * (t + 1)) * Real.exp (π * t) :=
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
  have h5 : Real.exp (-(π * (-1 : ℝ))) = Real.exp π := by congr 1; ring
  rw [Real.cosh_eq, Real.cosh_eq, h5]
  nlinarith

/-- For `t ≤ -1` the exponent is at most the exponent at `-1` plus half of `log (8/7)`. -/
theorem exponent_le {a : ℝ} (ha : |a| ≤ π / 2) {t : ℝ} (ht : t ≤ -1) :
    a * t - Real.log (Real.cosh (π * t)) / 2 ≤
      a * (-1 : ℝ) - Real.log (Real.cosh (π * (-1 : ℝ))) / 2 + Real.log (8 / 7) / 2 := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hc1 : 0 < Real.cosh (π * (-1 : ℝ)) := Real.cosh_pos _
  have hl := Real.log_le_log hc1 (cosh_neg_one_le t)
  rw [Real.log_mul (by positivity) hc.ne', Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp] at hl
  have ha' := abs_le.mp ha
  have : 0 ≤ (a + π / 2) * (-(t + 1)) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- For `t ≤ -1`, `exp (h t) ≤ (4/π) exp (h (-1))`. -/
theorem exp_exponent_le {a : ℝ} (ha : |a| ≤ π / 2) {t : ℝ} (ht : t ≤ -1) :
    Real.exp (a * t - Real.log (Real.cosh (π * t)) / 2) ≤
      4 / π * Real.exp (a * (-1 : ℝ) - Real.log (Real.cosh (π * (-1 : ℝ))) / 2) := by
  have h := Real.exp_le_exp.mpr (exponent_le ha ht)
  rw [Real.exp_add, Real.exp_half, Real.exp_log (by norm_num)] at h
  have hs : Real.sqrt (8 / 7) ≤ 4 / π := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d2, Real.pi_pos]
  calc _ ≤ _ := h
    _ = Real.sqrt (8 / 7) * Real.exp (a * (-1 : ℝ) - Real.log (Real.cosh (π * (-1 : ℝ))) / 2) := by
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

/-- General Lipschitz bound on the half line `t ≤ -1`, constant four times the value at `-1`. -/
theorem main_term_real_lipschitz_of_le_neg_one {a : ℝ} (ha : |a| ≤ π / 2) {t₁ t₂ : ℝ}
    (h₁ : t₁ ≤ -1) (h₂ : t₂ ≤ -1) :
    |Real.sqrt (π / Real.cosh (π * t₁)) * Real.exp (a * t₁) -
        Real.sqrt (π / Real.cosh (π * t₂)) * Real.exp (a * t₂)| ≤
      4 * |t₁ - t₂| * (Real.sqrt (π / Real.cosh (π * (-1 : ℝ))) * Real.exp (a * (-1 : ℝ))) := by
  rw [main_term_exp_form, main_term_exp_form, main_term_exp_form]
  have hderiv : ∀ t ∈ Set.Iic (-1 : ℝ), HasDerivWithinAt
      (fun y : ℝ => Real.sqrt π * Real.exp (a * y - Real.log (Real.cosh (π * y)) / 2))
      (Real.sqrt π * (Real.exp (a * t - Real.log (Real.cosh (π * t)) / 2) *
        (a * 1 - Real.sinh (π * t) * (π * 1) / Real.cosh (π * t) / 2))) (Set.Iic (-1 : ℝ)) t := by
    intro t _
    have hc : Real.cosh (π * t) ≠ 0 := (Real.cosh_pos _).ne'
    have d1 : HasDerivAt (fun y : ℝ => π * y) (π * 1) t := (hasDerivAt_id' t).const_mul π
    have d2 : HasDerivAt (fun y : ℝ => a * y) (a * 1) t := (hasDerivAt_id' t).const_mul a
    have d3 := ((d1.cosh.log hc).div_const 2)
    have d4 := ((d2.sub d3).exp).const_mul (Real.sqrt π)
    exact d4.hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Iic (-1 : ℝ),
      ‖Real.sqrt π * (Real.exp (a * t - Real.log (Real.cosh (π * t)) / 2) *
        (a * 1 - Real.sinh (π * t) * (π * 1) / Real.cosh (π * t) / 2))‖ ≤
      4 * (Real.sqrt π * Real.exp (a * (-1 : ℝ) - Real.log (Real.cosh (π * (-1 : ℝ))) / 2)) := by
    intro t ht
    have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
    have hr1 : -1 ≤ Real.sinh (π * t) / Real.cosh (π * t) := by
      rw [le_div_iff₀ hc]
      linarith [Real.cosh_add_sinh (π * t), Real.exp_pos (π * t)]
    have hr2 : Real.sinh (π * t) / Real.cosh (π * t) ≤ 1 := by
      rw [div_le_iff₀ hc]
      linarith [Real.sinh_lt_cosh (π * t)]
    have ha' := abs_le.mp ha
    have hfac : |a * 1 - Real.sinh (π * t) * (π * 1) / Real.cosh (π * t) / 2| ≤ π := by
      have he : a * 1 - Real.sinh (π * t) * (π * 1) / Real.cosh (π * t) / 2 =
          a - Real.sinh (π * t) / Real.cosh (π * t) * (π / 2) := by ring
      rw [he, abs_le]
      constructor <;> nlinarith [Real.pi_pos]
    have hE := exp_exponent_le ha (Set.mem_Iic.mp ht)
    have hsp : 0 ≤ Real.sqrt π := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hsp, abs_of_pos (Real.exp_pos _)]
    calc Real.sqrt π * (Real.exp (a * t - Real.log (Real.cosh (π * t)) / 2) *
          |a * 1 - Real.sinh (π * t) * (π * 1) / Real.cosh (π * t) / 2|)
        ≤ Real.sqrt π * ((4 / π *
            Real.exp (a * (-1 : ℝ) - Real.log (Real.cosh (π * (-1 : ℝ))) / 2)) * π) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hE hfac (abs_nonneg _) (by positivity)) hsp
      _ = _ := by field_simp
  have key := (convex_Iic (-1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Set.mem_Iic.mpr h₂) (Set.mem_Iic.mpr h₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  calc _ ≤ _ := key
    _ = _ := by ring

/-- Twin of the open leaf `negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz`,
P0014 page 43, proof of display 4.43, window from minus sixty seven forty eighths to minus eleven
eighths. -/
theorem negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz_proved {a : ℝ}
    (ha : |a| ≤ π / 2) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    |Real.sqrt (π / Real.cosh (π * t₁)) * Real.exp (a * t₁) -
        Real.sqrt (π / Real.cosh (π * t₂)) * Real.exp (a * t₂)| ≤
      4 * |t₁ - t₂| * (Real.sqrt (π / Real.cosh (π * (-1 : ℝ))) * Real.exp (a * (-1 : ℝ))) :=
  main_term_real_lipschitz_of_le_neg_one ha (by linarith) (by linarith)

/-- Twin of the open leaf `negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz`,
P0014 page 43, proof of display 4.43, window from minus twenty three sixteenths to minus seventeen
twelfths. -/
theorem negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz_proved {a : ℝ}
    (ha : |a| ≤ π / 2) {t₁ t₂ : ℝ}
    (h₁lo : -(23 / 16) ≤ t₁) (h₁hi : t₁ ≤ -(17 / 12))
    (h₂lo : -(23 / 16) ≤ t₂) (h₂hi : t₂ ≤ -(17 / 12)) :
    |Real.sqrt (π / Real.cosh (π * t₁)) * Real.exp (a * t₁) -
        Real.sqrt (π / Real.cosh (π * t₂)) * Real.exp (a * t₂)| ≤
      4 * |t₁ - t₂| * (Real.sqrt (π / Real.cosh (π * (-1 : ℝ))) * Real.exp (a * (-1 : ℝ))) :=
  main_term_real_lipschitz_of_le_neg_one ha (by linarith) (by linarith)

end LeanLab.HelfgottMajor.GaussianWindowLipschitz1129

#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.main_term_exp_form
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.cosh_neg_one_le
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.exponent_le
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.exp_exponent_le
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.main_term_real_lipschitz_of_le_neg_one
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.negative_bottom_gaussian_lower_window_mid_high_main_term_real_lipschitz_proved
#print axioms LeanLab.HelfgottMajor.GaussianWindowLipschitz1129.negative_bottom_gaussian_lower_window_mid_low_main_term_real_lipschitz_proved
