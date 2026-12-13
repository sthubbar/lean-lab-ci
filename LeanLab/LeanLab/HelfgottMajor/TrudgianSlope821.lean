import LeanLab.HelfgottMajor.S16Tru12Thm2

/-! The slope and intercept in Trudgian's Method B.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.TrudgianSlope821

open Real

/-- Trudgian 2012, page 1055 after Theorem 1. The slope b of display 5.3
on page 1058 exceeds 0.1027 for either exponent choice in Theorem 2. -/
theorem method_B_slope_gt {θ η : ℝ} (hθ : 1 / 6 ≤ θ) (hη : 0 ≤ η) :
    0.1027 < (2 * θ * (1 + π / 3 - sqrt 3) + (η + 1 / 2) * (sqrt 3 - π / 3)) /
      (2 * π * log 2) := by
  have hslo : (1.732 : ℝ) < sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hshi : sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hθterm := mul_nonneg (sub_nonneg.mpr hθ)
    (show 0 ≤ 1 + π / 3 - sqrt 3 by linarith [pi_gt_three])
  have hηterm := mul_nonneg hη (show 0 ≤ sqrt 3 - π / 3 by linarith [pi_lt_d6])
  have hden : π * log 2 ≤ 3.141593 * 0.6931471808 :=
    mul_le_mul pi_lt_d6.le log_two_lt_d9.le (by positivity) (by norm_num)
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [hθterm, hηterm, hslo, pi_lt_d6, hden]

/-- Trudgian 2012, pages 1055 and 1058, displays 1.5 and 5.2 to 5.3.
For the exponent 1/6 + δ and B = 3/[δ exp 1], imposing slope at most
0.17 forces the printed constant term above 1.998 even before adding 1/t₀. -/
theorem subconvex_intercept_gt {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hb : (2 * (1 / 6 + δ) * (1 + π / 3 - sqrt 3) +
      (η + 1 / 2) * (sqrt 3 - π / 3)) / (2 * π * log 2) ≤ 0.17) :
    1.998 < 1.85 * log (riemannZeta ((1 + η : ℝ) : ℂ)).re +
      0.71 * log (3 / (δ * exp 1)) - 0.58 := by
  let Z := (riemannZeta ((1 + η : ℝ) : ℂ)).re
  let B := 3 / (δ * exp 1)
  change 1.998 < 1.85 * log Z + 0.71 * log B - 0.58
  have hZ : 1 / η ≤ Z := S16Tru12Thm2.inv_le_zeta_real hη
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hslo : (1.732 : ℝ) < sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hshi : sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : π * log 2 ≤ 3.141593 * 0.6931471808 :=
    mul_le_mul pi_lt_d6.le log_two_lt_d9.le (by positivity) (by norm_num)
  rw [div_le_iff₀ (by positivity)] at hb
  have hbox : 0.62 * δ + 0.68 * η ≤ 0.295 := by
    have hd := mul_nonneg hδ.le
      (show 0 ≤ 1 + π / 3 - sqrt 3 - 0.31 by linarith [pi_gt_d6])
    have he := mul_nonneg hη.le
      (show 0 ≤ sqrt 3 - π / 3 - 0.68 by linarith [pi_lt_d6])
    nlinarith only [hb, hden, hslo, pi_lt_d6, hd, he]
  have he : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
  by_cases hsmall : δ ≤ 1 / 6
  · have hZlo : 2.3 ≤ Z := by
      refine le_trans ((le_div_iff₀ hη).2 ?_) hZ
      linarith
    have hlogZ : 0.8 ≤ log Z := by
      apply (le_log_iff_exp_le hZpos).2
      have hprod : exp 0.8 * exp 0.2 = exp 1 := by rw [← exp_add]; norm_num
      have hfactor := mul_le_mul_of_nonneg_left (add_one_le_exp (0.2 : ℝ)) (exp_pos 0.8).le
      linarith
    have hBlo : 6 ≤ B := by
      apply (le_div_iff₀ (mul_pos hδ (exp_pos 1))).2
      have := mul_le_mul hsmall he (exp_pos 1).le (by norm_num)
      linarith
    have hlog3 : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).2 (by linarith)
    have hlog6 := log_le_log (by norm_num : (0 : ℝ) < 2 * 3)
      (show 2 * 3 ≤ B by linarith)
    rw [log_mul (by norm_num) (by norm_num)] at hlog6
    linarith [log_two_gt_d9]
  · have hZlo : 3.4 ≤ Z := by
      refine le_trans ((le_div_iff₀ hη).2 ?_) hZ
      linarith
    have hlogZ : 1.2 ≤ log Z := by
      apply (le_log_iff_exp_le hZpos).2
      have hs : exp 0.2 ≤ 1.25 :=
        (S16Tru12Thm2.exp_le_inv_one_sub (by norm_num : (0.2 : ℝ) < 1)).trans (by norm_num)
      have hprod := mul_le_mul he hs (exp_pos 0.2).le (by norm_num)
      rw [← exp_add] at hprod
      norm_num at hprod
      linarith
    have hBlo : 2 ≤ B := by
      apply (le_div_iff₀ (mul_pos hδ (exp_pos 1))).2
      have := mul_le_mul (show δ ≤ 0.48 by linarith) he (exp_pos 1).le (by norm_num)
      linarith
    linarith [log_le_log (by norm_num) hBlo, log_two_gt_d9]

-- The slope hypothesis holds with both free parameters equal to one hundredth.
example :
    (2 * (1 / 6 + 1 / 100) * (1 + π / 3 - sqrt 3) +
      (1 / 100 + 1 / 2) * (sqrt 3 - π / 3)) / (2 * π * log 2) ≤ 0.17 := by
  rw [div_le_iff₀ (by positivity)]
  have hden : 3 * 0.69 ≤ π * log 2 :=
    mul_le_mul pi_gt_three.le (by linarith [log_two_gt_d9]) (by norm_num) pi_pos.le
  have hs : sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith only [hden, hs, pi_gt_three]

/-- Trudgian 2012, pages 1055 and 1058, displays 1.5 and 5.2 to 5.3.
At θ = η = 1/4 and t₀ = 4 the printed upper bound implies the line of
Theorem 1 for log T ≥ 100. This compares the two right hand sides. -/
theorem printed_bound_at_large_height {T : ℝ} (hT : exp 100 ≤ T) :
    1.85 * log (riemannZeta ((5 / 4 : ℝ) : ℂ)).re + 0.71 * log 2.53 - 0.58 + 1 / 4 +
      ((2 * (1 / 4) * (1 + π / 3 - sqrt 3) + (1 / 4 + 1 / 2) * (sqrt 3 - π / 3)) /
        (2 * π * log 2)) * log T ≤ 1.998 + 0.17 * log T := by
  have hlogT : 100 ≤ log T := (le_log_iff_exp_le ((exp_pos 100).trans_le hT)).2 hT
  let f := fun x : ℝ => x ^ (-(5 / 4 : ℝ))
  have ha : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    intro x hx y _ hxy
    exact rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hi : MeasureTheory.IntegrableOn f (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hp : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ f x :=
    fun x hx => rpow_nonneg (zero_lt_one.trans hx).le _
  have hall := AntitoneOn.summable_of_integrableOn_Ioi (f := f) (N := 1)
    (by simpa using ha) (by simpa using hi) (by simpa using hp)
  have hsum := (summable_nat_add_iff 1).mpr hall
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := f) 1 (by simpa using ha)
    (by simpa using hi) (by simpa using hp)
  simp only [f, Nat.cast_one, integral_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1)
    zero_lt_one, one_rpow] at htail
  have hz : riemannZeta ((5 / 4 : ℝ) : ℂ) = ((∑' n : ℕ, f (n + 1 : ℕ) : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), Complex.ofReal_tsum]
    congr 1
    funext n
    simp only [f, Nat.cast_add, Nat.cast_one, rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1),
      Complex.ofReal_inv, Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ) + 1),
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, one_div]
  have hupper : (riemannZeta ((5 / 4 : ℝ) : ℂ)).re ≤ 5 := by
    rw [hz, Complex.ofReal_re, hsum.tsum_eq_zero_add]
    norm_num [f, Nat.cast_add] at htail ⊢
    linarith
  have hpos : 0 < (riemannZeta ((5 / 4 : ℝ) : ℂ)).re := by
    have h := S16Tru12Thm2.inv_le_zeta_real (η := 1/4) (by norm_num)
    norm_num at h ⊢
    linarith
  have hlogZ : log (riemannZeta ((5 / 4 : ℝ) : ℂ)).re ≤ 1.65 := by
    apply (log_le_log hpos hupper).trans
    rw [show (5 : ℝ) = 2 * 2 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
  have hlogB : log (2.53 : ℝ) ≤ 1 :=
    (log_le_iff_le_exp (by norm_num)).2 (by linarith [exp_one_gt_d9])
  have hs : sqrt 3 < 1.733 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden : 3.141592 * 0.6931 ≤ π * log 2 :=
    mul_le_mul pi_gt_d6.le (by linarith [log_two_gt_d9]) (by norm_num) pi_pos.le
  have hb : (2 * (1 / 4) * (1 + π / 3 - sqrt 3) +
      (1 / 4 + 1 / 2) * (sqrt 3 - π / 3)) / (2 * π * log 2) ≤ 0.155 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hden, hs, pi_gt_d6]
  have hprod := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ log T)
  linarith

end LeanLab.HelfgottMajor.TrudgianSlope821
