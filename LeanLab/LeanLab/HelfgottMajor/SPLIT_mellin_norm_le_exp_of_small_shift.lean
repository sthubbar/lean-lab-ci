import LeanLab.HelfgottMajor.Decomp511a
import LeanLab.HelfgottMajor.SPLIT_zero_shift_mellin_le_small_exp

/-!
An explicit decay bound for small Gaussian shifts in P0014.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp269c
open Real SplitGaussian123

private theorem saddle_exponent_ge_of_twenty_five_le {r : ℝ} (hr : 25 ≤ r) :
    0.4798 ≤ BookE.E r := by
  have hr0 : 0 < r := by linarith
  let u := BookE.ups r
  have hu : u = sqrt ((1 + sqrt (1 + r ^ 2)) / 2) := rfl
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hu2 : u ^ 2 = (1 + sqrt (1 + r ^ 2)) / 2 := by
    rw [hu, sq_sqrt (by positivity)]
  have hslo : r ≤ sqrt (1 + r ^ 2) := le_sqrt_of_sq_le (by nlinarith)
  have hshi : sqrt (1 + r ^ 2) ≤ 1 + r :=
    (sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
  have hu1 : 1 ≤ u := by nlinarith
  have hx3 : 3 ≤ sqrt (u ^ 2 - 1) := le_sqrt_of_sq_le (by nlinarith)
  have hx0 : 0 < sqrt (u ^ 2 - 1) := by linarith
  have hinv : (sqrt (u ^ 2 - 1))⁻¹ ≤ 1 / 3 := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hx3
  have hatan := (arctan_le_self (inv_nonneg.mpr hx0.le)).trans hinv
  rw [arctan_inv_of_pos hx0] at hatan
  have hub : u ≤ 1 + r / 8 := by
    have hru := mul_le_mul_of_nonneg_right hr hr0.le
    have hsq : u ^ 2 ≤ (1 + r / 8) ^ 2 := by nlinarith
    by_contra! hb
    exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ hb (by positivity) (by norm_num))
  have hfrac : (u - 1) / r ≤ 1 / 8 := by
    apply (div_le_iff₀ hr0).2
    linarith
  unfold BookE.E
  change 0.4798 ≤ arccos (1 / u) / 2 - (u - 1) / r
  rw [BookE.arccos_inv hu1]
  linarith [pi_gt_d2]

private theorem exp_pi_half_le_nine : exp (π / 2) ≤ 9 := by
  calc
    _ ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
    _ = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_nonneg _) exp_one_lt_three.le 2
    _ = _ := by norm_num

/-- In the closed strip at the paper cutoff, assume the height is at least 25 times
the square of pi times the shift. The Mellin norm is at most ten times the height
times exp of minus 0.4798 times the height. This combines P0014 page 9 displays
3.2 and 3.3 with the coefficient bounds on pages 27 and 28. -/
theorem mellin_norm_le_exp_of_small_shift (δ : ℝ) (s : ℂ) (hσ0 : 0 ≤ s.re)
    (hσ1 : s.re ≤ 1) (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|)
    (hδ : 25 * (π * δ) ^ 2 ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤ 10 * |s.im| * exp (-0.4798 * |s.im|) := by
  let t := |s.im|
  have ht : 100 ≤ t := (le_max_left _ _).trans hτ
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hdt : 4 * π ^ 2 * |δ| ≤ t := (le_max_right _ _).trans hτ
  have hs : sqrt t ≤ t := sqrt_le_self_iff.mpr (Or.inr ht1)
  have heπ : exp (-(π / 4) * t) ≤ exp (-0.3 * t) * exp (-0.4798 * t) := by
    rw [← exp_add, exp_le_exp, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) ht0.le
  by_cases hδ0 : δ = 0
  · subst δ
    have hg := Decomp503a.zero_shift_mellin_decay s hσ0 hσ1 ht
    have hp : t ^ (s.re / 2) ≤ t := by
      simpa only [rpow_one] using
        (rpow_le_rpow_of_exponent_le ht1 (by linarith : s.re / 2 ≤ (1 : ℝ)))
    have he : exp (-(π / 4) * t) ≤ exp (-0.4798 * t) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [pi_gt_d2]) ht0.le)
    calc
      _ ≤ exp (π / 2) / 2 * t ^ (s.re / 2) * exp (-(π / 4) * t) := hg
      _ ≤ (9 / 2 : ℝ) * t * exp (-0.4798 * t) := by gcongr; exact exp_pi_half_le_nine
      _ ≤ _ := by gcongr; norm_num
  by_cases hsign : 0 < δ * s.im
  · have hg := Decomp511a.same_sign_contour δ s hσ0 hσ1 ht hsign
    have hc := Decomp511a.sameCoefficient_le s.re t δ hσ1 ht hdt
    have hpoly : 9 * t * exp (-0.3 * t) ≤ 1 :=
      (Decomp511a.polynomial_error_absorption t ht).trans (by norm_num)
    calc
      _ ≤ Decomp511a.sameCoefficient s.re t δ * exp (-(π / 4) * t) := hg
      _ ≤ (9 * t * sqrt t) * (exp (-0.3 * t) * exp (-0.4798 * t)) :=
        mul_le_mul hc heπ (exp_nonneg _) (by positivity)
      _ = (9 * t * exp (-0.3 * t)) * sqrt t * exp (-0.4798 * t) := by ring
      _ ≤ 1 * t * exp (-0.4798 * t) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have hsg : δ * s.im < 0 := by
    apply lt_of_le_of_ne (le_of_not_gt hsign)
    exact mul_ne_zero hδ0 (abs_pos.mp ht0)
  have hden : 0 < (π * δ) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero pi_pos.ne' hδ0)
  have hr : 25 ≤ t / (π * δ) ^ 2 := (le_div_iff₀ hden).2 hδ
  have hE := saddle_exponent_ge_of_twenty_five_le hr
  have hq : (1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2 ≥ (25 / 32 : ℝ) * t := by
    have h := (le_div_iff₀ hden).mp hr
    have hm := mul_le_mul_of_nonneg_right h ht0.le
    have hT : t ^ 2 = s.im ^ 2 := sq_abs _
    rw [div_pow, ge_iff_le, ← hT, ← mul_div_assoc]
    apply (le_div_iff₀ hden).2
    nlinarith only [hm, sq_nonneg t]
  have hl : Decomp511a.lastCoefficient s.re t δ ≤ 1 := by
    have htS : 10 ≤ sqrt t := le_sqrt_of_sq_le (by nlinarith)
    have htD : 2 * π ≤ t / (2 * π * |δ|) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * π * |δ|)]
      nlinarith
    have hmin : 1 ≤ min (t / (2 * π * |δ|)) (5 / 4 * sqrt t) :=
      le_min (by linarith [pi_gt_three]) (by linarith)
    exact (Decomp511a.lastCoefficient_le s.re t δ hσ1 hδ0 ht hdt).trans
      (inv_le_one_of_one_le₀ hmin)
  have hm : Decomp511a.mainCoefficient s.re t δ *
      exp (-BookE.E (t / (π * δ) ^ 2) * t) ≤ 4.217 * exp (-0.4798 * t) := by
    apply mul_le_mul (Decomp511a.mainCoefficient_le s.re t δ hσ0 hσ1 hδ0 ht hdt)
      (exp_le_exp.mpr (by nlinarith)) (exp_nonneg _) (by norm_num)
  have hf : Decomp511a.firstCoefficient s.re t * exp (-0.4798 * t) ≤
      (1.0242 * t) * exp (-0.4798 * t) := by
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    exact (Decomp511a.firstCoefficient_le s.re t hσ1 ht).trans
      (mul_le_mul (Decomp511a.first_prefactor_le t ht) hs (sqrt_nonneg _) (by norm_num))
  have hg : Decomp511a.lastCoefficient s.re t δ *
      exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2) ((25 / 32 : ℝ) * t)) ≤
      exp (-0.4798 * t) := by
    rw [min_eq_right hq, ← one_mul (exp (-0.4798 * t))]
    exact mul_le_mul hl (exp_le_exp.mpr (by linarith)) (exp_nonneg _) zero_le_one
  have hopen := Decomp511a.opposite_sign_contour δ s hσ0 hσ1 ht hsg
  have hlast := mul_le_mul_of_nonneg_right
    (show 4.217 + 1.0242 * t + 1 ≤ 10 * t by linarith) (exp_nonneg (-0.4798 * t))
  linarith only [hm, hf, hg, hopen, hlast]

end LeanLab.HelfgottMajor.Decomp269c
