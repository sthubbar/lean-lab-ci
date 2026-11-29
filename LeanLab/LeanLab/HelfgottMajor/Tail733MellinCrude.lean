import LeanLab.HelfgottMajor.Decomp454j
import LeanLab.HelfgottMajor.Contour457

/-!
The real Gamma comparison and the continued Mellin norm in P0014 display 3.78 on page 29.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733

open Real Set SplitGaussian123

/-- The real Gamma inequality stated immediately after P0014 display 3.78 on page 29. -/
theorem gamma_power_two_le_sqrt_two_pi {x : ℝ} (h0 : 1 / 2 ≤ x) (h1 : x ≤ 3 / 2) :
    (2 : ℝ) ^ x * Gamma x ≤ sqrt (2 * π) := by
  have hx : 0 < x := by linarith
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hlog (t : ℝ) (ht : 0 < t) :
      log ((2 : ℝ) ^ t * Gamma t) = log 2 * t + log (Gamma t) := by
    rw [log_mul (rpow_pos_of_pos h2 _).ne' (Gamma_pos_of_pos ht).ne', log_rpow h2, mul_comm t]
  have hleft : (2 : ℝ) ^ (1 / 2 : ℝ) * Gamma (1 / 2) = sqrt (2 * π) := by
    rw [Gamma_one_half_eq, ← sqrt_eq_rpow, ← sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hright : (2 : ℝ) ^ (3 / 2 : ℝ) * Gamma (3 / 2) = sqrt (2 * π) := by
    rw [← hleft, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one h2.ne',
      Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    ring
  have hcv : ConvexOn ℝ (Ioi 0) (fun t => log 2 * t + log (Gamma t)) := by
    exact ((convexOn_id (convex_Ioi (0 : ℝ))).smul
      (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))).add convexOn_log_Gamma
  have he := hcv.le_max_of_mem_Icc
    (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) ⟨h0, h1⟩
  rw [← hlog x hx, ← hlog (1 / 2) (by norm_num), ← hlog (3 / 2) (by norm_num),
    hleft, hright, max_self] at he
  exact (log_le_log_iff (mul_pos (rpow_pos_of_pos h2 _) (Gamma_pos_of_pos hx))
    (sqrt_pos.2 (by positivity))).mp he

/-- P0014 page 29, display 3.78. Use the continued Mellin transform on the
boundary of the strip. The bound is defined away from the pole at zero. -/
theorem continued_mellin_norm_le_sqrt_pi_half_mul_shift_div (δ : ℝ) (s : ℂ)
    (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1) (hs : s ≠ 0) :
    ‖Contour457.continuedGaussian δ s‖ ≤ sqrt (π / 2) * (1 + 2 * π * |δ|) / ‖s‖ := by
  have hscale : (1 / 2 : ℝ) * sqrt (2 * π) = sqrt (π / 2) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    ring
  have hmoment (z : ℂ) (ha : 1 ≤ z.re) (hb : z.re ≤ 3) :
      ‖gaussianMellin δ z‖ ≤ sqrt (π / 2) := by
    have h := Decomp454j.mellin_norm_le_Gamma δ z (by linarith)
    calc
      _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (z.re / 2) * Gamma (z.re / 2) := h
      _ ≤ (1 / 2 : ℝ) * sqrt (2 * π) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (gamma_power_two_le_sqrt_two_pi (by linarith) (by linarith)) (by norm_num)
      _ = _ := hscale
  have hA := hmoment (s + 2) (by simp; linarith) (by simp; linarith)
  have hB := hmoment (s + 1) (by simp; linarith) (by simp; linarith)
  rw [Contour457.continuedGaussian, norm_div]
  refine (div_le_div_iff_of_pos_right (norm_pos_iff.mpr hs)).mpr ?_
  calc
    _ ≤ ‖Decomp269a.gaussianMellin δ (s + 2)‖ +
        ‖(2 * (π : ℂ) * Complex.I * δ) * Decomp269a.gaussianMellin δ (s + 1)‖ :=
      norm_sub_le _ _
    _ = ‖Decomp269a.gaussianMellin δ (s + 2)‖ +
        (2 * π * |δ|) * ‖Decomp269a.gaussianMellin δ (s + 1)‖ := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 2 * π * |δ| by positivity)
      change ‖gaussianMellin δ (s + 2)‖ + (2 * π * |δ|) * ‖gaussianMellin δ (s + 1)‖ ≤ _
      nlinarith only [hA, h]

/-- The estimate of display 3.78 on page 29 is too large to supply the pointwise
envelope of display 4.34 on page 41 outside the relative shift cutoff. -/
theorem mellin_crude_bound_exceeds_tail_envelope :
    let z : ℂ := (1 / 2 : ℂ) + 100 * Complex.I
    4.226 * (exp (-0.1598 * 100) + exp (-0.1065 * (100 / (π * 3)) ^ 2)) <
      sqrt (π / 2) * (1 + 2 * π * 3) / ‖z‖ := by
  dsimp only
  let z : ℂ := (1 / 2 : ℂ) + 100 * Complex.I
  have hzn : ‖z‖ ≤ 101 := by
    calc
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖100 * Complex.I‖ := norm_add_le _ _
      _ ≤ _ := by norm_num [norm_div, norm_mul]
  have hz : z ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num [z] at hi
  have hr : 1 ≤ sqrt (π / 2) := by
    exact le_sqrt_of_sq_le (by linarith [pi_gt_three])
  have hlo : (0.1 : ℝ) ≤ sqrt (π / 2) * (1 + 2 * π * 3) / ‖z‖ := by
    apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
    have hπ : 19 ≤ 1 + 2 * π * 3 := by linarith [pi_gt_three]
    have h := mul_le_mul hr hπ (by norm_num : (0 : ℝ) ≤ 19) (by positivity)
    linarith
  have h7 : (128 : ℝ) ≤ exp 7 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le 7
    rw [← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have he : exp (-7) ≤ (1 / 128 : ℝ) := by
    rw [exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h7
  have hdiv : (25 / 3 : ℝ) ≤ 100 / (π * 3) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith [pi_lt_four])
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25 / 3) hdiv 2
  have he1 : exp (-0.1598 * 100) ≤ (1 / 128 : ℝ) :=
    (exp_le_exp.mpr (by norm_num : (-0.1598 : ℝ) * 100 ≤ -7)).trans he
  have he2 : exp (-0.1065 * (100 / (π * 3)) ^ 2) ≤ (1 / 128 : ℝ) :=
    (exp_le_exp.mpr (by nlinarith only [hsq] : (-0.1065 : ℝ) * (100 / (π * 3)) ^ 2 ≤ -7)).trans he
  linarith only [hlo, he1, he2]

end LeanLab.HelfgottMajor.Task733
