import LeanLab.HelfgottMajor.Decomp503a

namespace LeanLab.HelfgottMajor.Decomp269c

open Real SplitGaussian123

/-- LEAF. Class EASY. At zero shift the stronger decay of P0014 display 3.3
on page 10 gives one thousandth of the exponential branch of display 4.34. -/
theorem zero_shift_mellin_le_small_exp (s : ℂ) (h0 : 0 ≤ s.re) (h1 : s.re ≤ 1)
    (hτ : 100 ≤ |s.im|) :
    ‖gaussianMellin 0 s‖ ≤ 0.001 * exp (-0.1598 * |s.im|) := by
  let t := |s.im|
  have ht1 : 1 ≤ t := by linarith
  have hg := Decomp503a.zero_shift_mellin_decay s h0 h1 hτ
  have hp : exp (π / 2) ≤ 9 := by
    calc
      _ ≤ exp 2 := exp_le_exp.mpr (by linarith [pi_lt_four])
      _ = (exp 1) ^ 2 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (exp_nonneg _) exp_one_lt_three.le 2
      _ = _ := by norm_num
  have hpow : t ^ (s.re / 2) ≤ t := by
    calc
      _ ≤ t ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le ht1 (by linarith)
      _ = _ := rpow_one t
  have hdec : exp (-(π / 4) * t) ≤ exp (-0.3 * t) * exp (-0.2902 * t) * exp (-0.1598 * t) := by
    rw [← exp_add, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ π - 3 by linarith [pi_gt_three]) (abs_nonneg s.im)]
  have hlin : t * exp (-0.3 * t) ≤ 10 / 3 := by
    have h := mul_exp_neg_le_exp_neg_one (0.3 * t)
    have h₁ : exp (-1 : ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
    rw [show -(0.3 * t) = -0.3 * t by ring] at h
    linarith
  have he16 : (65536 : ℝ) ≤ exp 16 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_gt_two.le 16
    rw [← exp_nat_mul] at h
    norm_num at h ⊢
    exact h
  have hsmall : exp (-0.2902 * t) ≤ 1 / (65536 : ℝ) := by
    calc
      _ ≤ exp (-16 : ℝ) := exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) he16
  calc
    ‖gaussianMellin 0 s‖ ≤ exp (π / 2) / 2 * t ^ (s.re / 2) * exp (-(π / 4) * t) := hg
    _ ≤ (9 / 2) * t * (exp (-0.3 * t) * exp (-0.2902 * t) * exp (-0.1598 * t)) := by
      gcongr
    _ = (9 / 2) * (t * exp (-0.3 * t)) * exp (-0.2902 * t) * exp (-0.1598 * t) := by ring
    _ ≤ (9 / 2) * (10 / 3) * (1 / 65536) * exp (-0.1598 * t) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (exp_nonneg _)

end LeanLab.HelfgottMajor.Decomp269c
