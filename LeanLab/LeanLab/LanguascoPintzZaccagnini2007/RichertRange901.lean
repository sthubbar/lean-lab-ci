import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855

/-!
A restricted case of the zeta growth estimate quoted in Montgomery display 11.6.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Real

/-- Richert 1967 page 98 and Montgomery 1971 page 87, display 11.6.
On this closed strip away from the pole, the elementary linear growth bound fits the quoted envelope. -/
theorem richert_display116_middle901 (s : ℂ)
    (hσ : 1 / 2 ≤ s.re) (hσ' : s.re ≤ 19 / 20) (haway : 1 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤
      4 * (1 + (|s.im| + 2) ^ (100 * (max (1 - s.re) 0) ^ (3 / 2 : ℝ))) *
        log (|s.im| + 2) ^ (2 / 3 : ℝ) := by
  have hs : s ≠ 1 := by
    intro hs
    norm_num [hs] at haway
  have hreg := montgomery_zeta_regular_growth_task855 s hσ
  have heq : riemannZeta s = riemannZeta₀ s + (s - 1)⁻¹ := by
    unfold riemannZeta₀
    rw [ite_eq_right hs]
    abel
  have hnorminv : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ haway
  have hsize : ‖riemannZeta s‖ ≤ 2 * (|s.im| + 2) := by
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have hsnorm := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hsnorm
    linarith
  let w := |s.im| + 2
  have hw : 2 ≤ w := by dsimp [w]; linarith [abs_nonneg s.im]
  let r := max (1 - s.re) 0
  have hr : 1 / 20 ≤ r := (by linarith : 1 / 20 ≤ 1 - s.re).trans (le_max_left _ _)
  have hsmall : 1 ≤ 100 * (1 / 20 : ℝ) ^ (3 / 2 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
    have hsq : ((1 / 20 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = (1 / 20 : ℝ) ^ (3 : ℕ) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      norm_num [Real.rpow_ofNat]
    rw [mul_pow, hsq]
    norm_num
  have hpow : 1 ≤ 100 * r ^ (3 / 2 : ℝ) :=
    hsmall.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by norm_num) hr (by norm_num)) (by norm_num))
  have hwle : w ≤ w ^ (100 * r ^ (3 / 2 : ℝ)) := by
    calc
      w = w ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by linarith) hpow
  have hlog : (1 / 2 : ℝ) ≤ log w := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2) hw
    linarith [Real.log_two_gt_d9]
  have hlogpow : 1 / 2 ≤ log w ^ (2 / 3 : ℝ) := by
    calc
      1 / 2 = (1 / 2 : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
      _ ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) :=
        rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := rpow_le_rpow (by norm_num) hlog (by norm_num)
  change ‖riemannZeta s‖ ≤ 4 * (1 + w ^ (100 * r ^ (3 / 2 : ℝ))) * log w ^ (2 / 3 : ℝ)
  calc
    _ ≤ 2 * w := hsize
    _ = 4 * w * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul (by linarith) hlogpow (by norm_num) (by positivity)

#print axioms richert_display116_middle901

end LeanLab.LPZ2007
