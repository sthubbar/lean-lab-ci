/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task768

open Filter Real Task556a

/-- LEAF. Class EASY. P0088 pages 2, 4 and 16. At epsilon equal to five
sixths take X equal to the square of twice N and H equal to N. All sealed
length bounds hold for large N. The rough cutoff is at most N and the
major arc denominator leaves a minor frequency. -/
theorem low_H_dyadic_parameters {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ n : ℝ in atTop,
      let X := (2 * n) ^ 2
      let P := Real.log X ^ B
      windowY X (5 / 6) = X ∧ X ^ (1 - (5 / 6 : ℝ)) < n ∧ n ≤ X ∧
        n < X ^ (7 / 18 + (5 / 6 : ℝ)) ∧ 1 ≤ P ∧ 2 * P ^ 2 < n ∧
        X ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) ≤ n := by
  have ht : Tendsto (fun n : ℝ => (2 * n) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hs := (isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [eventually_gt_atTop (2 : ℝ), ht.eventually hs] with n hn hs
  let X := (2 * n) ^ 2
  have hn0 : 0 < n := by linarith
  have hX : 3 ≤ X := by dsimp [X]; nlinarith
  have hX1 : 1 < X := by linarith
  have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (by linarith)).mpr
    (Real.exp_one_lt_three.le.trans hX)
  have hL0 : 0 < Real.log X := by linarith
  have hP := Real.one_le_rpow hL hB
  have hr : X ^ (1 / 2 : ℝ) = 2 * n := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_sq (by positivity)
  have hq : X ^ (1 / 4 : ℝ) = Real.sqrt (2 * n) := by
    rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, Real.rpow_mul (by linarith : 0 ≤ X),
      hr, ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt (2 * n) < n := (Real.sqrt_lt' hn0).mpr (by nlinarith)
  change ‖Real.log X ^ (2 * B)‖ ≤ 1 / 8 * ‖X ^ (1 / 2 : ℝ)‖ at hs
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), hr, Real.norm_of_nonneg (by positivity)] at hs
  have hp2 : (Real.log X ^ B) ^ 2 = Real.log X ^ (2 * B) := by
    rw [mul_comm]
    exact (Real.rpow_mul_natCast hL0.le B 2).symm
  dsimp only
  change windowY X (5 / 6) = X ∧ _
  refine ⟨?_, ?_, ?_, ?_, hP, ?_, ?_⟩
  · norm_num [windowY]
  · exact (Real.rpow_le_rpow_of_exponent_le hX1.le (by norm_num : 1 - (5 / 6 : ℝ) ≤ 1 / 4)).trans_lt
      (hq.symm ▸ hsqrt)
  · nlinarith
  · have hle : n ≤ X := by dsimp [X]; nlinarith
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num : (1 : ℝ) < 7 / 18 + 5 / 6)
    exact hle.trans_lt (by simpa only [Real.rpow_one] using hpow)
  · rw [hp2]; linarith
  · have hi : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg]; exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP (by norm_num))
    calc _ ≤ X ^ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left hi (by positivity)
         _ ≤ n := by rw [mul_one, hq]; exact hsqrt.le

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_dyadic_parameters
