import LeanLab.BS2022GRH.SchoenfeldD611S76

/-!
Schoenfeld 1976 page 339, the range starting at the exponential of 16.
The arithmetic for alpha5 follows SchoenfeldThm10S70.alpha5_e16.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.SchoenfeldUpper

open Real LeanLab.BS2022GRH.SchoenfeldThm10S70

/-- Schoenfeld 1976 page 339, a lower bound for the constant at the selected cutoff. -/
private theorem alpha5_ge_at_exp16 : 2.02 ≤ alpha5 (exp 16) := by
  have hs : √(exp 16) = exp 8 := by
    rw [show (16:ℝ) = 8 + 8 by norm_num, exp_add, sqrt_mul_self (exp_pos 8).le]
  have hl : log (exp 16) = 16 := log_exp 16
  have hll : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  have hE : 2980 < exp 8 := by
    have := exp_one_gt_d9
    have h : exp 8 = exp 1 ^ 8 := by rw [← exp_nat_mul]; norm_num
    rw [h]
    have : (2.9809 : ℝ) * 1000 < 2.7182818283 ^ 8 := by norm_num
    nlinarith [pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num : (8:ℕ) ≠ 0)]
  have hL2 := log_two_gt_d9
  have hpi := pi_gt_three
  have hpi4 := pi_lt_d4
  have h2pi : log (2 * π) < 2 := by
    rw [log_lt_iff_lt_exp (by positivity)]
    have : (7.3 : ℝ) < exp 2 := by
      have h := exp_one_gt_d9
      have : exp 2 = exp 1 ^ 2 := by rw [← exp_nat_mul]; norm_num
      rw [this]; nlinarith
    linarith
  have h2pi0 : 0 < log (2 * π) := log_pos (by linarith)
  unfold alpha5
  simp only [hs, hl, hll]
  set E := exp 8
  set a2 := 16 / (π * E) with ha2
  have ha2p : 0 < a2 := by positivity
  have ha2u : a2 < 0.002 := by
    rw [ha2, div_lt_iff₀ (by positivity)]; nlinarith
  have hd1 : a2 * (1 + a2) / (2 + a2) ≤ 0.0011 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hd1p : 0 ≤ a2 * (1 + a2) / (2 + a2) := by positivity
  set a3 := 2 * (4 * log 2) - 2 * (1 + a2 * (1 + a2) / (2 + a2)) with ha3
  have ha3l : 3.5429 ≤ a3 := by rw [ha3]; linarith
  have ha3u : a3 ≤ 5.6 := by rw [ha3]; linarith [log_two_lt_d9]
  have ha4 : 6.0417 ≤ 2 * a3 - (a3 ^ 2 + 4.152828) / 16 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha3l) (sub_nonneg.mpr ha3u)]
  have hπE : 3.14 * 2980 < π * E := mul_lt_mul'' pi_gt_d2 hE (by norm_num) (by norm_num)
  have ha1 : (16:ℝ) ^ 2 / (π * E) / 2 ≤ 0.014 := by
    rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
  have hlast : 8 * π * log (2 * π) / (E * 16) ≤ 0.002 := by
    have hp2 : π * log (2 * π) < 3.1416 * 2 := mul_lt_mul'' hpi4 h2pi pi_pos.le h2pi0.le
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith


/-- Schoenfeld 1976 page 339, display 6.11 with the cutoff at the exponential of 16.
CONDITIONAL on the cited Rosser and Schoenfeld estimates in display 6.11. -/
theorem psi_error_of_exp16_with_slack (hRH : RiemannHypothesis) (y : ℝ) (hy : exp 16 ≤ y) :
    |Chebyshev.psi y - y| ≤ √y * (log y * (log y - 2.02)) / (8 * π) := by
  have h16 : (82800 : ℝ) ≤ exp 16 := by
    rw [show (16 : ℝ) = ↑(16 : ℕ) * 1 by norm_num, exp_nat_mul]
    calc
      (82800 : ℝ) ≤ (2.7 : ℝ) ^ 16 := by norm_num
      _ ≤ exp 1 ^ 16 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
  have hy0 : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have h := LeanLab.BS2022GRH.SchoenfeldD611S76.display_6_11_S76 hRH (exp 16) y h16 hy
  have hmul : log y * (log y - alpha5 (exp 16)) ≤ log y * (log y - 2.02) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left alpha5_ge_at_exp16 _) (log_nonneg hy1)
  have hbound := h.le.trans (div_le_div_of_nonneg_right hmul (by positivity))
  have he : (log y * (log y - 2.02)) / (8 * π * √y) * y = √y * (log y * (log y - 2.02)) / (8 * π) := by
    field_simp [pi_ne_zero, (sqrt_pos.2 hy0).ne']
    rw [sq_sqrt hy0.le]
  have hh := mul_le_mul_of_nonneg_right hbound hy0.le
  rwa [div_mul_cancel₀ _ hy0.ne', he] at hh

/-- Schoenfeld 1976 page 339, equation 6.2 above the exponential of 16.
CONDITIONAL on the cited Rosser and Schoenfeld estimates in display 6.11. -/
theorem psi_error_of_exp16 (hRH : RiemannHypothesis) (y : ℝ) (hy : exp 16 ≤ y) :
    |Chebyshev.psi y - y| ≤ √y * log y ^ 2 / (8 * π) := by
  apply (psi_error_of_exp16_with_slack hRH y hy).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hlog := log_nonneg ((one_le_exp (by norm_num : (0 : ℝ) ≤ 16)).trans hy)
  rw [show log y ^ 2 = log y * log y by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hlog) (sqrt_nonneg y)

#print axioms alpha5_ge_at_exp16
end LeanLab.ChirreHagen2025.SchoenfeldUpper
