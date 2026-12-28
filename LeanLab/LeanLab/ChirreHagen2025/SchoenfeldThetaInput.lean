import LeanLab.ChirreHagen2025.Schoenfeld
import LeanLab.ChirreHagen2025.SchoenfeldUpper
import LeanLab.BS2022GRH.SchoenfeldThetaBounds887
import LeanLab.Common.PsiTheta.Bound

/-!
Schoenfeld 1976 pages 337 to 339, Theorem 10 display 6.3.
The lower theta estimate uses the checked prime-power gap.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.SchoenfeldThetaInput

open Real
open LeanLab.BS2022GRH

set_option exponentiation.threshold 1000 in
/-- Schoenfeld page 339, the logarithmic threshold for the finite theta range. -/
private theorem log_ge_709 {x : ℝ} (hx : 1200 ≤ x) : 7.09 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith : 0 < x)]
  apply le_trans _ hx
  by_contra! h
  have hp := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (100 : ℕ) ≠ 0)
  rw [← exp_nat_mul] at hp
  rw [show ((100 : ℕ) : ℝ) * 7.09 = 709 by norm_num] at hp
  have he : exp 709 ≤ (2.7182818286 : ℝ) ^ 709 := by
    rw [show (709 : ℝ) = ↑(709 : ℕ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le _
  have hn : (2.7182818286 : ℝ) ^ 709 ≤ 1200 ^ 100 := by norm_num
  exact not_lt_of_ge (he.trans hn) hp

/-- Schoenfeld page 339, the logarithmic threshold for the intermediate theta range. -/
private theorem log_ge_72 {x : ℝ} (hx : 1400 ≤ x) : 7.2 ≤ log x := by
  have h := log_le_log (by norm_num : (0 : ℝ) < 1400) hx
  have hq := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 175 / 128)
  rw [show (1400 : ℝ) = 2 ^ 10 * (175 / 128) by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow] at h
  norm_num at h hq
  linarith [log_two_gt_d9]

/-- Schoenfeld 1976 Theorem 10 display 6.3. The lab's theta input follows
from RH, CONDITIONAL on the cited Büthe theta estimates and display 6.11. -/
theorem schoenfeldTheta_of_RH (hRH : RiemannHypothesis) : SchoenfeldTheta := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hroot := sqrt_nonneg x
  have hden : 0 < 8 * π := by positivity
  rcases le_or_gt x (10 ^ 8) with hsmall | hlarge
  · have hθ1 := ThetaInputs224.theta_buthe_1e19 x (by linarith) (by norm_num at hsmall ⊢; linarith)
    have hθup : Chebyshev.theta x - x ≤ 0 := by linarith
    have hFromLower {c : ℝ} (hlow : -(c * √x) ≤ Chebyshev.theta x - x)
        (hcoeff : c * (8 * π) ≤ log x ^ 2) :
        |Chebyshev.theta x - x| ≤ √x * log x ^ 2 / (8 * π) := by
      have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).2 hcoeff) hroot
      rw [← mul_div_assoc, mul_comm (√x) c] at h
      exact abs_le.2 ⟨by linarith, hθup.trans (by positivity)⟩
    by_cases h1200 : x < 1200
    · have h := SchoenfeldRW599S76.rosser_walker_599_S76 x hx h1200
      exact abs_le.2 ⟨h.le, hθup.trans (by positivity)⟩
    by_cases h1400 : x < 1400
    · have hθlo := SchoenfeldRW599bS76.rs62_thm19_small_S76 x hx0 (by linarith)
      refine hFromLower (c := 2) (by linarith) ?_
      have hL := log_ge_709 (le_of_not_gt h1200)
      have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7.09) hL 2
      linarith [pi_lt_d4]
    have hθlo := (SchoenfeldThetaBounds887.thm18_of_buthe
      ThetaLeavesS63.buthe2018_display16 ThetaInputs224.theta_buthe_1e19 x hx0 hsmall).1
    refine hFromLower (c := 2.05282) (by linarith) ?_
    have hL := log_ge_72 (le_of_not_gt h1400)
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7.2) hL 2
    linarith [pi_lt_d4]
  · have h16_8 : exp 16 ≤ (10 : ℝ) ^ 8 := by
      rw [show (16 : ℝ) = ↑(16 : ℕ) * 1 by norm_num, exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 16).trans (by norm_num)
    have h16 := h16_8.trans hlarge.le
    have hlog : 16 ≤ log x := (le_log_iff_exp_le hx0).2 h16
    have hψ := abs_le.mp (SchoenfeldUpper.psi_error_of_exp16_with_slack hRH x h16)
    have hgap := (LeanLab.Common.PsiTheta.psi_sub_theta_lt_125 hlarge.le).le
    have hcoef : (1.25 : ℝ) ≤ log x * 2.02 / (8 * π) := by
      apply (le_div_iff₀ hden).2
      linarith [pi_lt_d4]
    have hscale := mul_le_mul_of_nonneg_left hcoef hroot
    rw [← mul_div_assoc, ← mul_assoc] at hscale
    have hsplit : √x * (log x * (log x - 2.02)) / (8 * π) +
        √x * log x * 2.02 / (8 * π) = √x * log x ^ 2 / (8 * π) := by ring
    have hUp := (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans hψ.2
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [hψ.1, hgap, hscale, hsplit]
    · linarith only [hUp, hscale, hsplit, hroot]

/-- Schoenfeld 1976 Theorem 10 display 6.5, the strict one-sided theta bound
used in Chirre and Hagen's Appendix A.2. CONDITIONAL on the cited range estimates. -/
theorem theta_upper_of_RH (hRH : RiemannHypothesis) (x : ℝ) (hx : 0 < x) :
    Chebyshev.theta x - x < √x * log x ^ 2 / (8 * π) := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rw [Chebyshev.theta_eq_zero_of_le_one hx1]
    exact (show 0 - x < 0 by linarith).trans_le (by positivity)
  rcases le_or_gt x (1e19 : ℝ) with hfinite | hlarge
  · have hb := ThetaInputs224.theta_buthe_1e19 x hx1.le hfinite
    have hu : Chebyshev.theta x - x < 0 := by linarith [sqrt_nonneg x]
    exact hu.trans_le (by positivity)
  have h16 : exp 16 ≤ x :=
    (exp_le_exp.mpr (by norm_num : (16 : ℝ) ≤ 40)).trans
      (ThetaLeavesS63.exp40_lt_1e19.trans hlarge).le
  have hψ := (abs_le.mp (SchoenfeldUpper.psi_error_of_exp16_with_slack hRH x h16)).2
  have hup := (sub_le_sub_right (Chebyshev.theta_le_psi x) x).trans hψ
  refine hup.trans_lt (div_lt_div_of_pos_right ?_ (by positivity))
  rw [pow_two]
  have hlog := log_pos hx1
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_left (sub_lt_self _ (by norm_num)) hlog) (sqrt_pos.2 hx)

#print axioms log_ge_709
#print axioms log_ge_72

end LeanLab.ChirreHagen2025.SchoenfeldThetaInput
