/-
P0059 arXiv 1407.7902v1, pages 5 and 6 Section 2.5 and display 2.32.
Page 6 Theorem 2.4 part a and page 11 Theorem 3.2 part a.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.TableTwoInclusive796
import LeanLab.HelfgottMajor.ZetaFirstGlobal748

namespace LeanLab.KadiriLumley2014.Task807

open Real Task259

/-- The global first-zero certificate verifies the critical line through
ordinate 14.2. P0059 page 6 Theorem 2.4 part a. -/
theorem verified_height_through_14_2 : VerifiedHeight 14.2 := by
  apply TableTwoInclusive796.verified_height_iff_open_strip.mpr
  intro z hz h0 h1 hp hT
  obtain ⟨t, _, _, _, _, hUnique⟩ := LeanLab.HelfgottMajor.zeta_first_strip_zero_global
  rw [hUnique z hz h0 h1 hp hT]
  norm_num

/-- The first zero certificate gives the count in Section 2.5 through ordinate 14.134. -/
theorem zeroCount_eq_zero_through_14_134 {T : ℝ} (hT : T ≤ 14.134) :
    zeroCount T = 0 := by
  unfold zeroCount positiveZeroSum
  calc
    _ = ∑' _ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}, (0 : ℝ) := by
      apply tsum_congr
      intro ρ
      by_cases hp : 0 < ρ.1.im
      · have hfirst := LeanLab.HelfgottMajor.zeta_all_ordinates_first_bound
          ρ.2.1 ρ.2.2.1 ρ.2.2.2
        rw [abs_of_pos hp] at hfirst
        simp [hp, not_lt.mpr (hT.trans hfirst.le)]
      · simp [hp]
    _ = 0 := tsum_zero

/-- Display 2.32 holds from height 2 through height 14.134. -/
theorem rosser_bound_through_14_134 {T : ℝ} (hT : 2 ≤ T) (hT' : T ≤ 14.134) :
    |zeroCount T - countMain T| ≤ countRemainder T := by
  have hT0 : 0 < T := by linarith
  have hpi : 0 < 2 * π := by positivity
  let x := T / (2 * π)
  have hx : 0 < x := div_pos hT0 hpi
  have hx' : x ≤ Real.exp 1 := by
    rw [show x = T / (2 * π) from rfl, div_le_iff₀ hpi]
    have ha : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have hb : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hp := mul_le_mul hb ha (by norm_num) (Real.exp_pos 1).le
    linarith
  have hlog : Real.log x ≤ 1 := (Real.log_le_iff_le_exp hx).mpr hx'
  have hmul : x * (1 - x⁻¹) ≤ x * Real.log x :=
    mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hx) hx.le
  have hcancel : x * (1 - x⁻¹) = x - 1 := by
    rw [mul_sub, mul_one, mul_inv_cancel₀ hx.ne']
  have hmain : (-1 / 8 : ℝ) ≤ countMain T ∧ countMain T ≤ 7 / 8 := by
    change (-1 / 8 : ℝ) ≤ x * Real.log x - x + 7 / 8 ∧ x * Real.log x - x + 7 / 8 ≤ 7 / 8
    rw [hcancel] at hmul
    exact ⟨by linarith, by linarith [mul_le_mul_of_nonneg_left hlog hx.le]⟩
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl : (1 / 2 : ℝ) ≤ Real.log T := hl2.trans (Real.log_le_log (by norm_num) hT)
  have hll : (-1 : ℝ) ≤ Real.log (Real.log T) := by
    rw [Real.le_log_iff_exp_le (by linarith), Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two.le).trans
      (by simpa using hl)
  rw [zeroCount_eq_zero_through_14_134 hT', abs_le]
  unfold countRemainder
  exact ⟨by linarith [hmain.1, hmain.2], by linarith [hmain.1, hmain.2]⟩

/-- Only the part of display 2.32 above height 14.134 remains as a cited input. -/
theorem rosserCountBound_of_above_14_134
    (hHigh : ∀ T : ℝ, 14.134 ≤ T → |zeroCount T - countMain T| ≤ countRemainder T) :
    RosserCountBound := by
  intro T hT
  rcases le_total T 14.134 with h | h
  · exact rosser_bound_through_14_134 hT h
  · exact hHigh T h

end LeanLab.KadiriLumley2014.Task807
