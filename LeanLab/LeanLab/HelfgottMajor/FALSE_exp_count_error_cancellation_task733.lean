import LeanLab.HelfgottMajor.Prep1121TailRepair

/-!
The positive endpoint in the explicit count error integral of P0014.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733

open Real MeasureTheory Set

/-- The error expression following display 4.28 on P0014 page 38 exceeds the
printed proposed replacement for the exponential envelope of display 4.34.
The error function is the one printed in display 4.25 on page 37. -/
theorem exp_count_error_exceeds_derivative_integral
    (q : ℕ) [NeZero q] (T : ℝ) (hT : 1 ≤ T) :
    (1 / 2 : ℝ) * (∫ t in Ioi T, exp (-0.1598 * t) / t) <
      exp (-0.1598 * T) * (0.5 * log ((q : ℝ) * T) + 17.7) +
        ∫ t in Ioi T, (0.1598 * exp (-0.1598 * t)) *
          (0.5 * log ((q : ℝ) * t) + 17.7) := by
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hlog : 0 ≤ log ((q : ℝ) * T) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le hq hT)
  have herror : (17.7 : ℝ) ≤ 0.5 * log ((q : ℝ) * T) + 17.7 := by linarith
  have hpos : 0 ≤ (∫ t in Ioi T, (0.1598 * exp (-0.1598 * t)) *
      (0.5 * log ((q : ℝ) * t) + 17.7)) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hs : 1 ≤ t := hT.trans (mem_Ioi.mp ht).le
    have hl : 0 ≤ log ((q : ℝ) * t) :=
      log_nonneg (one_le_mul_of_one_le_of_one_le hq hs)
    positivity
  have he : IntegrableOn (fun t : ℝ => exp (-0.1598 * t)) (Ioi T) :=
    integrableOn_exp_mul_Ioi (by norm_num) T
  have hdiv (t : ℝ) (ht : t ∈ Ioi T) :
      exp (-0.1598 * t) / t ≤ exp (-0.1598 * t) :=
    div_le_self (exp_nonneg _) (hT.trans ht.le)
  have hi : IntegrableOn (fun t : ℝ => exp (-0.1598 * t) / t) (Ioi T) := by
    have hm : Measurable (fun t : ℝ => exp (-0.1598 * t)) := by fun_prop
    refine he.mono' (hm.div measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : 0 < t := hT0.trans ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hdiv t ht
  have hI := setIntegral_mono_on hi he measurableSet_Ioi hdiv
  rw [integral_exp_mul_Ioi (by norm_num : (-0.1598 : ℝ) < 0)] at hI
  have hp := exp_pos (-0.1598 * T)
  have hE := mul_le_mul_of_nonneg_left herror hp.le
  have hI' : (∫ t in Ioi T, exp (-0.1598 * t) / t) ≤ 8 * exp (-0.1598 * T) := by
    refine hI.trans ?_
    rw [neg_div_neg_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.1598)]
    linarith only [hp]
  have hsmall : 4 * exp (-0.1598 * T) <
      exp (-0.1598 * T) * (0.5 * log ((q : ℝ) * T) + 17.7) := by
    calc
      _ < 17.7 * exp (-0.1598 * T) := mul_lt_mul_of_pos_right (by norm_num) hp
      _ ≤ _ := by rw [mul_comm (17.7 : ℝ)]; exact hE
  exact (show 1 / 2 * _ ≤ 4 * exp (-0.1598 * T) by linarith only [hI']).trans_lt
    (hsmall.trans_le (le_add_of_nonneg_right hpos))

end LeanLab.HelfgottMajor.Task733
