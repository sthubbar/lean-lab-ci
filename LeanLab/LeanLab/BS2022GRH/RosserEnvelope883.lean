/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The envelope coefficient used in the even induction at s equal to two.
BJS arXiv 2207.09452v2 pp. 6 to 9.
https://arxiv.org/abs/2207.09452v2 -/
import LeanLab.BS2022GRH.Envelope327
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace LeanLab.BS2022GRH.RosserEnvelope883

open Real Set MeasureTheory intervalIntegral

/-- The bound used on the even branch in the proof of BJS v2 Lemma 12
fails at s equal to two for the envelope in Section 2.3. -/
theorem v2_even_envelope_at_two_fails :
    (9214 / 10000 : ℝ) * 2 * hS 2 <
      ∫ t in Ioi (2 : ℝ), hS (t - 1) := by
  let f (t : ℝ) := hS (t - 1)
  let e (t : ℝ) := exp (-(t - 1))
  have hecont : Continuous e := by
    dsimp [e]
    fun_prop
  have hf_meas : Measurable f := by
    unfold f hS
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop
  have he_integrable : IntegrableOn e (Ioi 2) := by
    have heq (t : ℝ) : e t = exp 1 * exp (-t) := by
      dsimp [e]
      rw [← exp_add]
      congr 1
      ring
    rw [show e = (fun t : ℝ => exp 1 * exp (-t)) from funext heq]
    exact (integrableOn_exp_neg_Ioi 2).const_mul (exp 1)
  have hf_nonneg (t : ℝ) (ht : t ∈ Ioi (2 : ℝ)) : 0 ≤ f t :=
    (Envelope327.hS_pos (by change 2 < t at ht; linarith : 1 ≤ t - 1)).le
  have hf_integrable : IntegrableOn f (Ioi 2) := by
    refine he_integrable.mono' hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg t ht)]
    change hS (t - 1) ≤ exp (-(t - 1))
    unfold hS
    split_ifs with h₂ h₃
    · exact exp_le_exp.mpr (by linarith)
    · rfl
    · exact mul_le_of_le_one_left (exp_pos _).le
        ((div_le_one (by linarith : 0 < t - 1)).mpr (by linarith))
  have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hf_integrable.mono_set fun t ht => ha.trans_lt ht.1)
  have he_int (a b : ℝ) :
      (∫ t in a..b, e t) = exp (-(a - 1)) - exp (-(b - 1)) := by
    have hd (t : ℝ) :
        HasDerivAt (fun u : ℝ => -exp (-(u - 1))) (e t) t := by
      have h : HasDerivAt e (-(e t)) t := by
        simpa [e, Function.comp_def] using
          (hasDerivAt_exp (-(t - 1))).comp t (((hasDerivAt_id t).sub_const 1).neg)
      change HasDerivAt (-e) (e t) t
      simpa only [neg_neg] using h.neg
    rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hecont.intervalIntegrable a b)]
    ring
  have h23 : (∫ t in (2 : ℝ)..3, f t) = exp (-2) := by
    calc (∫ t in (2 : ℝ)..3, f t) = ∫ _ in (2 : ℝ)..3, exp (-2) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] at ht
          exact ite_eq_left (by linarith [ht.2] : t - 1 ≤ 2)
      _ = _ := by rw [intervalIntegral.integral_const]; norm_num
  have h34 : (∫ t in (3 : ℝ)..4, f t) = exp (-2) - exp (-3) := by
    calc (∫ t in (3 : ℝ)..4, f t) = ∫ t in (3 : ℝ)..4, e t := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 4)] at ht
          have hleft : 2 ≤ t - 1 := by linarith [ht.1]
          have hright : t - 1 ≤ 3 := by linarith [ht.2]
          dsimp [f, e]
          by_cases h : t - 1 ≤ 2
          · rw [show t - 1 = 2 by linarith, hS, ite_eq_left le_rfl]
          · simp [hS, h, hright]
      _ = _ := by rw [he_int]; norm_num
  have htail (b : ℝ) (hb : 4 ≤ b) :
      (3 / (b - 1)) * e b ≤ f b := by
    dsimp [e, f]
    have h₂ : ¬ (b - 1 ≤ 2) := by linarith
    by_cases h₃ : b - 1 ≤ 3
    · rw [show b - 1 = 3 by linarith, hS, ite_eq_right (by norm_num), ite_eq_left le_rfl]
      norm_num
    · simp [hS, h₂, h₃]
  have htail_int {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) :
      (3 / (b - 1)) * (exp (-(a - 1)) - exp (-(b - 1))) ≤ ∫ t in a..b, f t := by
    rw [← he_int, ← intervalIntegral.integral_const_mul]
    apply integral_mono_on hab ((hecont.const_mul _).intervalIntegrable a b)
      (hi a b (by linarith) hab)
    intro t ht
    exact (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith [ht.1] : 0 < t - 1)
        (by linarith [ht.2] : t - 1 ≤ b - 1)) (exp_pos _).le).trans
      (htail t (ha.trans ht.1))
  have h45 := htail_int (a := 4) (b := 5) (by norm_num) (by norm_num)
  have h56 := htail_int (a := 5) (b := 6) (by norm_num) (by norm_num)
  norm_num at h45 h56
  have h26 : (∫ t in (2 : ℝ)..6, f t) ≤ ∫ t in Ioi (2 : ℝ), f t := by
    rw [integral_of_le (by norm_num : (2 : ℝ) ≤ 6)]
    apply setIntegral_mono_set hf_integrable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hf_nonneg t ht
    · exact Ioc_subset_Ioi_self.eventuallySubset
  rw [← integral_add_adjacent_intervals (hi 2 5 (by norm_num) (by norm_num))
      (hi 5 6 (by norm_num) (by norm_num)),
    ← integral_add_adjacent_intervals (hi 2 4 (by norm_num) (by norm_num))
      (hi 4 5 (by norm_num) (by norm_num)),
    ← integral_add_adjacent_intervals (hi 2 3 (by norm_num) (by norm_num))
      (hi 3 4 (by norm_num) (by norm_num)), h23, h34] at h26
  have hh : 2 * exp (-2) - (1 / 4 : ℝ) * exp (-3) -
      (3 / 20 : ℝ) * exp (-4) - (3 / 5 : ℝ) * exp (-5) ≤
        ∫ t in Ioi (2 : ℝ), f t := by linarith
  have he : (8 / 3 : ℝ) ≤ exp 1 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    norm_num [Finset.sum_range_succ] at h
    exact h
  have hq : exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [exp_neg, inv_le_comm₀ (by positivity) (by norm_num)]
    norm_num
    exact he
  have hq2 : exp (-2) ≤ (3 / 8 : ℝ) ^ 2 := by
    rw [show (-2 : ℝ) = (2 : ℕ) * -1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hq _
  have hq3 : exp (-3) ≤ (3 / 8 : ℝ) ^ 3 := by
    rw [show (-3 : ℝ) = (3 : ℕ) * -1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le hq _
  have hmargin : (9214 / 10000 : ℝ) * 2 <
      2 - (1 / 4 : ℝ) * exp (-1) - (3 / 20 : ℝ) * exp (-2) -
        (3 / 5 : ℝ) * exp (-3) := by
    norm_num at hq2 hq3
    linarith
  rw [hS, ite_eq_left le_rfl]
  apply lt_of_lt_of_le _ hh
  have hscale := mul_lt_mul_of_pos_right hmargin (exp_pos (-2))
  rw [sub_mul, sub_mul, sub_mul, mul_assoc (1 / 4 : ℝ), mul_assoc (3 / 20 : ℝ),
    mul_assoc (3 / 5 : ℝ), ← exp_add, ← exp_add, ← exp_add] at hscale
  norm_num at hscale ⊢
  exact hscale

#print axioms v2_even_envelope_at_two_fails

end LeanLab.BS2022GRH.RosserEnvelope883
