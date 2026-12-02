/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Scalar bounds for the moving logarithmic level.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Real MeasureTheory Set Filter
open scoped Topology

/-- Upper error weight with the normalized cube boundary at three.
Derived from BJS p. 9 equation 26 and p. 12 equation 39. -/
noncomputable def upperLogWeight759 (s : ℝ) : ℝ :=
  3 * exp (-max s 3) / s

/-- Lower error weight on the domain starting at two.
BJS p. 5 equation 7 on this domain. -/
noncomputable def lowerLogWeight759 (s : ℝ) : ℝ :=
  if s ≤ 3 then exp (-s) else 3 * exp (-s) / s

/-- Exact multiplier on an error with exponent minus one third after a
prime is removed from the level. Derived from BJS p. 11 equation 34. -/
noncomputable def logScaleFactor759 (t : ℝ) : ℝ :=
  (t / (t - 1)) ^ (1 / 3 : ℝ)

theorem logScaleFactor759_nonneg {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ logScaleFactor759 t := by
  exact Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _

private theorem logScaleFactor759_le {a t c : ℝ} (ha : 2 ≤ a) (ht : a ≤ t)
    (hc : 0 ≤ c) (hcap : a / (a - 1) ≤ c ^ 3) :
    logScaleFactor759 t ≤ c := by
  have hab : t / (t - 1) ≤ a / (a - 1) := by
    rw [div_le_div_iff₀ (by linarith : 0 < t - 1) (by linarith : 0 < a - 1)]
    nlinarith
  unfold logScaleFactor759
  calc
    _ ≤ (c ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (by linarith) (by linarith)) (hab.trans hcap) (by norm_num)
    _ = c := by rw [← Real.rpow_natCast_mul hc]; norm_num

private theorem logScaleFactor759_le_two {t : ℝ} (ht : 2 ≤ t) :
    logScaleFactor759 t ≤ 63 / 50 :=
  logScaleFactor759_le le_rfl ht (by norm_num) (by norm_num)

private theorem logScaleFactor759_le_three {t : ℝ} (ht : 3 ≤ t) :
    logScaleFactor759 t ≤ 23 / 20 :=
  logScaleFactor759_le (by norm_num) ht (by norm_num) (by norm_num)

private theorem logScaleFactor759_le_four {t : ℝ} (ht : 4 ≤ t) :
    logScaleFactor759 t ≤ 1101 / 1000 :=
  logScaleFactor759_le (by norm_num) ht (by norm_num) (by norm_num)

theorem upperLogWeight759_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ upperLogWeight759 s := by
  unfold upperLogWeight759
  positivity

theorem lowerLogWeight759_nonneg {s : ℝ} (hs : 0 < s) :
    0 ≤ lowerLogWeight759 s := by
  unfold lowerLogWeight759
  split_ifs <;> positivity

private theorem upperLogWeight759_eq_high {s : ℝ} (hs : 3 ≤ s) :
    upperLogWeight759 s = 3 * exp (-s) / s := by
  rw [upperLogWeight759, max_eq_left hs]

private theorem lowerLogWeight759_eq_high {s : ℝ} (hs : 3 ≤ s) :
    lowerLogWeight759 s = 3 * exp (-s) / s := by
  rcases hs.eq_or_lt with rfl | hs
  · unfold lowerLogWeight759
    rw [ite_eq_left le_rfl]
    ring
  · rw [lowerLogWeight759, ite_eq_right (not_le.mpr hs)]

private theorem logWeight759_shift_integrable
    (a : ℝ) (ha : 2 ≤ a) (b : Bool) :
    IntegrableOn (fun t => if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1))
      (Ioi a) := by
  have hbase : IntegrableOn (fun t : ℝ => 3 * exp (1 - t)) (Ioi a) := by
    simp_rw [sub_eq_add_neg, exp_add, ← mul_assoc]
    exact (integrableOn_exp_neg_Ioi a).const_mul _
  have hmeas : Measurable
      (fun t : ℝ => if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1)) := by
    cases b
    · simp only [Bool.false_eq_true, ite_false, lowerLogWeight759]
      apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) <;> fun_prop
    · simp only [ite_true, upperLogWeight759]; fun_prop
  apply hbase.mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 1 ≤ t - 1 := by linarith [ht.out]
  have ht0 : 0 < t - 1 := zero_lt_one.trans_le ht1
  cases b
  · simp only [Bool.false_eq_true, ite_false, Real.norm_eq_abs,
      abs_of_nonneg (lowerLogWeight759_nonneg ht0)]
    by_cases hs : t - 1 ≤ 3
    · rw [lowerLogWeight759, ite_eq_left hs, show -(t - 1) = 1 - t by ring]
      linarith [exp_pos (1 - t)]
    · rw [lowerLogWeight759_eq_high (le_of_not_ge hs), show -(t - 1) = 1 - t by ring]
      exact div_le_self (by positivity) ht1
  · simp only [ite_true, Real.norm_eq_abs, abs_of_nonneg (upperLogWeight759_nonneg ht0)]
    have h := exp_le_exp.mpr (show -max (t - 1) 3 ≤ 1 - t by
      linarith [le_max_left (t - 1) (3 : ℝ)])
    exact (div_le_self (by positivity) ht1).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))

private theorem exp_shift_Ioi759 (a : ℝ) :
    (∫ t in Ioi a, exp (1 - t)) = exp (1 - a) := by
  simp_rw [sub_eq_add_neg, exp_add]
  rw [integral_const_mul, integral_exp_neg_Ioi]

private theorem exp_div_tail_le759 :
    (∫ t in Ioi (3 : ℝ), exp (-t) / t) ≤ (8 / 27 : ℝ) * exp (-3) := by
  let F : ℝ → ℝ := fun t => -exp (-t) * (t⁻¹ - t⁻¹ ^ 2)
  let f : ℝ → ℝ := fun t => exp (-t) * (t⁻¹ - 2 * t⁻¹ ^ 3)
  have hi : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 3) := integrableOn_exp_neg_Ioi 3
  have hi1 (k : ℕ) : IntegrableOn (fun t : ℝ => exp (-t) * t⁻¹ ^ k) (Ioi 3) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (3 : ℝ)))] with t ht
    have ht0 : 0 ≤ t := by linarith [ht.out]
    have ht1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [ht.out])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (exp_nonneg _) (pow_le_one₀ (inv_nonneg.mpr ht0) ht1)
  have hf : IntegrableOn f (Ioi 3) := by
    suffices heq : f = (fun t => exp (-t) * t⁻¹ ^ (1 : ℕ)) -
        (fun t => 2 * (exp (-t) * t⁻¹ ^ (3 : ℕ))) by
      rw [heq]
      exact (hi1 1).sub ((hi1 3).const_mul 2)
    funext t
    dsimp [f]
    ring
  have hd (t : ℝ) (ht : t ∈ Ioi 3) : HasDerivAt F (f t) t := by
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h := ((hasDerivAt_id t).inv ht0)
    have h1 := ((hasDerivAt_neg t).exp.neg).mul (h.sub (h.pow 2))
    convert h1 using 1 <;> first | rfl | (dsimp [F, f, id]; field_simp; ring)
  have hc : ContinuousWithinAt F (Ici 3) 3 := by
    apply ContinuousAt.continuousWithinAt
    dsimp [F]
    fun_prop (disch := norm_num)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
    have hexp := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa [F] using hexp.neg.mul (h.sub (h.pow 2))
  have hF : (∫ t in Ioi (3 : ℝ), f t) = (2 / 9 : ℝ) * exp (-3) := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd hf htend]
    simp [F]
    ring
  calc
    _ ≤ ∫ t in Ioi (3 : ℝ), f t + (2 / 27 : ℝ) * exp (-t) := by
      apply setIntegral_mono_on (by simpa [div_eq_mul_inv] using hi1 1)
        (hf.add (hi.const_mul _)) measurableSet_Ioi
      intro t ht
      have h3 : t⁻¹ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ht.out.le
      have hpow := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [ht.out])) h3 3
      dsimp [f]
      rw [div_eq_mul_inv]
      nlinarith [mul_le_mul_of_nonneg_left hpow (exp_nonneg (-t))]
    _ = _ := by rw [integral_add hf (hi.const_mul _), integral_const_mul, integral_exp_neg_Ioi, hF]; ring

private theorem highLogWeight_tail759 (s : ℝ) (hs : 4 ≤ s) (b : Bool) :
    (∫ t in Ioi s, logScaleFactor759 t *
        (if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1))) ≤
      (9999 / 10000 : ℝ) * (3 * exp (-s)) := by
  have hc : (1101 / 1000 : ℝ) * exp 1 / 3 ≤ 9999 / 10000 := by
    linarith [exp_one_lt_d9]
  have hbase : IntegrableOn (fun t : ℝ => exp (1 - t)) (Ioi s) := by
    simp_rw [sub_eq_add_neg, exp_add]
    exact (integrableOn_exp_neg_Ioi s).const_mul _
  calc
    _ ≤ ∫ t in Ioi s, (1101 / 1000 : ℝ) * exp (1 - t) := by
      apply setIntegral_mono_of_nonneg
      · intro t ht
        have ht2 : 2 ≤ t := by linarith [ht.out]
        have ht1 : 0 < t - 1 := by linarith
        exact mul_nonneg (logScaleFactor759_nonneg ht2)
          (by cases b <;> simp [upperLogWeight759_nonneg ht1, lowerLogWeight759_nonneg ht1])
      · intro t ht
        have h4 : 4 ≤ t := hs.trans ht.out.le
        have hp : 3 ≤ t - 1 := by linarith
        rw [upperLogWeight759_eq_high hp, lowerLogWeight759_eq_high hp, ite_self,
          show -(t - 1) = 1 - t by ring]
        have hw : 3 * exp (1 - t) / (t - 1) ≤ exp (1 - t) := by
          apply (div_le_iff₀ (by linarith : 0 < t - 1)).mpr
          nlinarith [exp_nonneg (1 - t)]
        exact mul_le_mul (logScaleFactor759_le_four h4) hw (by positivity) (by norm_num)
      · exact hbase.const_mul _
    _ = (1101 / 1000 : ℝ) * exp 1 * exp (-s) := by
      rw [integral_const_mul, exp_shift_Ioi759, sub_eq_add_neg, exp_add, mul_assoc]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hc (exp_nonneg (-s))]

private theorem logWeight_tail_four759 (b : Bool) :
    (∫ t in Ioi (4 : ℝ),
        if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1)) ≤
      (8 / 9 : ℝ) * exp (-3) := by
  calc
    _ = ∫ t in Ioi (4 : ℝ), 3 * (exp (-(t - 1)) / (t - 1)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have hp : 3 ≤ t - 1 := by linarith [ht.out]
      dsimp only
      rw [upperLogWeight759_eq_high hp, lowerLogWeight759_eq_high hp, ite_self]
      ring
    _ = 3 * ∫ t in Ioi (3 : ℝ), exp (-t) / t := by
      rw [integral_const_mul]
      congr 1
      let f := fun t : ℝ => exp (-t) / t
      change (∫ t in Ioi (4 : ℝ), f (t - 1)) = ∫ t in Ioi (3 : ℝ), f t
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_right_eq_self ((Ioi (3 : ℝ)).indicator f) (1 : ℝ) (μ := volume)]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : 4 < t
      · rw [indicator_of_mem (show t ∈ Ioi (4 : ℝ) from ht), indicator_of_mem (show t - 1 ∈ Ioi (3 : ℝ) from mem_Ioi.mpr (by linarith))]
      · rw [indicator_of_notMem (show t ∉ Ioi (4 : ℝ) from ht),
          indicator_of_notMem (show t - 1 ∉ Ioi (3 : ℝ) by
            intro h; exact ht (by linarith [h.out]))]
    _ ≤ _ := by linarith [exp_div_tail_le759]

private theorem lowerLogWeight_tail_mid759 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    (∫ t in Ioi s, lowerLogWeight759 (t - 1)) ≤
      (exp 1 - 1 / 9) * exp (-s) := by
  have hi (a : ℝ) (ha : 2 ≤ a) :
      IntegrableOn (fun t => lowerLogWeight759 (t - 1)) (Ioi a) := by
    simpa using logWeight759_shift_integrable a ha false
  have hs := intervalIntegral.integral_interval_add_Ioi
    (hi s (by linarith)) (hi 4 (by norm_num))
  have hmid : (∫ t in s..4, lowerLogWeight759 (t - 1)) = exp (1 - s) - exp (-3) := by
    calc
      _ = ∫ t in s..4, exp (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs4] at ht
        dsimp only
        rw [lowerLogWeight759, ite_eq_left (by linarith [ht.2])]
        congr 1
        ring
      _ = _ := by
        have hi' (a : ℝ) : IntegrableOn (fun t : ℝ => exp (1 - t)) (Ioi a) := by
          simp_rw [sub_eq_add_neg, exp_add]
          exact (integrableOn_exp_neg_Ioi a).const_mul _
        have he := intervalIntegral.integral_interval_add_Ioi (hi' s) (hi' 4)
        rw [exp_shift_Ioi759 (4 : ℝ), exp_shift_Ioi759 s, show (1 : ℝ) - 4 = -3 by norm_num] at he
        linarith
  have htail : (∫ t in Ioi (4 : ℝ), lowerLogWeight759 (t - 1)) ≤ 8 / 9 * exp (-3) := by
    simpa using logWeight_tail_four759 false
  rw [hmid] at hs
  have hcomp : exp (-s) ≤ exp (-3) := exp_le_exp.mpr (by linarith)
  rw [show 1 - s = 1 + (-s) by ring, exp_add] at hs
  nlinarith

/-- The upper stopping integral contracts after the exact child level
loss is retained. The lower limit is the cube cutoff on the shallow
range. Derived from BJS pp. 9 to 12 equations 26, 34 and 39. -/
theorem upperLogWeight_contract759 (s : ℝ) (hs : 1 ≤ s) :
    (∫ t in Ioi (max s 3), logScaleFactor759 t * lowerLogWeight759 (t - 1)) ≤
      (9999 / 10000 : ℝ) * s * upperLogWeight759 s := by
  let a := max s 3
  have ha : 3 ≤ a := le_max_right _ _
  have hsa : s * upperLogWeight759 s = 3 * exp (-a) := by
    unfold upperLogWeight759
    dsimp [a]
    field_simp [show s ≠ 0 by linarith]
  rw [mul_assoc, hsa]
  change (∫ t in Ioi a, logScaleFactor759 t * lowerLogWeight759 (t - 1)) ≤ _
  by_cases ha4 : 4 ≤ a
  · simpa using highLogWeight_tail759 a ha4 false
  · have hcomp : (23 / 20 : ℝ) * (exp 1 - 1 / 9) ≤ (9999 / 10000) * 3 := by
      linarith [exp_one_lt_d9]
    have hi : IntegrableOn (fun t => lowerLogWeight759 (t - 1)) (Ioi a) := by
      simpa using logWeight759_shift_integrable a (by linarith) false
    calc
      _ ≤ ∫ t in Ioi a, (23 / 20 : ℝ) * lowerLogWeight759 (t - 1) := by
        apply setIntegral_mono_of_nonneg
        · intro t ht
          have ht3 := ha.trans ht.out.le
          exact mul_nonneg (logScaleFactor759_nonneg (by linarith))
            (lowerLogWeight759_nonneg (by linarith))
        · intro t ht
          have ht3 := ha.trans ht.out.le
          exact mul_le_mul_of_nonneg_right (logScaleFactor759_le_three ht3)
            (lowerLogWeight759_nonneg (by linarith))
        · exact hi.const_mul _
      _ ≤ (23 / 20 : ℝ) * ((exp 1 - 1 / 9) * exp (-a)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (lowerLogWeight_tail_mid759 ha (le_of_not_ge ha4))
          (by norm_num)
      _ ≤ _ := by
        rw [← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcomp (exp_nonneg _)

private theorem upperLogWeight_tail_low759 {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    (∫ t in Ioi s, upperLogWeight759 (t - 1)) ≤
      3 * exp (-3) * (log 3 - log (s - 1) + 8 / 27) := by
  have hi (a : ℝ) (ha : 2 ≤ a) :
      IntegrableOn (fun t => upperLogWeight759 (t - 1)) (Ioi a) := by
    simpa using logWeight759_shift_integrable a ha true
  have hs := intervalIntegral.integral_interval_add_Ioi
    (hi s hs2) (hi 4 (by norm_num))
  have hmid : (∫ t in s..4, upperLogWeight759 (t - 1)) =
      3 * exp (-3) * (log 3 - log (s - 1)) := by
    calc
      _ = ∫ t in s..4, (3 * exp (-3)) * (1 / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hs4] at ht
        dsimp only
        rw [upperLogWeight759, max_eq_right (by linarith [ht.2])]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => 1 / t) 1,
          integral_one_div_of_pos (by linarith : 0 < s - 1) (by norm_num : 0 < (4 : ℝ) - 1)]
        norm_num only [show (4 : ℝ) - 1 = 3 by norm_num]
        rw [log_div (by norm_num) (by linarith : s - 1 ≠ 0)]
  have htail : (∫ t in Ioi (4 : ℝ), upperLogWeight759 (t - 1)) ≤ 8 / 9 * exp (-3) := by
    simpa using logWeight_tail_four759 true
  linarith

private theorem lower_scalar_low759 {s : ℝ} (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    exp (s - 3) / s * (log 3 - log (s - 1) + 8 / 27) ≤
      exp (-1) / 2 * (log 3 + 8 / 27) := by
  let g : ℝ → ℝ := fun t => t / (t - 1) ^ 2 - log 3 + log (t - 1)
  let J : ℝ → ℝ := fun t => exp (t - 3) / t * (log 3 - log (t - 1) + 8 / 27)
  have hgD (t : ℝ) (ht : 1 < t) :
      HasDerivAt g ((t - 3) * t / (t - 1) ^ 3) t := by
    have ht1 : t - 1 ≠ 0 := by linarith
    have hd := (hasDerivAt_id t).sub_const 1
    have h := ((((hasDerivAt_id t).div (hd.pow 2) (pow_ne_zero _ ht1)).sub_const
      (log 3)).add (hd.log ht1))
    convert h using 1 <;> first | rfl | (dsimp [g, id]; field_simp; ring)
  have hg : AntitoneOn g (Icc 2 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 2 3)
    · exact fun x hx => (hgD x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hgD x
        (by have hh := (interior_subset hx : x ∈ Icc (2 : ℝ) 3); linarith [hh.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : x ∈ Icc (2 : ℝ) 3 := interior_subset hx
      rw [(hgD x (by linarith [hh.1])).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [hh.2]) (by linarith [hh.1]))
        (pow_nonneg (by linarith [hh.1]) _)
  have hlog : log 3 - log 2 ≤ 9 / 20 := by
    rw [← log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
    have hsq := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hrt : sqrt (3 / 2 : ℝ) ≤ 49 / 40 := by
      by_contra! hh
      nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < sqrt (3 / 2 : ℝ) + 49 / 40 by positivity)]
    have hl := log_le_sub_one_of_pos (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3 / 2))
    rw [← hsq, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith
  have hmin : (8 / 27 : ℝ) ≤ g 3 := by
    dsimp [g]
    norm_num only [show (3 : ℝ) - 1 = 2 by norm_num]
    linarith
  have hJ (x : ℝ) (hx : 1 < x) :
      HasDerivAt J (exp (x - 3) / x ^ 2 *
        ((x - 1) * (log 3 - log (x - 1) + 8 / 27) - x / (x - 1))) x := by
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x - 1 ≠ 0 := by linarith
    have hd := hasDerivAt_id x
    have h₁ := (hd.sub_const 3).exp.div hd hx0
    have h₂ := ((hasDerivAt_const x (log 3)).sub ((hd.sub_const 1).log hx1)).add_const (8 / 27)
    convert h₁.mul h₂ using 1 <;> first | rfl | (dsimp [J, id]; field_simp; ring)
  have hanti : AntitoneOn J (Icc 2 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 2 3)
    · exact fun x hx => (hJ x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hJ x
        (by have hh := (interior_subset hx : x ∈ Icc (2 : ℝ) 3); linarith [hh.1])).differentiableAt.differentiableWithinAt
    · intro x hx
      have hh : x ∈ Icc (2 : ℝ) 3 := interior_subset hx
      have hx1 : 0 < x - 1 := by linarith [hh.1]
      have hbound : 8 / 27 ≤ g x := hmin.trans (hg hh ⟨by norm_num, le_rfl⟩ hh.2)
      have hlog' : log 3 - log (x - 1) + 8 / 27 ≤ x / (x - 1) ^ 2 := by
        dsimp [g] at hbound
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog' hx1.le
      have heq : (x - 1) * (x / (x - 1) ^ 2) = x / (x - 1) := by field_simp
      rw [heq] at hmul
      rw [(hJ x (by linarith [hh.1])).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hmul)
  have hm := hanti (show (2 : ℝ) ∈ Icc 2 3 by norm_num) ⟨hs2, hs3⟩ hs2
  change J s ≤ _
  refine hm.trans_eq ?_
  norm_num [J]

private theorem lower_scalar_mid759 {s : ℝ} (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    exp (s - 3) * (log 3 - log (s - 1) + 8 / 27) ≤ 43 / 50 := by
  let x := s - 3
  have hx : 0 ≤ x := sub_nonneg.mpr hs3
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hden : 0 < 2 + x := by linarith
  have hleft : log 3 - log (s - 1) ≤ (1 - x) / (2 + x) := by
    have hp : 0 < s - 1 := by linarith
    have hm := log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hp)
    rw [log_div (by norm_num) hp.ne'] at hm
    convert hm using 1
    dsimp [x]
    field_simp
    ring
  have hnom : 0 ≤ (1 - x) / (2 + x) + 8 / 27 := by positivity
  have hhalf : exp (1 / 2 : ℝ) ≤ 33 / 20 := by
    rw [exp_half 1]
    exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [exp_one_lt_d9]⟩
  have hexp (a b u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) :
      exp (u * a + v * b) ≤ u * exp a + v * exp b :=
    convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv
  have h0 : exp x * ((1 - x) / (2 + x) + 8 / 27) ≤ 43 / 50 := by
    rcases le_or_gt x (1 / 2) with h | h
    · have hchord := hexp 0 (1 / 2) (1 - 2 * x) (2 * x) (by linarith)
        (by linarith) (by ring)
      rw [show (1 - 2 * x) * 0 + (2 * x) * (1 / 2) = x by ring, exp_zero] at hchord
      have hline : exp x ≤ 1 + 13 / 10 * x := by
        linarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 * x by linarith)]
      refine (mul_le_mul_of_nonneg_right hline hnom).trans ?_
      calc
        _ = ((1 + 13 / 10 * x) * (1 - x + 8 / 27 * (2 + x))) / (2 + x) := by
          field_simp
        _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (x - 18 / 65)])
    · have hchord := hexp (1 / 2) 1 (2 - 2 * x) (2 * x - 1)
        (by linarith) (by linarith) (by ring)
      rw [show (2 - 2 * x) * (1 / 2) + (2 * x - 1) * 1 = x by ring] at hchord
      have hline : exp x ≤ 29 / 50 + 107 / 50 * x := by
        linarith [mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 - 2 * x by linarith),
          mul_le_mul_of_nonneg_left (show exp 1 ≤ 68 / 25 by linarith [exp_one_lt_d9])
            (show 0 ≤ 2 * x - 1 by linarith)]
      refine (mul_le_mul_of_nonneg_right hline hnom).trans ?_
      calc
        _ = ((29 / 50 + 107 / 50 * x) * (1 - x + 8 / 27 * (2 + x))) / (2 + x) := by
          field_simp
        _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith [sq_nonneg (x - 27 / 38)])
  have hb : log 3 - log (s - 1) + 8 / 27 ≤ (1 - x) / (2 + x) + 8 / 27 := by linarith
  exact (mul_le_mul_of_nonneg_left hb (exp_nonneg x)).trans h0

/-- The lower stopping integral contracts after retaining the exact
child level loss. Derived from BJS pp. 9 to 11 equations 25 and 34. -/
theorem lowerLogWeight_contract759 (s : ℝ) (hs : 2 ≤ s) :
    (∫ t in Ioi s, logScaleFactor759 t * upperLogWeight759 (t - 1)) ≤
      (9999 / 10000 : ℝ) * s * lowerLogWeight759 s := by
  by_cases hs4 : 4 ≤ s
  · have hh := highLogWeight_tail759 s hs4 true
    rw [mul_assoc, lowerLogWeight759_eq_high (by linarith), mul_div_cancel₀
      (3 * exp (-s)) (show s ≠ 0 by linarith)]
    simpa only [ite_true] using hh
  have hi : IntegrableOn (fun t => upperLogWeight759 (t - 1)) (Ioi s) := by
    simpa using logWeight759_shift_integrable s hs true
  have hmajor (c : ℝ) (hc : 0 ≤ c) (hcap : ∀ t ∈ Ioi s, logScaleFactor759 t ≤ c) :
      (∫ t in Ioi s, logScaleFactor759 t * upperLogWeight759 (t - 1)) ≤
        c * (3 * exp (-3) * (log 3 - log (s - 1) + 8 / 27)) := by
    calc
      _ ≤ ∫ t in Ioi s, c * upperLogWeight759 (t - 1) := by
        apply setIntegral_mono_of_nonneg
        · intro t ht
          have ht2 := hs.trans ht.out.le
          exact mul_nonneg (logScaleFactor759_nonneg ht2) (upperLogWeight759_nonneg (by linarith))
        · intro t ht
          have ht2 := hs.trans ht.out.le
          exact mul_le_mul_of_nonneg_right (hcap t ht) (upperLogWeight759_nonneg (by linarith))
        · exact hi.const_mul _
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (upperLogWeight_tail_low759 hs (le_of_not_ge hs4)) hc
  by_cases hs3 : s ≤ 3
  · have hh := hmajor (63 / 50) (by norm_num) fun t ht =>
      logScaleFactor759_le_two (hs.trans ht.out.le)
    have hexp1 : 0 < exp 1 := exp_pos _
    have hc : (63 / 50 : ℝ) * 3 * (exp (-1) / 2 * (log 3 + 8 / 27)) ≤ 9999 / 10000 := by
      rw [exp_neg]
      have hh : (63 / 50 : ℝ) * 3 * (log 3 + 8 / 27) / 2 ≤ (9999 / 10000) * exp 1 := by
        linarith [log_three_lt_d9, exp_one_gt_d9]
      convert (div_le_iff₀ hexp1).2 hh using 1
      ring
    have hprod : (63 / 50 : ℝ) * 3 *
        (exp (s - 3) / s * (log 3 - log (s - 1) + 8 / 27)) ≤ 9999 / 10000 :=
      (mul_le_mul_of_nonneg_left (lower_scalar_low759 hs hs3) (by norm_num)).trans hc
    rw [lowerLogWeight759, ite_eq_left hs3]
    have hrec : exp (s - 3) / s * (s * exp (-s)) = exp (-3) := by
      field_simp [show s ≠ 0 by linarith]
      rw [← exp_add, show (s - 3) + -s = -3 by ring]
    refine hh.trans ?_
    convert mul_le_mul_of_nonneg_right hprod (show 0 ≤ s * exp (-s) by positivity) using 1
    ring_nf at hrec ⊢
    rw [← hrec]
    ring
  · have h3 : 3 ≤ s := le_of_not_ge hs3
    have hh := hmajor (23 / 20) (by norm_num) fun t ht =>
      logScaleFactor759_le_three (h3.trans ht.out.le)
    rw [mul_assoc, lowerLogWeight759_eq_high h3, mul_div_cancel₀
      (3 * exp (-s)) (show s ≠ 0 by linarith)]
    have hprod := mul_le_mul_of_nonneg_left (lower_scalar_mid759 h3 (le_of_not_ge hs4))
      (by norm_num : (0 : ℝ) ≤ 23 / 20 * 3)
    have hrec : exp (s - 3) * exp (-s) = exp (-3) := by
      rw [← exp_add]; congr 1; ring
    refine hh.trans ?_
    have hhh := mul_le_mul_of_nonneg_right hprod (exp_nonneg (-s))
    calc
      _ = ((23 / 20 : ℝ) * 3 * (exp (s - 3) *
          (log 3 - log (s - 1) + 8 / 27))) * exp (-s) := by rw [← hrec]; ring
      _ ≤ _ := hhh.trans (by nlinarith [exp_nonneg (-s)])

/-- Dividing the level by one prime multiplies the error by the stated
scale factor. This is the logarithmic normalization in BJS p. 11
equation 34 with the exponent of Iwaniec p. 197 equation 8.1. -/
theorem logScaleFactor759_mul_error {D p : ℝ} (hp : 1 < p) (hD : p < D) :
    log (D / p) ^ (-(1 / 3 : ℝ)) =
      log D ^ (-(1 / 3 : ℝ)) * logScaleFactor759 (log D / log p) := by
  have hp0 : 0 < p := by linarith
  have hD0 : 0 < D := hp0.trans hD
  have hlogP : 0 < log p := log_pos hp
  have hlogD : 0 < log D := log_pos (hp.trans hD)
  have hsub : 0 < log D - log p := sub_pos.mpr (log_lt_log hp0 hD)
  have hratio : (log D / log p) / (log D / log p - 1) = log D / (log D - log p) := by
    have hd : log D / log p - 1 = (log D - log p) / log p := by
      field_simp [hlogP.ne']
    rw [hd]
    field_simp [hlogP.ne', hsub.ne']
  rw [logScaleFactor759, hratio, log_div hD0.ne' hp0.ne',
    rpow_neg hsub.le, rpow_neg hlogD.le, div_rpow hlogD.le hsub.le]
  field_simp [(rpow_pos_of_pos hlogD _).ne', (rpow_pos_of_pos hsub _).ne']

/-- Multiplication by the child scale factor preserves integrability
of either shifted error weight on the half line above two.
Derived regularity for BJS p. 11 equation 34. -/
theorem weightedLogWeight_integrable759 (a : ℝ) (ha : 2 ≤ a) (b : Bool) :
    IntegrableOn (fun t => logScaleFactor759 t *
      (if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1))) (Ioi a) := by
  let H : ℝ → ℝ := fun t =>
    if b then upperLogWeight759 (t - 1) else lowerLogWeight759 (t - 1)
  have hmeas : Measurable H := by
    cases b
    · simp only [H, Bool.false_eq_true, ite_false, lowerLogWeight759]
      exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (by fun_prop) (by fun_prop)
    · simp only [H, ite_true, upperLogWeight759]
      fun_prop
  have hg : ContinuousOn logScaleFactor759 (Ioi a) := by
    unfold logScaleFactor759
    exact (continuousOn_id.div (by fun_prop) (fun t ht => by linarith [ht.out])).rpow_const
      (fun _ _ => Or.inr (by norm_num))
  have hc : AEStronglyMeasurable (fun t => logScaleFactor759 t * H t)
      (volume.restrict (Ioi a)) :=
    (hg.aestronglyMeasurable measurableSet_Ioi).mul hmeas.aestronglyMeasurable
  apply ((logWeight759_shift_integrable a ha b).const_mul (63 / 50 : ℝ)).mono' hc
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with t ht
  have ht2 : 2 ≤ t := ha.trans ht.out.le
  have hH : 0 ≤ H t := by
    have ht1 : 0 < t - 1 := by linarith
    cases b
    · simpa [H] using lowerLogWeight759_nonneg ht1
    · simpa [H] using upperLogWeight759_nonneg ht1
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (logScaleFactor759_nonneg ht2) hH)]
  exact mul_le_mul_of_nonneg_right (logScaleFactor759_le_two ht2) hH

/-- The moving level factor is continuous and decreasing above one.
Derived from the exact change of level in BJS p. 11 equation 34. -/
theorem logScaleFactor759_controls :
    ContinuousOn logScaleFactor759 (Ioi 1) ∧ AntitoneOn logScaleFactor759 (Ioi 1) := by
  have hnonzero (t : ℝ) (ht : t ∈ Ioi 1) : t - 1 ≠ 0 := sub_ne_zero.mpr ht.out.ne'
  constructor
  · exact (continuousOn_id.div (continuousOn_id.sub continuousOn_const) hnonzero).rpow_const
      (fun _ _ => Or.inr (by norm_num))
  · intro x hx y hy hxy
    have hx1 : 1 < x := hx
    have hy1 : 1 < y := hy
    apply rpow_le_rpow (div_nonneg (by linarith) (by linarith))
    · rw [div_le_div_iff₀ (sub_pos.mpr hy1) (sub_pos.mpr hx1)]
      nlinarith
    · norm_num

/-- The upper envelope on the positive half line is continuous and
decreasing. Derived from BJS p. 12 equation 39. -/
theorem upperLogWeight759_controls :
    ContinuousOn upperLogWeight759 (Ioi 0) ∧ AntitoneOn upperLogWeight759 (Ioi 0) := by
  constructor
  · unfold upperLogWeight759
    apply ((continuous_id.max continuous_const).continuousOn.neg.rexp.const_mul 3).div continuousOn_id
    exact fun _ ht => ht.out.ne'
  · intro x hx y hy hxy
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (max_le_max_right 3 hxy))) (by norm_num))
      hx hxy

/-- The lower envelope on the positive half line is continuous and
decreasing. BJS p. 5 equation 7. -/
theorem lowerLogWeight759_controls :
    ContinuousOn lowerLogWeight759 (Ioi 0) ∧ AntitoneOn lowerLogWeight759 (Ioi 0) := by
  have he (t : ℝ) (ht : t ∈ Ioi 0) :
      lowerLogWeight759 t = exp (-t) * min 1 (3 / t) := by
    by_cases h : t ≤ 3
    · rw [lowerLogWeight759, ite_eq_left h, min_eq_left
        ((le_div_iff₀ ht.out).mpr (by simpa using h)), mul_one]
    · rw [lowerLogWeight759, ite_eq_right h, min_eq_right
        ((div_le_iff₀ ht.out).mpr (by linarith))]
      ring
  constructor
  · apply ContinuousOn.congr _ he
    exact continuousOn_id.neg.rexp.mul
      (continuous_min.comp_continuousOn (continuousOn_const.prodMk
        (continuousOn_const.div continuousOn_id (fun _ ht => ht.out.ne'))))
  · intro x hx y hy hxy
    rw [he x hx, he y hy]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg hxy))
      (min_le_min_left 1 (div_le_div_of_nonneg_left (by norm_num) hx hxy))
      (le_min zero_le_one (div_nonneg (by norm_num) hy.out.le)) (exp_nonneg _)

end LeanLab.AlmostPrimeSums.Decomp1527b
