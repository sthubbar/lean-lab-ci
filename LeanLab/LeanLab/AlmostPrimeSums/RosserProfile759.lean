/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Normalization and residual identities for the constructed sieve functions.
-/
import LeanLab.AlmostPrimeSums.RosserNormalization759
import LeanLab.AlmostPrimeSums.RosserLog759
import LeanLab.AlmostPrimeSums.RosserDelay759
import LeanLab.AlmostPrimeSums.Decomp1527a

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Real Filter Set MeasureTheory
open LeanLab.AlmostPrimeSums.RosserDelay759
open scoped Topology

/-- The common limit of the constructed Jurkat Richert functions is one.
The sum is the normalized Buchstab profile of Opera de Cribro pp. 200
to 201 equation 11.106. The initial constant is the dimension one
constant in BJS p. 5 equation 8. -/
theorem jr1965CommonLimit_eq_one759 : jr1965CommonLimit = 1 := by
  let P : ℝ → ℝ := fun s => jr1965F s + jr1965f s
  let A := jr1965DelayConstant
  have hsub : Ici (1 : ℝ) ⊆ Ioi 0 := fun _ ht => zero_lt_one.trans_le ht.out
  have hcont : ContinuousOn P (Ici 1) :=
    (continuousOn_jr1965F.add continuousOn_jr1965f).mono hsub
  have hA : 0 < A := by dsimp [A, jr1965DelayConstant]; positivity
  have hpos (s : ℝ) (hs : 1 ≤ s) : 0 ≤ P s :=
    add_nonneg (jr1965F_pos (zero_lt_one.trans_le hs)).le
      (jr1965f_nonneg (zero_lt_one.trans_le hs))
  have hM (s : ℝ) (hs : 1 ≤ s) : |P s| ≤ 2 * A := by
    rw [abs_of_nonneg (hpos s hs)]
    exact (add_le_add (jr1965F_le_delayConstant hs) (jr1965f_le_delayConstant hs)).trans_eq
      (by dsimp [A]; ring)
  have hinit (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) : s * P s = A := by
    dsimp [P, A, jr1965DelayConstant]
    rw [jr1965F_initial hs.2, jr1965f_initial hs.2, add_zero]
    field_simp [show s ≠ 0 from (zero_lt_one.trans_le hs.1).ne']
  have hdelay (s : ℝ) (hs : 2 < s) : HasDerivAt (fun t => t * P t) (P (s - 1)) s := by
    convert (hasDerivAt_mul_jr1965F hs).add (hasDerivAt_mul_jr1965f hs) using 1
    · funext t
      dsimp [P]
      ring
    · simp [P, add_comm]
  have hlim : Tendsto P atTop (𝓝 (jr1965CommonLimit + jr1965CommonLimit)) :=
    tendsto_jr1965F_commonLimit.add tendsto_jr1965f_commonLimit
  have he := sieveProfile_limit_eq759 P hcont A (2 * A) _ hA hM hpos hinit hdelay hlim
  dsimp [A, jr1965DelayConstant] at he
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at he
  linarith

/-- On the sealed upper range the global sieve function agrees with
the closed piecewise formula. BJS p. 5 equation 8 on one through five. -/
theorem jr1965F_eq_Fsieve759 {s : ℝ} (_hs : 1 ≤ s) (hs5 : s ≤ 5) :
    jr1965F s = Decomp1527a.Fsieve s := by
  by_cases h3 : s ≤ 3
  · rw [Decomp1527a.Fsieve, ite_eq_left h3, jr1965F_eq_of_le_three h3]
  have h3' : 3 ≤ s := le_of_not_ge h3
  have hr := jr1965F_integral_recurrence (by norm_num : (2 : ℝ) ≤ 3) h3'
  have hInt : (∫ t in (3 : ℝ)..s, jr1965f (t - 1)) =
      (2 * exp eulerMascheroniConstant) * (∫ u in (2 : ℝ)..(s - 1), log (u - 1) / u) := by
    calc
      _ = ∫ t in (3 : ℝ)..s, (2 * exp eulerMascheroniConstant) * (log (t - 1 - 1) / (t - 1)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le h3'] at ht
        dsimp only
        rw [jr1965f_eq_on_two_four (by linarith [ht.1]) (by linarith [ht.2])]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ => log (u - 1) / u) 1]
        norm_num
  rw [jr1965F_eq_of_le_three le_rfl, hInt] at hr
  rw [Decomp1527a.Fsieve, ite_eq_right h3, div_mul_eq_mul_div]
  apply (eq_div_iff (by linarith : s ≠ 0)).mpr
  calc
    jr1965F s * s = s * jr1965F s := mul_comm ..
    _ = _ := by rw [hr]; ring

/-- The global lower sieve function on the range of the sealed lower
theorem. BJS p. 5 equation 8 on two through four. -/
theorem jr1965f_eq_fsieve759 {s : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 4) :
    jr1965f s = Decomp1527a.fsieve s := by
  rcases hs.eq_or_lt with rfl | h
  · rw [jr1965f_initial le_rfl, Decomp1527a.fsieve_two]
  · rw [Decomp1527a.fsieve, ite_eq_right (not_le.mpr h), jr1965f_eq_on_two_four hs hs4]

private theorem exponentially_bounded_shift759 {s : ℝ} (hs : 2 ≤ s)
    (H : ℝ → ℝ) (hH : ContinuousOn H (Ioi 0)) (M : ℝ)
    (hHbound : ∀ t ≥ 1, |H t| ≤ M * exp (-t)) :
    IntegrableOn (fun t => H (t - 1)) (Ioi s) := by
  have hHcont : ContinuousOn (fun t : ℝ => H (t - 1)) (Ioi s) :=
    hH.comp (by fun_prop) (fun _ ht => mem_Ioi.mpr (by linarith [ht.out]))
  have hi : IntegrableOn (fun t : ℝ => (M * exp 1) * exp (-t)) (Ioi s) :=
    (integrableOn_exp_neg_Ioi s).const_mul _
  apply hi.mono' (hHcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := s))] with t ht
  have h := hHbound (t - 1) (by linarith [ht.out])
  rw [show -(t - 1) = 1 + (-t) by ring, exp_add, ← mul_assoc] at h
  simpa only [Real.norm_eq_abs] using h

private theorem residual_integral759 {s : ℝ} (hs : 2 ≤ s)
    (R H : ℝ → ℝ) (hR : ContinuousOn R (Ioi 0)) (hH : ContinuousOn H (Ioi 0))
    (M : ℝ)
    (hRbound : ∀ t ≥ 1, |R t| ≤ M * exp (-t))
    (hHbound : ∀ t ≥ 1, |H t| ≤ M * exp (-t))
    (hderiv : ∀ t > s, HasDerivAt (fun x => x * R x) (-H (t - 1)) t) :
    (∫ t in Ioi s, H (t - 1)) = s * R s := by
  have hInt := exponentially_bounded_shift759 hs H hH M hHbound
  have hlim : Tendsto (fun t : ℝ => t * R t) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun t => M * (t * exp (-t)))
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (zero_le_one.trans ht)]
      exact (mul_le_mul_of_nonneg_left (hRbound t ht) (zero_le_one.trans ht)).trans_eq
        (by ring)
    · simpa only [pow_one, mul_zero] using
        (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul M
  have hRc : ContinuousWithinAt (fun t : ℝ => t * R t) (Ici s) s :=
    (continuousOn_id.mul hR).mono (fun _ ht => mem_Ioi.mpr (by linarith [ht.out])) s (mem_Ici.mpr le_rfl)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hRc (fun t ht => hderiv t ht.out)
    (by
      change IntegrableOn (-(fun t => H (t - 1))) (Ioi s)
      exact hInt.neg) hlim
  rw [integral_neg, zero_sub, neg_inj] at h
  exact h

/-- The upper residual is the tail integral of the lower residual.
This is the normalized delay equation of Iwaniec pp. 172 and 202
equations 1.8 and 1.9. -/
theorem jr1965_upper_stop_integral759 (s : ℝ) (hs : 3 ≤ s) :
    (∫ t in Ioi s, 1 - jr1965f (t - 1)) = s * (jr1965F s - 1) := by
  apply residual_integral759 (by linarith) (fun t => jr1965F t - 1) (fun t => 1 - jr1965f t)
    (continuousOn_jr1965F.sub continuousOn_const) (continuousOn_const.sub continuousOn_jr1965f)
    (jr1965DelayConstant * exp 2)
  · intro t ht
    simpa only [jr1965CommonLimit_eq_one759] using abs_jr1965F_sub_commonLimit_le_exp ht
  · intro t ht
    simpa only [jr1965CommonLimit_eq_one759, abs_sub_comm] using
      abs_jr1965f_sub_commonLimit_le_exp ht
  · intro t ht
    convert (hasDerivAt_mul_jr1965F (by linarith : 2 < t)).sub (hasDerivAt_id t) using 1
    · funext x
      simp [id]
      ring
    · ring

/-- The lower residual is the tail integral of the upper residual.
This is the other normalized delay equation of Iwaniec pp. 172 and 202
equations 1.8 and 1.9. -/
theorem jr1965_lower_stop_integral759 (s : ℝ) (hs : 2 ≤ s) :
    (∫ t in Ioi s, jr1965F (t - 1) - 1) = s * (1 - jr1965f s) := by
  apply residual_integral759 hs (fun t => 1 - jr1965f t) (fun t => jr1965F t - 1)
    (continuousOn_const.sub continuousOn_jr1965f) (continuousOn_jr1965F.sub continuousOn_const)
    (jr1965DelayConstant * exp 2)
  · intro t ht
    simpa only [jr1965CommonLimit_eq_one759, abs_sub_comm] using
      abs_jr1965f_sub_commonLimit_le_exp ht
  · intro t ht
    simpa only [jr1965CommonLimit_eq_one759] using abs_jr1965F_sub_commonLimit_le_exp ht
  · intro t ht
    convert (hasDerivAt_id t).sub (hasDerivAt_mul_jr1965f (by linarith : 2 < t)) using 1
    · funext x
      simp [id]
      ring
    · ring

private theorem truncated_weighted_integral_le759 {s v E : ℝ} (hsv : s ≤ v) (hE : 0 ≤ E)
    (F G : ℝ → ℝ) (hF : IntegrableOn F (Ioi s)) (hG : IntegrableOn G (Ioi s))
    (hFn : ∀ t ∈ Ioi s, 0 ≤ F t) (hGn : ∀ t ∈ Ioi s, 0 ≤ G t) :
    (∫ t in s..v, F t + E * G t) ≤ (∫ t in Ioi s, F t) + E * (∫ t in Ioi s, G t) := by
  have hi := hF.add (hG.const_mul E)
  rw [intervalIntegral.integral_of_le hsv, ← integral_const_mul, ← integral_add hF (hG.const_mul E)]
  apply setIntegral_mono_set hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact add_nonneg (hFn t ht) (mul_nonneg hE (hGn t ht))
  · exact Ioc_subset_Ioi_self.eventuallySubset

/-- The upper child model and its moving error integrate over any
finite interval with the exact parent model and the strict contraction
constant. Derived from Iwaniec equation 1.9 and BJS equation 34. -/
theorem jr1965_upper_child_integral_le759 (s v E : ℝ) (hs : 3 ≤ s) (hsv : s ≤ v) (hE : 0 ≤ E) :
    (∫ t in s..v, (1 - jr1965f (t - 1)) + E * (logScaleFactor759 t * lowerLogWeight759 (t - 1))) ≤
      s * (jr1965F s - 1) + E * ((9999 / 10000 : ℝ) * s * upperLogWeight759 s) := by
  have hFm (t : ℝ) (ht : 1 ≤ t) :
      |1 - jr1965f t| ≤ (jr1965DelayConstant * exp 2) * exp (-t) := by
    simpa only [jr1965CommonLimit_eq_one759, abs_sub_comm] using
      abs_jr1965f_sub_commonLimit_le_exp ht
  have hFi := exponentially_bounded_shift759 (by linarith : 2 ≤ s) (fun t => 1 - jr1965f t)
    (continuousOn_const.sub continuousOn_jr1965f) (jr1965DelayConstant * exp 2) hFm
  have hGi : IntegrableOn (fun t => logScaleFactor759 t * lowerLogWeight759 (t - 1)) (Ioi s) := by
    simpa using weightedLogWeight_integrable759 s (by linarith) false
  have h := truncated_weighted_integral_le759 hsv hE
    (fun t => 1 - jr1965f (t - 1)) (fun t => logScaleFactor759 t * lowerLogWeight759 (t - 1))
    hFi hGi
    (fun t ht => sub_nonneg.mpr (by
      simpa only [jr1965CommonLimit_eq_one759] using
        jr1965f_le_commonLimit (show 1 ≤ t - 1 by linarith [ht.out])))
    (fun t ht => mul_nonneg (logScaleFactor759_nonneg (by linarith [ht.out]))
      (lowerLogWeight759_nonneg (by linarith [ht.out])))
  rw [jr1965_upper_stop_integral759 s hs] at h
  have hG := upperLogWeight_contract759 s (by linarith)
  rw [max_eq_left hs] at hG
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hG hE) _)

/-- The lower child model and its moving error integrate over any
finite interval with the exact parent model and the strict contraction
constant. Derived from Iwaniec equation 1.9 and BJS equation 34. -/
theorem jr1965_lower_child_integral_le759 (s v E : ℝ) (hs : 2 ≤ s) (hsv : s ≤ v) (hE : 0 ≤ E) :
    (∫ t in s..v, (jr1965F (t - 1) - 1) + E * (logScaleFactor759 t * upperLogWeight759 (t - 1))) ≤
      s * (1 - jr1965f s) + E * ((9999 / 10000 : ℝ) * s * lowerLogWeight759 s) := by
  have hFm (t : ℝ) (ht : 1 ≤ t) :
      |jr1965F t - 1| ≤ (jr1965DelayConstant * exp 2) * exp (-t) := by
    simpa only [jr1965CommonLimit_eq_one759] using abs_jr1965F_sub_commonLimit_le_exp ht
  have hFi := exponentially_bounded_shift759 hs (fun t => jr1965F t - 1)
    (continuousOn_jr1965F.sub continuousOn_const) (jr1965DelayConstant * exp 2) hFm
  have hGi : IntegrableOn (fun t => logScaleFactor759 t * upperLogWeight759 (t - 1)) (Ioi s) := by
    simpa using weightedLogWeight_integrable759 s hs true
  have h := truncated_weighted_integral_le759 hsv hE
    (fun t => jr1965F (t - 1) - 1) (fun t => logScaleFactor759 t * upperLogWeight759 (t - 1))
    hFi hGi
    (fun t ht => sub_nonneg.mpr (by
      simpa only [jr1965CommonLimit_eq_one759] using
        commonLimit_le_jr1965F (show 1 ≤ t - 1 by linarith [ht.out])))
    (fun t ht => mul_nonneg (logScaleFactor759_nonneg (by linarith [ht.out]))
      (upperLogWeight759_nonneg (by linarith [ht.out])))
  rw [jr1965_lower_stop_integral759 s hs] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left (lowerLogWeight_contract759 s hs) hE) _)

end LeanLab.AlmostPrimeSums.Decomp1527b
