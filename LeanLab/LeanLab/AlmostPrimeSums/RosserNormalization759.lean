/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Laplace normalization of the continuous sieve profile.
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.Harmonic.GammaDeriv

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Real Filter Set MeasureTheory
open scoped Topology

/-- The logarithm removes the divergence of the exponential integral
at zero. Derived from Opera de Cribro p. 201, the formula for E before
equation 11.107, by the Gamma derivative at one. -/
theorem expIntegral_log_tendsto759 :
    Tendsto (fun x : ℝ => (∫ t in Ioi x, exp (-t) / t) + log x)
      (𝓝[>] (0 : ℝ)) (𝓝 (-eulerMascheroniConstant)) := by
  have hlogInt : IntegrableOn (fun t : ℝ => exp (-t) * log t) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * exp (-t)) (Ioi 0) := by
      convert integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < -(1 : ℝ) / 2)
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) using 1
      funext t
      simp
    have h2 : IntegrableOn (fun t : ℝ => t * exp (-t)) (Ioi 0) := by
      convert integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : -1 < (1 : ℝ))
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) using 1
      funext t
      simp
    apply ((h1.const_mul (2 : ℝ)).add h2).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    have ht0 : 0 < t := ht
    have habs : |log t| ≤ 2 * t ^ (-(1 : ℝ) / 2) + t := by
      have h := neg_rpow_div_le_log ht0.le one_half_pos
      rw [abs_le]
      constructor
      · have he : -(2 * t ^ (-(1 : ℝ) / 2)) ≤ log t := by
          convert h using 1
          ring_nf
        linarith
      · linarith [log_le_self ht0.le, rpow_nonneg ht0.le (-(1 : ℝ) / 2)]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have hm := mul_le_mul_of_nonneg_right habs (exp_nonneg (-t))
    change exp (-t) * |log t| ≤ 2 * (t ^ (-(1 : ℝ) / 2) * exp (-t)) + t * exp (-t)
    nlinarith
  have hlogTop : Tendsto (fun t : ℝ => exp (-t) * log t) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using
        mul_nonneg (exp_nonneg _) (log_nonneg ht)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht using
        mul_le_mul_of_nonneg_left (log_le_self (zero_le_one.trans ht)) (exp_nonneg (-t))
    · simpa only [pow_one, mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hbyparts (a : ℝ) (ha : 0 < a) :
      (∫ t in Ioi a, exp (-t) / t) =
        -exp (-a) * log a + ∫ t in Ioi a, exp (-t) * log t := by
    have hE : IntegrableOn (fun t : ℝ => exp (-t) * t⁻¹) (Ioi a) := by
      apply ((integrableOn_exp_neg_Ioi a).const_mul a⁻¹).mono' (by fun_prop)
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with t ht
      have ht0 : 0 < t := ha.trans ht.out
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (inv_anti₀ ha ht.out.le) (exp_nonneg (-t))).trans_eq
        (mul_comm ..)
    have hlogA := hlogInt.mono_set (Ioi_subset_Ioi ha.le)
    have hA : Tendsto (fun t : ℝ => exp (-t) * log t) (𝓝[>] a)
        (𝓝 (exp (-a) * log a)) :=
      (((continuous_exp.comp continuous_neg).continuousAt).mul
        (continuousAt_log ha.ne')).continuousWithinAt
    have h := integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun t : ℝ => exp (-t)) (u' := fun t => -exp (-t)) (v := log) (v' := fun t => t⁻¹)
      (fun t _ => by simpa only [mul_neg_one] using (hasDerivAt_neg t).exp)
      (fun t ht => hasDerivAt_log (ha.trans ht.out).ne')
      (by exact hE)
      (by
        convert hlogA.neg using 1
        funext t
        simp [Pi.mul_apply, neg_mul])
      hA hlogTop
    simpa only [div_eq_mul_inv, neg_mul, integral_neg, zero_sub, sub_neg_eq_add] using h
  have hleft : Tendsto (fun x : ℝ => ∫ t in Ioi x, exp (-t) * log t)
      (𝓝[>] (0 : ℝ)) (𝓝 (-eulerMascheroniConstant)) := by
    have hGamma : (∫ t in Ioi (0 : ℝ), exp (-t) * log t) = -eulerMascheroniConstant := by
      simp_rw [mul_comm (exp (_ : ℝ)), ← deriv_Gamma_one_eq_integral_log,
        Real.hasDerivAt_Gamma_one.deriv]
    rw [← hGamma]
    exact (hlogInt.continuousWithinAt_Ici_primitive_Ioi).mono Ioi_subset_Ici_self
  have hsmall : Tendsto (fun x : ℝ => (1 - exp (-x)) * log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero'
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      have h₁ : 0 ≤ 1 - exp (-x) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
      have h₂ : 1 - exp (-x) ≤ x := by linarith [add_one_le_exp (-x)]
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h₁]
      exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
    · have hc : Tendsto (fun x : ℝ => x * log x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        have h : ContinuousWithinAt (fun x : ℝ => x * log x) (Ioi 0) 0 :=
          continuous_mul_log.continuousAt.continuousWithinAt
        simpa only [ContinuousWithinAt, zero_mul] using h
      have ha := (continuous_abs.tendsto 0).comp hc
      apply Tendsto.congr' _ (by simpa using ha)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx0 : 0 < x := hx
      simp [abs_mul, abs_of_nonneg hx0.le]
  apply Tendsto.congr' _ (by simpa only [add_zero] using hleft.add hsmall)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [hbyparts x hx]
  ring


private theorem integrableOn_laplace_pow759 (k : ℕ) {u a : ℝ} (hu : 0 < u) (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ k * exp (-u * t)) (Ioi a) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg k)) zero_lt_one hu
  simpa only [rpow_one, rpow_natCast] using hi.mono_set (Ioi_subset_Ioi ha)

private theorem laplace_integrable759 (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (M : ℝ) (hM : ∀ t ≥ 1, |P t| ≤ M) (k : ℕ)
    {u a : ℝ} (hu : 0 < u) (ha : 1 ≤ a) :
    IntegrableOn (fun t : ℝ => t ^ k * exp (-u * t) * P t) (Ioi a) := by
  have hbase := (integrableOn_laplace_pow759 k hu (zero_le_one.trans ha)).mul_const M
  have hc := hP.mono (fun _ (ht : _ ∈ Ioi a) => ha.trans ht.out.le)
  have hm : ContinuousOn (fun t : ℝ => t ^ k * exp (-u * t) * P t) (Ioi a) :=
    ContinuousOn.mul (by fun_prop) hc
  apply hbase.mono' (hm.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := a))] with t ht
  have ht0 := (zero_le_one.trans ha).trans ht.out.le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg ht0 _) (exp_nonneg _))]
  exact mul_le_mul_of_nonneg_left (hM t (ha.trans ht.out.le)) (by positivity)

/-- Differentiate the Laplace integral for the bounded sieve profile.
This is the dominated differentiation step of the transform on
Opera de Cribro p. 201 before equation 11.107. -/
theorem laplace_sieveProfile_hasDerivAt759 (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (M : ℝ) (hM : ∀ t ≥ 1, |P t| ≤ M) (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => ∫ t in Ioi (1 : ℝ), exp (-v * t) * P t)
      (∫ t in Ioi (1 : ℝ), -(t * exp (-u * t) * P t)) u := by
  let F := fun v t : ℝ => exp (-v * t) * P t
  let F' := fun v t : ℝ => -(t * exp (-v * t) * P t)
  let b := fun t : ℝ => t * exp (-(u / 2) * t) * M
  have hmeas (v : ℝ) : AEStronglyMeasurable (F v) (volume.restrict (Ioi (1 : ℝ))) :=
    ((by fun_prop : ContinuousOn (fun t : ℝ => exp (-v * t)) (Ioi 1)).mul
      (hP.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' u) (volume.restrict (Ioi (1 : ℝ))) :=
    (((by fun_prop : ContinuousOn (fun t : ℝ => t * exp (-u * t)) (Ioi 1)).mul
      (hP.mono Ioi_subset_Ici_self)).neg).aestronglyMeasurable measurableSet_Ioi
  have hint : IntegrableOn (F u) (Ioi 1) := by
    simpa only [F, pow_zero, one_mul] using laplace_integrable759 P hP M hM 0 hu le_rfl
  have hb : IntegrableOn b (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (1 : ℕ) * exp (-(u / 2) * t)) (Ioi (1 : ℝ)) :=
      integrableOn_laplace_pow759 1 (by linarith) (by norm_num)
    simp only [pow_one] at h
    exact h.mul_const M
  have hB : ∀ᵐ t ∂volume.restrict (Ioi (1 : ℝ)), ∀ v ∈ Ioi (u / 2), ‖F' v t‖ ≤ b t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    intro v hv
    have ht0 : 0 ≤ t := by linarith [ht.out]
    have hd : exp (-v * t) ≤ exp (-(u / 2) * t) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [hv.out]) ht0)
    rw [Real.norm_eq_abs, show F' v t = -(t * exp (-v * t) * P t) by rfl, abs_neg, abs_mul,
      abs_of_nonneg (mul_nonneg ht0 (exp_nonneg _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd ht0) (hM t ht.out.le)
      (abs_nonneg _) (by positivity)
  have hdiff (v t : ℝ) : HasDerivAt (fun x => F x t) (F' v t) v := by
    have hd := (((hasDerivAt_id v).neg).mul_const t).exp.mul_const (P t)
    convert hd using 1 <;> first | rfl | (dsimp [F, F', id]; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds (show u / 2 < u by linarith)) (Eventually.of_forall hmeas) hint hmeas'
    hB hb (Eventually.of_forall fun t v _ => hdiff v t)).2

/-- The transformed delay equation for the sum of the sieve functions.
The initial condition and the shift are the Buchstab equation in
Opera de Cribro pp. 200 to 201 equation 11.106. -/
theorem laplace_sieveProfile_moment759
    (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (A M : ℝ) (hM : ∀ t ≥ 1, |P t| ≤ M)
    (hinit : ∀ t ∈ Icc (1 : ℝ) 2, t * P t = A)
    (hdelay : ∀ t > 2, HasDerivAt (fun x => x * P x) (P (t - 1)) t)
    (u : ℝ) (hu : 0 < u) :
    u * (∫ t in Ioi (1 : ℝ), t * exp (-u * t) * P t) =
      exp (-u) * (A + ∫ t in Ioi (1 : ℝ), exp (-u * t) * P t) := by
  let W := fun t : ℝ => t * P t
  let E := fun t : ℝ => exp (-u * t)
  let J := ∫ t in Ioi (1 : ℝ), E t * P t
  have hiE (a : ℝ) (ha : 0 ≤ a) : IntegrableOn E (Ioi a) := by
    simpa only [E, pow_zero, one_mul] using integrableOn_laplace_pow759 0 hu ha
  have hi (a : ℝ) (ha : 1 ≤ a) : IntegrableOn (fun t => W t * E t) (Ioi a) := by
    convert laplace_integrable759 P hP M hM 1 hu ha using 1
    funext t
    dsimp [W, E]
    ring
  have hshiftInt : IntegrableOn (fun t : ℝ => P (t - 1) * E t) (Ioi 2) := by
    have hc : ContinuousOn (fun t : ℝ => P (t - 1)) (Ioi 2) :=
      hP.comp (by fun_prop) (fun _ ht => by
        exact mem_Ici.mpr (by linarith [ht.out]))
    have hce : ContinuousOn E (Ioi 2) := by dsimp [E]; fun_prop
    apply ((hiE 2 (by norm_num)).mul_const M).mono'
      ((hc.mul hce).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (2 : ℝ)))] with t ht
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_right (hM (t - 1) (by linarith [ht.out])) (exp_nonneg _)).trans_eq
      (mul_comm ..)
  have hE' (t : ℝ) : HasDerivAt E (-u * E t) t := by
    simpa only [E, id_eq, mul_one, mul_comm _ (-u)] using ((hasDerivAt_id t).const_mul (-u)).exp
  have hcont : ContinuousOn (W * E) (Ici (1 : ℝ)) := by
    change ContinuousOn (fun t => (t * P t) * E t) _
    exact (continuousOn_id.mul hP).mul (by dsimp [E]; fun_prop)
  have hW2 : W 2 = A := hinit 2 (by norm_num)
  have hnear : Tendsto (W * E) (𝓝[>] (2 : ℝ)) (𝓝 (A * E 2)) := by
    have hc := hcont 2 (show (2 : ℝ) ∈ Ici 1 by norm_num)
    have hsub : Ioi (2 : ℝ) ⊆ Ici 1 :=
      fun _ ht => mem_Ici.mpr (by linarith [ht.out])
    rw [← hW2]
    exact hc.mono hsub
  have hfar : Tendsto (W * E) atTop (𝓝 (0 : ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (g := fun t => t * M * E t)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_nonneg _)]
      unfold W
      rw [abs_mul, abs_of_nonneg (zero_le_one.trans ht)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM t ht) (zero_le_one.trans ht))
        (exp_nonneg _)
    · have hcu : Tendsto (fun t : ℝ => u * t) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos hu).2 tendsto_id
      have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hcu
      have hh' := hh.const_mul (M / u)
      apply Tendsto.congr' _ (by simpa using hh')
      apply Eventually.of_forall
      intro t
      dsimp [E, Function.comp_def]
      field_simp [hu.ne']
  have hIbp := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := E) (u' := fun t => -u * E t) (v := W) (v' := fun t => P (t - 1))
    (fun t _ => hE' t) (fun t ht => hdelay t ht.out)
    (by
      convert hshiftInt using 1
      funext t
      exact mul_comm ..)
    (by
      have h := (hi 2 (by norm_num)).const_mul (-u)
      have hEq : (fun t => -u * E t) * W = (fun t => -u * (W t * E t)) := by
        funext t
        dsimp [Pi.mul_apply]
        ring
      rw [hEq]
      exact h)
    (by simpa only [mul_comm E W, mul_comm] using hnear)
    (by simpa only [mul_comm E W] using hfar)
  have hIbp' :
      (∫ t in Ioi (2 : ℝ), E t * P (t - 1)) =
        -A * E 2 + u * (∫ t in Ioi (2 : ℝ), W t * E t) := by
    have hc : (∫ t in Ioi (2 : ℝ), (-u * E t) * W t) =
        -u * (∫ t in Ioi (2 : ℝ), W t * E t) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      ring
    rw [hc] at hIbp
    linarith
  have hshift : (∫ t in Ioi (2 : ℝ), E t * P (t - 1)) = exp (-u) * J := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi,
      ← integral_sub_right_eq_self ((Ioi (1 : ℝ)).indicator (fun t => exp (-u) * (E t * P t)))
        (1 : ℝ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : 2 < t
    · rw [indicator_of_mem (show t ∈ Ioi (2 : ℝ) from ht),
        indicator_of_mem (show t - 1 ∈ Ioi (1 : ℝ) from mem_Ioi.mpr (by linarith))]
      dsimp [E]
      rw [← mul_assoc, ← exp_add]
      congr 2
      ring
    · rw [indicator_of_notMem (show t ∉ Ioi (2 : ℝ) from ht),
        indicator_of_notMem (show t - 1 ∉ Ioi (1 : ℝ) by
          intro h
          exact ht (by linarith [h.out]))]
  have heval (a : ℝ) : (∫ t in Ioi a, E t) = E a / u := by
    dsimp [E]
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hu)]
    ring
  have hinitI : (∫ t in (1 : ℝ)..2, W t * E t) = A * ((E 1 - E 2) / u) := by
    calc
      _ = ∫ t in (1 : ℝ)..2, A * E t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        change W t * E t = A * E t
        rw [show W t = A from hinit t ht]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_Ioi_sub_Ioi (hiE 1 zero_le_one) (by norm_num : (1 : ℝ) ≤ 2),
          heval, heval, sub_div]
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hi 1 le_rfl) (hi 2 (by norm_num))
  rw [hinitI] at hsplit
  have hsplit' := congrArg (fun x : ℝ => u * x) hsplit
  rw [mul_add] at hsplit'
  have hinitU : u * (A * ((E 1 - E 2) / u)) = A * (E 1 - E 2) := by
    field_simp
  rw [hinitU] at hsplit'
  rw [hshift] at hIbp'
  have hE1 : E 1 = exp (-u) := by simp [E]
  change u * (∫ t in Ioi (1 : ℝ), t * E t * P t) = exp (-u) * (A + J)
  have heq : (∫ t in Ioi (1 : ℝ), t * E t * P t) = ∫ t in Ioi (1 : ℝ), W t * E t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    dsimp [W]
    ring
  rw [heq]
  have ht : u * (∫ t in Ioi (2 : ℝ), W t * E t) = exp (-u) * J + A * E 2 := by
    linarith only [hIbp']
  calc
    _ = A * (E 1 - E 2) + u * (∫ t in Ioi (2 : ℝ), W t * E t) := hsplit'.symm
    _ = _ := by rw [ht, hE1]; ring

/-- The Laplace integral of a bounded nonnegative Buchstab profile.
The delay relation gives a scalar differential equation for its
transform. Derived from Opera de Cribro pp. 200 to 201. -/
theorem laplace_sieveProfile_eq759
    (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (A M : ℝ) (hA : 0 < A) (hM : ∀ t ≥ 1, |P t| ≤ M) (hpos : ∀ t ≥ 1, 0 ≤ P t)
    (hinit : ∀ t ∈ Icc (1 : ℝ) 2, t * P t = A)
    (hdelay : ∀ t > 2, HasDerivAt (fun x => x * P x) (P (t - 1)) t)
    (u : ℝ) (hu : 0 < u) :
    (∫ t in Ioi (1 : ℝ), exp (-u * t) * P t) =
      A * (exp (∫ t in Ioi u, exp (-t) / t) - 1) := by
  let J : ℝ → ℝ := fun v => ∫ t in Ioi (1 : ℝ), exp (-v * t) * P t
  let G : ℝ → ℝ := fun v => log (A + J v)
  have hM0 : 0 ≤ M := (abs_nonneg (P 1)).trans (hM 1 le_rfl)
  have hJ (v : ℝ) : 0 ≤ J v := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ)))] with t ht
    exact mul_nonneg (exp_nonneg _) (hpos t ht.out.le)
  have hA' (v : ℝ) : 0 < A + J v := add_pos_of_pos_of_nonneg hA (hJ v)
  have hderiv (v : ℝ) (hv : 0 < v) : HasDerivAt G (-(exp (-v) / v)) v := by
    have hd := (laplace_sieveProfile_hasDerivAt759 P hP M hM v hv).const_add A
    have hm := laplace_sieveProfile_moment759 P hP A M hM hinit hdelay v hv
    have hval :
        (∫ t in Ioi (1 : ℝ), -(t * exp (-v * t) * P t)) =
          -(exp (-v) * (A + J v) / v) := by
      rw [integral_neg, neg_inj]
      exact (eq_div_iff hv.ne').mpr (by rw [mul_comm]; exact hm)
    rw [hval] at hd
    change HasDerivAt (fun x => A + J x) (-(exp (-v) * (A + J v) / v)) v at hd
    convert hd.log (hA' v).ne' using 1
    field_simp [hv.ne', (hA' v).ne']
  have hJinf : Tendsto J atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero' (g := fun v => M * exp (-v))
    · exact Eventually.of_forall hJ
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
      have hv0 : 0 < v := zero_lt_one.trans_le hv
      have hInt : IntegrableOn (fun t => exp (-v * t) * P t) (Ioi 1) := by
        simpa only [pow_zero, one_mul] using laplace_integrable759 P hP M hM 0 hv0 le_rfl
      have hDom : IntegrableOn (fun t : ℝ => M * exp (-v * t)) (Ioi 1) := by
        have h : IntegrableOn (fun t : ℝ => t ^ (0 : ℕ) * exp (-v * t)) (Ioi (1 : ℝ)) :=
          integrableOn_laplace_pow759 0 hv0 (by norm_num)
        simp only [pow_zero, one_mul] at h
        exact h.const_mul M
      calc
        J v ≤ ∫ t in Ioi (1 : ℝ), M * exp (-v * t) := by
          apply setIntegral_mono_on hInt hDom measurableSet_Ioi
          intro t ht
          exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM t ht.out.le))
            (exp_nonneg _)).trans_eq (mul_comm ..)
        _ = M * (exp (-v) / v) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hv0)]
          ring
        _ ≤ M * exp (-v) := mul_le_mul_of_nonneg_left (div_le_self (exp_nonneg _) hv) hM0
    · simpa only [mul_zero, Function.comp_apply] using
        (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul M
  have hGinf : Tendsto G atTop (𝓝 (log A)) := by
    have h : Tendsto (fun v => A + J v) atTop (𝓝 A) := by simpa using hJinf.const_add A
    exact (continuousAt_log hA.ne').tendsto.comp h
  have hInt : IntegrableOn (fun t : ℝ => -(exp (-t) / t)) (Ioi u) := by
    have hmeas : ContinuousOn (fun t : ℝ => -(exp (-t) / t)) (Ioi u) :=
      (((by fun_prop : Continuous fun t : ℝ => exp (-t)).continuousOn.div)
        continuousOn_id (fun _ ht => (hu.trans ht.out).ne')).neg
    apply ((integrableOn_exp_neg_Ioi u).mul_const u⁻¹).mono'
      (hmeas.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := u))] with t ht
    have ht0 := hu.trans ht.out
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hu ht.out.le) (exp_nonneg _)
  have hGcont := (hderiv u hu).continuousAt.continuousWithinAt (s := Ici u)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto hGcont
    (fun t ht => hderiv t (hu.trans ht.out)) hInt hGinf
  rw [integral_neg] at hI
  have hLog : log (A + J u) = log A + ∫ t in Ioi u, exp (-t) / t := by
    change _ = log A - log (A + J u) at hI
    linarith
  have hExp := congrArg exp hLog
  rw [exp_log (hA' u), exp_add, exp_log hA] at hExp
  change J u = _
  linarith

/-- An ordinary limit at infinity gives the corresponding scaled
Laplace limit at positive zero. Derived Abelian step for the
Buchstab transform of Opera de Cribro pp. 200 to 201. -/
theorem laplace_sieveProfile_tendsto759
    (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (M C : ℝ) (hM : ∀ t ≥ 1, |P t| ≤ M) (hlim : Tendsto P atTop (𝓝 C)) :
    Tendsto (fun u : ℝ => u * ∫ t in Ioi (1 : ℝ), exp (-u * t) * P t)
      (𝓝[>] (0 : ℝ)) (𝓝 C) := by
  let F : ℝ → ℝ → ℝ := fun u => (Ioi u).indicator (fun t => exp (-t) * P (t / u))
  have hM0 : 0 ≤ M := (abs_nonneg (P 1)).trans (hM 1 le_rfl)
  have hDCT : Tendsto (fun u => ∫ t in Ioi (0 : ℝ), F u t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioi (0 : ℝ), exp (-t) * C)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => M * exp (-t))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      dsimp only [F]
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hu0.le)]
      have hc : ContinuousOn (fun t : ℝ => P (t / u)) (Ioi u) :=
        hP.comp (by fun_prop) (fun _ ht => mem_Ici.mpr ((one_le_div₀ hu0).2 ht.out.le))
      have he : ContinuousOn (fun t : ℝ => exp (-t)) (Ioi u) := by fun_prop
      exact (he.mul hc).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu0 : 0 < u := hu
      apply Eventually.of_forall
      intro t
      by_cases ht : u < t
      · dsimp only [F]
        rw [indicator_of_mem (show t ∈ Ioi u from ht), Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (exp_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hM (t / u) ((one_le_div₀ hu0).2 ht.le))
          (exp_nonneg _)).trans_eq (mul_comm ..)
      · dsimp only [F]
        rw [indicator_of_notMem (show t ∉ Ioi u from ht), norm_zero]
        exact mul_nonneg hM0 (exp_nonneg _)
    · exact (integrableOn_exp_neg_Ioi 0).const_mul M
    · filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      have ht0 : 0 < t := ht
      have htdiv : Tendsto (fun u : ℝ => t / u) (𝓝[>] (0 : ℝ)) atTop := by
        simpa only [div_eq_mul_inv] using
          (tendsto_const_mul_atTop_of_pos ht0).2 tendsto_inv_nhdsGT_zero
      apply Tendsto.congr' _ ((hlim.comp htdiv).const_mul (exp (-t)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht0)] with u hu
      dsimp only [F]
      rw [indicator_of_mem (show t ∈ Ioi u from hu)]
      rfl
  have hunit : (∫ t in Ioi (0 : ℝ), exp (-t) * C) = C := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  rw [hunit] at hDCT
  refine hDCT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : 0 < u := hu
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hu0.le)]
  have h := integral_comp_mul_left_Ioi' (fun x : ℝ => exp (-x) * P (x / u)) 1 hu0
  simpa only [smul_eq_mul, mul_one, mul_div_cancel_left₀ _ hu0.ne', neg_mul] using h.symm

/-- A nonnegative bounded Buchstab profile has the Euler normalized
limit if its ordinary limit exists. Derived from the transform and
the exponential integral on Opera de Cribro p. 201. -/
theorem sieveProfile_limit_eq759
    (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 1))
    (A M C : ℝ) (hA : 0 < A) (hM : ∀ t ≥ 1, |P t| ≤ M) (hpos : ∀ t ≥ 1, 0 ≤ P t)
    (hinit : ∀ t ∈ Icc (1 : ℝ) 2, t * P t = A)
    (hdelay : ∀ t > 2, HasDerivAt (fun x => x * P x) (P (t - 1)) t)
    (hlim : Tendsto P atTop (𝓝 C)) :
    C = A * exp (-eulerMascheroniConstant) := by
  apply tendsto_nhds_unique (laplace_sieveProfile_tendsto759 P hP M C hM hlim)
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    nhdsWithin_le_nhds
  have h := (expIntegral_log_tendsto759.rexp.sub hx).const_mul A
  have h' : Tendsto (fun u : ℝ => A * (exp ((∫ t in Ioi u, exp (-t) / t) + log u) - u))
      (𝓝[>] (0 : ℝ)) (𝓝 (A * exp (-eulerMascheroniConstant))) := by
    simpa only [sub_zero] using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ))] with u hu
  have hu0 : 0 < u := hu
  rw [exp_add, exp_log hu0,
    laplace_sieveProfile_eq759 P hP A M hA hM hpos hinit hdelay u hu0]
  ring

end LeanLab.AlmostPrimeSums.Decomp1527b
