/-
Split of the LEAF leafB8_adjoint of Split1122bBoundary8.lean: the adjoint function of the
linear sieve, Nathanson Theorem 9.4, as quoted by Bordignon, Johnston and Starichkova,
arXiv 2207.09452v6, papers/P0009.pdf, page 6. The adjoint function is
q(s) = the integral over x > 0 of exp (- s x - Ein x), with
Ein x = the integral over [0, x] of (1 - e ^ -t) / t. It satisfies s q'(s) = - q(s + 1)
for s > 0, s q(s) → 1 as s → ∞, and K(q) = e ^ -γ. Numerically K(q) = 0.5614595.
The twin leafB8_adjoint_twin, statement copied verbatim, is proved from three LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bBoundary8

open Finset Real

noncomputable section

namespace LeanLab.Cai2002

/-- The entire exponential integral Ein x = the integral over [0, x] of (1 - e ^ -t) / t,
used in the adjoint function of Nathanson Theorem 9.4, as quoted by BJS arXiv 2207.09452
page 6. -/
def einB8 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 - exp (-t)) / t

/-- The adjoint function of Nathanson Theorem 9.4, as quoted by BJS arXiv 2207.09452 page 6:
q(s) = the integral over x > 0 of exp (- s x - Ein x). -/
def adjQB8 (s : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x)

/-! ### Elementary properties of `einB8` -/

open MeasureTheory Filter
open scoped Topology

/-- The integrand `t ↦ (1 - exp (-t)) / t` of `einB8` is measurable. -/
private lemma einB8_integrand_measurable :
    Measurable fun t : ℝ => (1 - exp (-t)) / t := by fun_prop

/-- For `0 < x` the integrand of `einB8` is integrable on `(0, x)`. -/
private lemma einB8_integrand_intervalIntegrable {x : ℝ} (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  refine IntegrableOn.of_bound (s := Set.Ioc 0 x) (μ := volume) ?_
    einB8_integrand_measurable.aestronglyMeasurable 1 ?_
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hle : 1 - exp (-t) ≤ t := by
      have h := Real.add_one_le_exp (-t)
      linarith
    have hnn : 0 ≤ 1 - exp (-t) := by
      have h : exp (-t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn ht0.le)]
    exact (div_le_one ht0).mpr hle

/-- `einB8 0 = 0`. -/
private lemma einB8_zero : einB8 0 = 0 := by simp [einB8]

/-- `einB8` has derivative `(1 - exp (-x)) / x` for `x > 0`. -/
private lemma einB8_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt einB8 ((1 - exp (-x)) / x) x := by
  have hg : ContinuousAt (fun t : ℝ => (1 - exp (-t)) / t) x := by
    have h1 : ContinuousAt (fun t : ℝ => 1 - exp (-t)) x := by fun_prop
    exact h1.div continuousAt_id hx.ne'
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ => (1 - exp (-t)) / t) (𝓝 x) volume :=
    einB8_integrand_measurable.aestronglyMeasurable.stronglyMeasurableAtFilter
  have h : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, (1 - exp (-t)) / t)
      ((1 - exp (-x)) / x) x :=
    intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := x)
      (f := fun t : ℝ => (1 - exp (-t)) / t) (einB8_integrand_intervalIntegrable hx) hmeas hg
  rw [show einB8 = fun u : ℝ => ∫ t in (0 : ℝ)..u, (1 - exp (-t)) / t from rfl]
  exact h

/-- `einB8` is nonnegative on `[0, ∞)`. -/
private lemma einB8_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ einB8 x := by
  unfold einB8
  refine intervalIntegral.integral_nonneg hx (fun t ht => ?_)
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · subst h0; simp
  · have h : exp (-t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    exact div_nonneg (by linarith) h0.le

/-- On `[0, ∞)` the function `einB8` is bounded by the identity. -/
private lemma abs_einB8_le {x : ℝ} (hx : 0 ≤ x) : |einB8 x| ≤ x := by
  rcases hx.eq_or_lt with h0 | h0
  · subst h0; simp [einB8_zero]
  · have hbound : ∀ t ∈ Set.Icc (0 : ℝ) x, |(1 - exp (-t)) / t| ≤ 1 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simp
      · have hle : 1 - exp (-t) ≤ t := by
          have hh := Real.add_one_le_exp (-t); linarith
        have hnn : 0 ≤ 1 - exp (-t) := by
          have hh : exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
          linarith
        rw [abs_of_nonneg (div_nonneg hnn h.le)]
        exact (div_le_one h).mpr hle
    have h1 : IntervalIntegrable (fun t : ℝ => |(1 - exp (-t)) / t|) volume 0 x :=
      (einB8_integrand_intervalIntegrable h0).abs
    have h2 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := intervalIntegrable_const
    calc |einB8 x| = |∫ t in (0 : ℝ)..x, (1 - exp (-t)) / t| := rfl
      _ ≤ ∫ t in (0 : ℝ)..x, |(1 - exp (-t)) / t| :=
          intervalIntegral.abs_integral_le_integral_abs h0.le
      _ ≤ ∫ _t in (0 : ℝ)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on h0.le h1 h2 hbound
      _ = x := by simp

/-- `einB8` is continuous at `0` from the right. -/
private lemma continuousWithinAt_einB8_zero : ContinuousWithinAt einB8 (Set.Ici 0) 0 := by
  rw [ContinuousWithinAt, einB8_zero]
  have hp : Tendsto (fun x : ℝ => x) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) :=
    (continuous_id.tendsto (0 : ℝ)).mono_left inf_le_left
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_const_nhds
  have hb : ∀ᶠ x in 𝓝[Set.Ici (0 : ℝ)] 0, ‖einB8 x‖ ≤ x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs]; exact abs_einB8_le hx
  have hnorm : Tendsto (fun x : ℝ => ‖einB8 x‖) (𝓝[Set.Ici (0 : ℝ)] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hp
      (Eventually.of_forall fun _ => norm_nonneg _) hb
  rwa [tendsto_zero_iff_norm_tendsto_zero]

/-- `einB8` is continuous on `(0, ∞)`. -/
private lemma continuousOn_einB8 : ContinuousOn einB8 (Set.Ioi 0) :=
  fun _x hx => (einB8_hasDerivAt hx).continuousAt.continuousWithinAt

/-- For `s > 0` the integrand of the adjoint function is integrable on `(0, ∞)`. -/
private lemma integrableOn_exp_neg_ein (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) := by
  have hinner : ContinuousOn (fun x : ℝ => -s * x - einB8 x) (Set.Ioi 0) :=
    ((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8
  have hcont : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn hinner
  have hbase : IntegrableOn (fun x : ℝ => exp (-s * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by linarith [einB8_nonneg hx.le])

/-- `x ↦ x * exp (-c * x)` is integrable on `(0, ∞)` for `c > 0`. -/
private lemma integrableOn_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x * exp (-c * x)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := c)
    (by norm_num) one_pos hc
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.rpow_one]

/-- Differentiation under the integral sign in the definition of `adjQB8`. -/
private lemma hasDerivAt_adjQB8_integral (s : ℝ) (hs : 0 < s) :
    HasDerivAt adjQB8 (-∫ x in Set.Ioi (0 : ℝ), x * exp (-s * x - einB8 x)) s := by
  have hs2 : 0 < s / 2 := by linarith
  have hmem : Set.Ioi (s / 2) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  have hF_int : Integrable (fun x : ℝ => exp (-s * x - einB8 x))
      (volume.restrict (Set.Ioi 0)) := integrableOn_exp_neg_ein s hs
  have hbound_int : Integrable (fun x : ℝ => x * exp (-(s / 2) * x))
      (volume.restrict (Set.Ioi 0)) := integrableOn_mul_exp_neg hs2
  have hinner : ContinuousOn (fun x : ℝ => -s * x - einB8 x) (Set.Ioi 0) :=
    ((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8
  have hcont_exp : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
    Real.continuous_exp.comp_continuousOn hinner
  have hmeas : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (fun x : ℝ => exp (-t * x - einB8 x))
      (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall (fun t => ?_)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact Real.continuous_exp.comp_continuousOn (((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8)
  have hF'_meas : AEStronglyMeasurable (fun x : ℝ => -x * exp (-s * x - einB8 x))
      (volume.restrict (Set.Ioi 0)) := by
    exact ContinuousOn.aestronglyMeasurable ((continuous_id.neg.continuousOn).mul hcont_exp) measurableSet_Ioi
  have hbound : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ t ∈ Set.Ioi (s / 2),
      ‖-x * exp (-t * x - einB8 x)‖ ≤ x * exp (-(s / 2) * x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    intro t ht
    have hx0 : 0 < x := hx
    simp only [norm_mul, norm_neg, Real.norm_eq_abs, abs_of_pos hx0, abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hx0.le
    have h1 : -t * x ≤ -(s / 2) * x := by
      have hst : s / 2 < t := ht
      nlinarith
    have h2 := einB8_nonneg hx0.le
    linarith
  have hdiff : ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)), ∀ t ∈ Set.Ioi (s / 2),
      HasDerivAt (fun t : ℝ => exp (-t * x - einB8 x))
        (-x * exp (-t * x - einB8 x)) t := by
    refine Eventually.of_forall (fun x t _ht => ?_)
    have h1 : HasDerivAt (fun u : ℝ => -u * x - einB8 x) (-x) t := by
      simpa using ((hasDerivAt_id t).neg.mul_const x).sub_const (einB8 x)
    simpa [mul_comm] using h1.exp
  obtain ⟨hF'_int, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => exp (-t * x - einB8 x))
    (F' := fun t x => -x * exp (-t * x - einB8 x))
    (x₀ := s) (s := Set.Ioi (s / 2)) (bound := fun x => x * exp (-(s / 2) * x))
    hmem hmeas hF_int hF'_meas hbound hbound_int hdiff
  rw [show adjQB8 = fun t => ∫ x, exp (-t * x - einB8 x) ∂(volume.restrict (Set.Ioi 0))
    from rfl]
  refine hder.congr_deriv ?_
  simp only [neg_mul, integral_neg]

/-- The adjoint integrand of `adjQB8` tends to `0` at infinity, for `s > 0`. -/
private lemma tendsto_exp_neg_ein {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ => exp (-s * x - einB8 x)) atTop (𝓝 0) := by
  have hsx : Tendsto (fun x : ℝ => s * x) atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (b / s)] with x hx
    have h2 := mul_le_mul_of_nonneg_left hx hs.le
    rwa [mul_div_cancel₀ b hs.ne'] at h2
  have hbot : Tendsto (fun x : ℝ => -s * x - einB8 x) atTop atBot := by
    rw [tendsto_atBot]
    intro b
    filter_upwards [hsx.eventually (eventually_ge_atTop (s * 0 + -b)),
      eventually_ge_atTop (0 : ℝ)] with x hx hx0
    have h2 : -s * x ≤ b := by nlinarith
    have h3 := einB8_nonneg hx0
    linarith
  exact Real.tendsto_exp_atBot.comp hbot

/-- The derivative of `x ↦ exp (-s x - Ein x)` and its integrability. -/
private lemma integral_Ioi_deriv_exp_neg_ein {s : ℝ} (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), -(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x) = -1 := by
  have hcont : ContinuousWithinAt (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ici 0) 0 := by
    have hinner : ContinuousWithinAt (fun x : ℝ => -s * x - einB8 x) (Set.Ici 0) 0 :=
      ((continuous_const.mul continuous_id).continuousWithinAt).sub continuousWithinAt_einB8_zero
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt hinner
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => exp (-s * y - einB8 y))
        (-(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => -s * y - einB8 y) (-s - (1 - exp (-x)) / x) x := by
      have h0 : HasDerivAt (fun y : ℝ => -s * y) (-s) x := by
        simpa using (hasDerivAt_id x).const_mul (-s)
      exact h0.sub (einB8_hasDerivAt hx)
    have h2 := h1.exp
    refine h2.congr_deriv ?_
    ring
  have hunif : IntegrableOn
      (fun x : ℝ => -(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun x : ℝ => (s + 1) * exp (-s * x)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).const_mul (s + 1)
    have hcont' : ContinuousOn
        (fun x : ℝ => -(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
      have hexp : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
        Real.continuous_exp.comp_continuousOn
          (((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8)
      have hnum : ContinuousOn (fun x : ℝ => (1 - exp (-x)) / x) (Set.Ioi 0) := by
        refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt hx)
        exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
      exact (hnum.const_add s).neg.mul hexp
    refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont' measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hfac : |(1 - exp (-x)) / x| ≤ 1 := by
      have hle : 1 - exp (-x) ≤ x := by
        have h := Real.add_one_le_exp (-x); linarith
      have hnn : 0 ≤ 1 - exp (-x) := by
        have h : exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        linarith
      rw [abs_of_nonneg (div_nonneg hnn hx0.le)]
      exact (div_le_one hx0).mpr hle
    have hEin := einB8_nonneg hx0.le
    have hnorm : ‖-(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)‖
        = |s + (1 - exp (-x)) / x| * exp (-s * x - einB8 x) := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rw [hnorm]
    have h1 : |s + (1 - exp (-x)) / x| ≤ s + 1 := by
      calc |s + (1 - exp (-x)) / x| ≤ |s| + |(1 - exp (-x)) / x| := abs_add_le _ _
        _ = s + |(1 - exp (-x)) / x| := by rw [abs_of_pos hs]
        _ ≤ s + 1 := by linarith
    have h2 : exp (-s * x - einB8 x) ≤ exp (-s * x) := exp_le_exp.mpr (by linarith)
    exact mul_le_mul h1 h2 (exp_pos _).le (by linarith)
  refine (integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hunif (tendsto_exp_neg_ein hs)).trans ?_
  simp [einB8_zero]

/-- The ratio `(1 - e^{-x})/x` times the adjoint integrand is integrable on `(0, ∞)`. -/
private lemma integrableOn_ratio_exp_neg_ein {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => (1 - exp (-x)) / x * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => exp (-s * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hcont : ContinuousOn
      (fun x : ℝ => (1 - exp (-x)) / x * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
    have hexp : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8)
    have hnum : ContinuousOn (fun x : ℝ => (1 - exp (-x)) / x) (Set.Ioi 0) := by
      refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt hx)
      exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
    exact hnum.mul hexp
  refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have hfac : |(1 - exp (-x)) / x| ≤ 1 := by
    have hle : 1 - exp (-x) ≤ x := by
      have h := Real.add_one_le_exp (-x); linarith
    have hnn : 0 ≤ 1 - exp (-x) := by
      have h : exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    rw [abs_of_nonneg (div_nonneg hnn hx0.le)]
    exact (div_le_one hx0).mpr hle
  have hEin := einB8_nonneg hx0.le
  have hnorm : ‖(1 - exp (-x)) / x * exp (-s * x - einB8 x)‖
      = |(1 - exp (-x)) / x| * exp (-s * x - einB8 x) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [hnorm]
  calc |(1 - exp (-x)) / x| * exp (-s * x - einB8 x)
      ≤ 1 * exp (-s * x) := by
        refine mul_le_mul hfac (exp_le_exp.mpr (by linarith)) (exp_pos _).le (by norm_num)
    _ = exp (-s * x) := one_mul _

/-- The basic identity `s q(s) = 1 - ∫ (1 - e^{-x})/x · e^{-s x - Ein x}`. -/
private lemma mul_adjQB8_eq {s : ℝ} (hs : 0 < s) :
    s * adjQB8 s = 1 - ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x) := by
  have hderiv := integral_Ioi_deriv_exp_neg_ein hs
  have hA : IntegrableOn (fun x : ℝ => s * exp (-s * x - einB8 x)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_ein s hs).const_mul s
  have hB : IntegrableOn (fun x : ℝ => (1 - exp (-x)) / x * exp (-s * x - einB8 x))
      (Set.Ioi 0) := integrableOn_ratio_exp_neg_ein hs
  have hsum : ∫ x in Set.Ioi (0 : ℝ), (s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)
      = s * (∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x))
        + ∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x) := by
    have hpt : ∀ x : ℝ, (s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)
        = s * exp (-s * x - einB8 x) + (1 - exp (-x)) / x * exp (-s * x - einB8 x) :=
      fun x => by ring
    simp only [hpt]
    rw [integral_add hA hB, integral_const_mul]
  have hneg : ∫ x in Set.Ioi (0 : ℝ), -(s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x)
      = -∫ x in Set.Ioi (0 : ℝ), (s + (1 - exp (-x)) / x) * exp (-s * x - einB8 x) := by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  rw [hneg, hsum] at hderiv
  rw [show adjQB8 s = ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x) from rfl]
  linarith

/-- Bound for the remainder integral in the normalization of the adjoint function. -/
private lemma abs_ratio_integral_le {s : ℝ} (hs : 0 < s) :
    |∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x)| ≤ 1 / s := by
  have hbase : IntegrableOn (fun x : ℝ => exp (-s * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  have hf : IntegrableOn
      (fun x : ℝ => (1 - exp (-x)) / x * exp (-s * x - einB8 x)) (Set.Ioi 0) :=
    integrableOn_ratio_exp_neg_ein hs
  have h1 : |∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x)|
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(1 - exp (-x)) / x * exp (-s * x - einB8 x)‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm
        (fun x : ℝ => (1 - exp (-x)) / x * exp (-s * x - einB8 x))
  have h2 : ∫ x in Set.Ioi (0 : ℝ), ‖(1 - exp (-x)) / x * exp (-s * x - einB8 x)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), exp (-s * x) := by
    refine integral_mono_ae hf.norm hbase ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hfac : |(1 - exp (-x)) / x| ≤ 1 := by
      have hle : 1 - exp (-x) ≤ x := by
        have h := Real.add_one_le_exp (-x); linarith
      have hnn : 0 ≤ 1 - exp (-x) := by
        have h : exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
        linarith
      rw [abs_of_nonneg (div_nonneg hnn hx0.le)]
      exact (div_le_one hx0).mpr hle
    have hEin := einB8_nonneg hx0.le
    have hnorm : ‖(1 - exp (-x)) / x * exp (-s * x - einB8 x)‖
        = |(1 - exp (-x)) / x| * exp (-s * x - einB8 x) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    rw [hnorm]
    have h2' : exp (-s * x - einB8 x) ≤ exp (-s * x) := exp_le_exp.mpr (by linarith)
    simpa only [one_mul] using
      mul_le_mul hfac h2' (le_of_lt (exp_pos (-s * x - einB8 x))) zero_le_one
  have h3 : ∫ x in Set.Ioi (0 : ℝ), exp (-s * x) = 1 / s := by
    rw [integral_exp_mul_Ioi (a := -s) (by linarith) 0, mul_zero, exp_zero]
    field_simp
  calc |∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x)|
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖(1 - exp (-x)) / x * exp (-s * x - einB8 x)‖ := h1
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), exp (-s * x) := h2
    _ = 1 / s := h3

/-- `x * exp (-c x) → 0` at infinity. -/
private lemma tendsto_self_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x * exp (-c * x)) atTop (𝓝 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_one]

/-- `x ↦ x exp (-s x - Ein x)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_x_exp_neg_ein {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ => x * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ => x * exp (-s * x)) (Set.Ioi 0) :=
    integrableOn_mul_exp_neg hs
  have hcont : ContinuousOn (fun x : ℝ => x * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
    have hexp : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
      Real.continuous_exp.comp_continuousOn
        (((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8)
    exact continuousOn_id.mul hexp
  refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  have hEin := einB8_nonneg hx0.le
  have hnorm : ‖x * exp (-s * x - einB8 x)‖ = x * exp (-s * x - einB8 x) := by
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hx0 (exp_pos _))]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hx0.le

/-- The delay relation `q (s + 1) = s ∫ x exp (-s x - Ein x)`, the integrated form of
`s q'(s) + q(s+1) = 0`. -/
private lemma adjQB8_succ_eq {s : ℝ} (hs : 0 < s) :
    adjQB8 (s + 1) = s * ∫ x in Set.Ioi (0 : ℝ), x * exp (-s * x - einB8 x) := by
  have hexp_cont : ContinuousWithinAt (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ici 0) 0 := by
    have hinner : ContinuousWithinAt (fun x : ℝ => -s * x - einB8 x) (Set.Ici 0) 0 :=
      ((continuous_const.mul continuous_id).continuousWithinAt).sub continuousWithinAt_einB8_zero
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt hinner
  have hcont : ContinuousWithinAt (fun x : ℝ => x * exp (-s * x - einB8 x)) (Set.Ici 0) 0 := by
    have h := continuous_id.continuousWithinAt.mul hexp_cont
    convert h using 1
    funext x
    simp
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y : ℝ => y * exp (-s * y - einB8 y))
        ((exp (-x) - s * x) * exp (-s * x - einB8 x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => -s * y - einB8 y) (-s - (1 - exp (-x)) / x) x := by
      have h0 : HasDerivAt (fun y : ℝ => -s * y) (-s) x := by
        simpa using (hasDerivAt_id x).const_mul (-s)
      exact h0.sub (einB8_hasDerivAt hx)
    have hexp : HasDerivAt (fun y : ℝ => exp (-s * y - einB8 y))
        (exp (-s * x - einB8 x) * (-s - (1 - exp (-x)) / x)) x := h1.exp
    have h := (hasDerivAt_id x).mul hexp
    refine h.congr_deriv ?_
    have hxne : x ≠ 0 := ne_of_gt hx
    simp only [id_eq]
    field_simp
    ring
  have hint : IntegrableOn
      (fun x : ℝ => (exp (-x) - s * x) * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun x : ℝ => exp (-s * x) + s * (x * exp (-s * x)))
        (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0).add
        ((integrableOn_mul_exp_neg hs).const_mul s)
    have hcont' : ContinuousOn
        (fun x : ℝ => (exp (-x) - s * x) * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
      have hexp : ContinuousOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
        Real.continuous_exp.comp_continuousOn
          (((continuous_const.mul continuous_id).continuousOn).sub continuousOn_einB8)
      exact ((Real.continuous_exp.comp continuous_neg).continuousOn.sub
        (continuous_const.mul continuous_id).continuousOn).mul hexp
    refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont' measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have hEin := einB8_nonneg hx0.le
    have hexpnn : 0 < exp (-s * x - einB8 x) := exp_pos _
    have hnorm : ‖(exp (-x) - s * x) * exp (-s * x - einB8 x)‖
        = |exp (-x) - s * x| * exp (-s * x - einB8 x) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hexpnn]
    rw [hnorm]
    have h1 : |exp (-x) - s * x| ≤ exp (-x) + s * x := by
      have h1a : |exp (-x) - s * x| ≤ |exp (-x)| + |s * x| := abs_sub _ _
      have h1b : |exp (-x)| = exp (-x) := abs_of_pos (exp_pos _)
      have h1c : |s * x| = s * x := abs_of_pos (mul_pos hs hx0)
      linarith [h1a, h1b, h1c]
    have h2 : 0 ≤ exp (-x) + s * x := by positivity
    have h3 : 0 ≤ exp (-s * x - einB8 x) := (exp_pos _).le
    have hexp_le : exp (-s * x - einB8 x) ≤ exp (-s * x) := exp_le_exp.mpr (by linarith)
    have hstep1 : |exp (-x) - s * x| * exp (-s * x - einB8 x)
        ≤ (exp (-x) + s * x) * exp (-s * x - einB8 x) :=
      mul_le_mul_of_nonneg_right h1 h3
    have hstep2 : (exp (-x) + s * x) * exp (-s * x - einB8 x)
        ≤ (exp (-x) + s * x) * exp (-s * x) :=
      mul_le_mul_of_nonneg_left hexp_le h2
    have hstep3 : (exp (-x) + s * x) * exp (-s * x)
        = exp (-x) * exp (-s * x) + s * (x * exp (-s * x)) := by ring
    have hstep4 : exp (-x) * exp (-s * x) ≤ exp (-s * x) := by
      have h := mul_le_mul_of_nonneg_right (by rw [Real.exp_le_one_iff]; linarith :
        exp (-x) ≤ 1) (exp_pos (-s * x)).le
      simpa only [one_mul] using h
    have hstep5 : exp (-x) * exp (-s * x) + s * (x * exp (-s * x))
        ≤ exp (-s * x) + s * (x * exp (-s * x)) := by linarith
    linarith [hstep1, hstep2, hstep3.le, hstep3.ge, hstep4, hstep5]
  have hf : Tendsto (fun x : ℝ => x * exp (-s * x - einB8 x)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun x : ℝ => x * exp (-s * x)) atTop (𝓝 0) :=
      tendsto_self_mul_exp_neg hs
    have hle : ∀ᶠ x : ℝ in atTop, ‖x * exp (-s * x - einB8 x)‖ ≤ x * exp (-s * x) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hEin := einB8_nonneg hx
      have hx0 : 0 ≤ x := hx
      have hnorm : ‖x * exp (-s * x - einB8 x)‖ = x * exp (-s * x - einB8 x) := by
        rcases hx0.eq_or_lt with h | h
        · subst h; simp
        · rw [Real.norm_eq_abs, abs_of_pos (mul_pos h (exp_pos _))]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hx0
    have hnorm0 : Tendsto (fun x : ℝ => ‖x * exp (-s * x - einB8 x)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase
        (Eventually.of_forall fun _ => norm_nonneg _) hle
    rwa [tendsto_zero_iff_norm_tendsto_zero]
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hf
  -- `hmain : ∫ (e^{-x} - s x) e^{-s x - Ein x} = 0 - 0`
  have hzero : ∫ x in Set.Ioi (0 : ℝ), (exp (-x) - s * x) * exp (-s * x - einB8 x) = 0 := by
    simpa using hmain
  -- split the integral
  have hA : IntegrableOn (fun x : ℝ => exp (-x) * exp (-s * x - einB8 x)) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun x : ℝ => exp (-(s + 1) * x - einB8 x)) (Set.Ioi 0) :=
      integrableOn_exp_neg_ein (s + 1) (by linarith)
    refine hbase.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [show -(s + 1) * x - einB8 x = -x + (-s * x - einB8 x) by ring, exp_add]
  have hB : IntegrableOn (fun x : ℝ => s * (x * exp (-s * x - einB8 x))) (Set.Ioi 0) :=
    (integrableOn_x_exp_neg_ein hs).const_mul s
  have hsplit : ∫ x in Set.Ioi (0 : ℝ), (exp (-x) - s * x) * exp (-s * x - einB8 x)
      = (∫ x in Set.Ioi (0 : ℝ), exp (-x) * exp (-s * x - einB8 x))
        - s * ∫ x in Set.Ioi (0 : ℝ), x * exp (-s * x - einB8 x) := by
    have hpt : ∀ x : ℝ, (exp (-x) - s * x) * exp (-s * x - einB8 x)
        = exp (-x) * exp (-s * x - einB8 x) + -(s * (x * exp (-s * x - einB8 x))) := by
      intro x; ring
    simp only [hpt]
    rw [integral_add (f := fun x : ℝ => exp (-x) * exp (-s * x - einB8 x))
      (g := fun x : ℝ => -(s * (x * exp (-s * x - einB8 x)))) hA hB.neg,
      integral_neg, integral_const_mul]
    ring
  have hfirst : ∫ x in Set.Ioi (0 : ℝ), exp (-x) * exp (-s * x - einB8 x)
      = adjQB8 (s + 1) := by
    rw [show adjQB8 (s + 1) = ∫ x in Set.Ioi (0 : ℝ), exp (-(s + 1) * x - einB8 x) from rfl]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro x hx
    simp only []
    rw [show -(s + 1) * x - einB8 x = -x + (-s * x - einB8 x) by ring, exp_add]
  rw [hsplit, hfirst] at hzero
  linarith

/-! ### The Euler–Mascheroni constant as the asymptotics of `einB8` -/

/-- `t ^ a * exp (-c t)` is integrable on `(0, ∞)` when `a > -1` and `c > 0`. -/
private lemma integrableOn_rpow_exp_neg {a c : ℝ} (ha : -1 < a) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ a * exp (-c * t)) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a) (b := c) ha one_pos hc
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.rpow_one]

/-- `log t * exp (-t)` is integrable on `(0, ∞)`. -/
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ => 2 * (t ^ ((1 : ℝ) / 2) * exp (-t))) (Set.Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => t ^ ((1 : ℝ) / 2) * exp (-t)) (Set.Ioi 0) := by
      simpa only [neg_one_mul] using
        integrableOn_rpow_exp_neg (a := (1 : ℝ) / 2) (c := 1) (by norm_num) one_pos
    exact h.const_mul 2
  have h2 : IntegrableOn (fun t : ℝ => 2 * (t ^ (-((1 : ℝ) / 2)) * exp (-t)))
      (Set.Ioi 0) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (-((1 : ℝ) / 2)) * exp (-t)) (Set.Ioi 0) := by
      simpa only [neg_one_mul] using
        integrableOn_rpow_exp_neg (a := -((1 : ℝ) / 2)) (c := 1) (by norm_num) one_pos
    exact h.const_mul 2
  have hbase : IntegrableOn (fun t : ℝ =>
      2 * (t ^ ((1 : ℝ) / 2) * exp (-t)) + 2 * (t ^ (-((1 : ℝ) / 2)) * exp (-t)))
      (Set.Ioi 0) := h1.add h2
  have hcont : ContinuousOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · refine Real.continuousOn_log.mono ?_
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioi] at hx ⊢
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hb1 : log t ≤ 2 * t ^ ((1 : ℝ) / 2) := by
    have h := Real.log_le_rpow_div ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : t ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * t ^ ((1 : ℝ) / 2) := by ring
    linarith
  have hb2 : -(2 * t ^ (-((1 : ℝ) / 2))) ≤ log t := by
    have h := Real.neg_rpow_div_le_log ht0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : t ^ (-((1 : ℝ) / 2)) / (1 / 2) = 2 * t ^ (-((1 : ℝ) / 2)) := by ring
    linarith
  have hp1 : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht0.le _
  have hp2 : 0 ≤ t ^ (-((1 : ℝ) / 2)) := Real.rpow_nonneg ht0.le _
  have hb : |log t| ≤ 2 * t ^ ((1 : ℝ) / 2) + 2 * t ^ (-((1 : ℝ) / 2)) := by
    rw [abs_le]; constructor <;> linarith
  have hnorm : ‖log t * exp (-t)‖ = |log t| * exp (-t) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  rw [hnorm]
  calc |log t| * exp (-t)
      ≤ (2 * t ^ ((1 : ℝ) / 2) + 2 * t ^ (-((1 : ℝ) / 2))) * exp (-t) :=
        mul_le_mul_of_nonneg_right hb (exp_pos _).le
    _ = 2 * (t ^ ((1 : ℝ) / 2) * exp (-t)) + 2 * (t ^ (-((1 : ℝ) / 2)) * exp (-t)) := by ring

/-- `t ^ a → 0` as `t → 0⁺` for `a > 0`. -/
private lemma tendsto_rpow_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t ^ a) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_neg_nhdsGT_zero (y := -a) (by linarith)).inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (t ^ (-a))⁻¹ = t ^ a
  rw [← Real.rpow_neg ht.le, neg_neg]

/-- `t log t → 0` as `t → 0⁺`. -/
private lemma tendsto_self_mul_log_zero : Tendsto (fun t : ℝ => t * log t) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (r := 1) one_pos
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.rpow_one, mul_comm]

/-- `(1 - e^{-t}) log t → 0` as `t → 0⁺`. -/
private lemma tendsto_one_sub_exp_neg_mul_log_zero :
    Tendsto (fun t : ℝ => (1 - exp (-t)) * log t) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ => t * log t) (𝓝[>] 0) (𝓝 0) := tendsto_self_mul_log_zero
  have hnorm : Tendsto (fun t : ℝ => ‖t * log t‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using hlog.norm
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖(1 - exp (-t)) * log t‖ ≤ ‖t * log t‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hnn : 0 ≤ 1 - exp (-t) := by
      have h : exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
      linarith
    have h1 : |1 - exp (-t)| ≤ t := by
      have hle : 1 - exp (-t) ≤ t := by have h := Real.add_one_le_exp (-t); linarith
      rw [abs_of_nonneg hnn]; exact hle
    have h2 : ‖(1 - exp (-t)) * log t‖ = |1 - exp (-t)| * |log t| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 : ‖t * log t‖ = t * |log t| := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0]
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hnorm0 : Tendsto (fun t : ℝ => ‖(1 - exp (-t)) * log t‖) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
      (Eventually.of_forall fun _ => norm_nonneg _) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0

/-- `e^{-t} log t → 0` at infinity. -/
private lemma tendsto_exp_neg_mul_log_atTop :
    Tendsto (fun t : ℝ => exp (-t) * log t) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t * exp (-t)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using tendsto_self_mul_exp_neg (c := 1) one_pos
  have hb : ∀ᶠ t : ℝ in atTop, ‖exp (-t) * log t‖ ≤ t * exp (-t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 ≤ t := by linarith
    have hlog : |log t| = log t := abs_of_nonneg (Real.log_nonneg ht)
    have hlt : log t ≤ t := Real.log_le_self ht0
    have hnorm : ‖exp (-t) * log t‖ = exp (-t) * log t := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), hlog]
    rw [hnorm, mul_comm (exp (-t)) (log t)]
    exact mul_le_mul_of_nonneg_right hlt (exp_pos _).le
  have hnorm : Tendsto (fun t : ℝ => ‖exp (-t) * log t‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) hb
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- `exp (-t) * log t` is integrable on `(0, ∞)`. -/
private lemma integrableOn_exp_neg_mul_log :
    IntegrableOn (fun t : ℝ => exp (-t) * log t) (Set.Ioi 0) := by
  refine integrableOn_log_mul_exp_neg.congr ?_
  filter_upwards with t
  ring

/-- `exp (-t) / t` is integrable on `(1, ∞)`. -/
private lemma integrableOn_exp_neg_div_Ioi_one :
    IntegrableOn (fun t : ℝ => exp (-t) / t) (Set.Ioi 1) := by
  have hbase : IntegrableOn (fun t : ℝ => exp (-t)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_exp_neg_Ioi 1
  have hcont : ContinuousOn (fun t : ℝ => exp (-t) / t) (Set.Ioi 1) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ne_of_gt (lt_trans one_pos ht))
    exact (Real.continuous_exp.comp continuous_neg).continuousOn
  refine Integrable.mono' hbase (ContinuousOn.aestronglyMeasurable hcont measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : 0 < t := lt_trans one_pos ht
  have hnorm : ‖exp (-t) / t‖ = exp (-t) / t := by
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (exp_pos _) ht1)]
  rw [hnorm, div_le_iff₀ ht1]
  have h1 : (1 : ℝ) ≤ t := le_of_lt ht
  calc exp (-t) = exp (-t) * 1 := (mul_one _).symm
    _ ≤ exp (-t) * t := mul_le_mul_of_nonneg_left h1 (exp_pos _).le

/-- First integration by parts: `∫₀¹ log t · e^{-t} = -∫₀¹ (1 - e^{-t})/t`. -/
private lemma integral_zero_one_log_exp_neg :
    ∫ t in (0 : ℝ)..1, log t * exp (-t) = -∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t := by
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (1 - exp (-u)) * log u)
        (exp (-t) * log t + (1 - exp (-t)) / t) t := by
    intro t ht
    have hlog : HasDerivAt log (1 / t) t := by
      simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt ht.1)
    have hexp : HasDerivAt (fun u : ℝ => 1 - exp (-u)) (exp (-t)) t := by
      have h2 : HasDerivAt (fun u : ℝ => -u) (-1) t := hasDerivAt_neg' t
      have h3 : HasDerivAt (fun u : ℝ => exp (-u)) (-(exp (-t))) t := by
        simpa using h2.exp
      have h4 := h3.const_sub (1 : ℝ)
      simpa using h4
    have hmul := hexp.mul hlog
    refine hmul.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ => exp (-t) * log t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact integrableOn_exp_neg_mul_log.mono_set (fun t ht => ht.1)
  have hint2 : IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 1 :=
    einB8_integrand_intervalIntegrable one_pos
  have ha : Tendsto (fun u : ℝ => (1 - exp (-u)) * log u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_one_sub_exp_neg_mul_log_zero
  have hb : Tendsto (fun u : ℝ => (1 - exp (-u)) * log u) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun u : ℝ => (1 - exp (-u)) * log u) 1 := by
      refine ContinuousAt.mul ?_ (Real.continuousAt_log (by norm_num))
      fun_prop
    have hval : (1 - exp (-(1 : ℝ))) * log 1 = 0 := by simp
    rw [← hval]
    exact hcont.mono_left nhdsWithin_le_nhds
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => (1 - exp (-u)) * log u)
    (f' := fun t : ℝ => exp (-t) * log t + (1 - exp (-t)) / t)
    zero_lt_one hderiv (hint1.add hint2) ha hb
  have hz : ∫ t in (0 : ℝ)..1, (exp (-t) * log t + (1 - exp (-t)) / t) = 0 := by
    simpa using hmain
  rw [intervalIntegral.integral_add hint1 hint2] at hz
  have hcomm : ∫ t in (0 : ℝ)..1, log t * exp (-t)
      = ∫ t in (0 : ℝ)..1, exp (-t) * log t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    ring
  rw [hcomm]
  linarith

/-- Second integration by parts: `∫₁^∞ log t · e^{-t} = ∫₁^∞ e^{-t}/t`. -/
private lemma integral_Ioi_one_log_exp_neg :
    ∫ t in Set.Ioi (1 : ℝ), log t * exp (-t) = ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t := by
  have hcont : ContinuousWithinAt (fun t : ℝ => -exp (-t) * log t) (Set.Ici 1) 1 := by
    have : ContinuousAt (fun t : ℝ => -exp (-t) * log t) 1 := by
      refine ContinuousAt.mul ?_ (Real.continuousAt_log (by norm_num))
      fun_prop
    exact this.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun u : ℝ => -exp (-u) * log u)
      (exp (-t) * log t - exp (-t) / t) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    have hlog : HasDerivAt log (1 / t) t := by
      simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt ht0)
    have hexp : HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-t)) t := by
      have h2 : HasDerivAt (fun u : ℝ => -u) (-1) t := hasDerivAt_neg' t
      have h3 : HasDerivAt (fun u : ℝ => exp (-u)) (-(exp (-t))) t := by
        simpa using h2.exp
      have h4 := h3.const_sub (0 : ℝ)
      simpa using h4
    have hmul := hexp.mul hlog
    refine hmul.congr_deriv ?_
    rw [div_eq_mul_inv]
    ring
  have hin1 : IntegrableOn (fun t : ℝ => exp (-t) * log t) (Set.Ioi 1) :=
    integrableOn_exp_neg_mul_log.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_trans one_pos ht))
  have hint : IntegrableOn (fun t : ℝ => exp (-t) * log t - exp (-t) / t) (Set.Ioi 1) :=
    hin1.sub integrableOn_exp_neg_div_Ioi_one
  have hf : Tendsto (fun u : ℝ => -exp (-u) * log u) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_mul_log_atTop.neg
    simpa [neg_mul] using h
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (a := (1 : ℝ)) hcont hderiv hint hf
  have hz : ∫ t in Set.Ioi (1 : ℝ), (exp (-t) * log t - exp (-t) / t) = 0 := by
    simpa using hmain
  rw [integral_sub hin1 integrableOn_exp_neg_div_Ioi_one] at hz
  have hcomm : ∫ t in Set.Ioi (1 : ℝ), log t * exp (-t)
      = ∫ t in Set.Ioi (1 : ℝ), exp (-t) * log t := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    ring
  rw [hcomm]
  linarith

/-- The Euler–Mascheroni constant in terms of `einB8`'s integrand:
`γ = ∫₀¹ (1 - e^{-t})/t - ∫₁^∞ e^{-t}/t`. -/
private lemma eulerMascheroniConstant_eq_integrals :
    eulerMascheroniConstant
      = (∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t := by
  have hgam : eulerMascheroniConstant = -∫ t in Set.Ioi (0 : ℝ), log t * exp (-t) :=
    Real.eulerMascheroniConstant_eq_neg_integral_log
  have hInt : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 0) :=
    integrableOn_log_mul_exp_neg
  have h1 : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioc 0 1) :=
    hInt.mono_set (fun t ht => ht.1)
  have h2 : IntegrableOn (fun t : ℝ => log t * exp (-t)) (Set.Ioi 1) :=
    hInt.mono_set (fun t ht => Set.mem_Ioi.mpr (lt_trans one_pos ht))
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact absurd hx2 (not_lt.mpr hx1.2)
  have hsplit := setIntegral_union hdisj measurableSet_Ioi h1 h2
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hsplit
  have hleft : (∫ t in (0 : ℝ)..1, log t * exp (-t))
      = ∫ t in Set.Ioc (0 : ℝ) 1, log t * exp (-t) := intervalIntegral.integral_of_le zero_le_one
  have hAgam : ∫ t in Set.Ioi (0 : ℝ), log t * exp (-t)
      = (∫ t in (0 : ℝ)..1, log t * exp (-t)) + ∫ t in Set.Ioi (1 : ℝ), log t * exp (-t) := by
    rw [hsplit, ← hleft]
  rw [hgam, hAgam, integral_zero_one_log_exp_neg, integral_Ioi_one_log_exp_neg]
  ring

/-- `einB8 x - log x` for `x ≥ 1`, as a difference of two integrals. -/
private lemma einB8_sub_log {x : ℝ} (hx : 1 ≤ x) :
    einB8 x - log x = (∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t)
      - ∫ t in (1 : ℝ)..x, exp (-t) / t := by
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
  have hint1 : IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 1 :=
    einB8_integrand_intervalIntegrable one_pos
  have hint2 : IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ?_)
    · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
    · simp only [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      linarith [ht.1]
  have hint3 : IntervalIntegrable (fun t : ℝ => exp (-t) / t) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => ?_)
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
    · simp only [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      linarith [ht.1]
  have hint4 : IntervalIntegrable (fun t : ℝ => (1 / t : ℝ)) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div continuousOn_const continuousOn_id (fun t ht => ?_)
    · simp only [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      linarith [ht.1]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hsub : ∫ t in (1 : ℝ)..x, (1 - exp (-t)) / t
      = (∫ t in (1 : ℝ)..x, (1 / t : ℝ)) - ∫ t in (1 : ℝ)..x, exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hint4 hint3]
    refine intervalIntegral.integral_congr ?_
    intro t ht
    ring
  have hlog : ∫ t in (1 : ℝ)..x, (1 / t : ℝ) = log x := by
    rw [integral_one_div_of_pos one_pos hx0]
    simp
  have he : einB8 x = ∫ t in (0 : ℝ)..x, (1 - exp (-t)) / t := rfl
  rw [he, ← hsplit, hsub, hlog]
  ring

/-- The asymptotics `Ein x = log x + γ + o(1)`. -/
private lemma tendsto_einB8_sub_log :
    Tendsto (fun x : ℝ => einB8 x - log x) atTop (𝓝 eulerMascheroniConstant) := by
  have hlim : Tendsto (fun x : ℝ => ∫ t in (1 : ℝ)..x, exp (-t) / t) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), exp (-t) / t)) :=
    intervalIntegral_tendsto_integral_Ioi 1 integrableOn_exp_neg_div_Ioi_one tendsto_id
  have hrhs : Tendsto (fun x : ℝ => (∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t)
      - ∫ t in (1 : ℝ)..x, exp (-t) / t) atTop
      (𝓝 ((∫ t in (0 : ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Set.Ioi (1 : ℝ), exp (-t) / t)) :=
    tendsto_const_nhds.sub hlim
  rw [eulerMascheroniConstant_eq_integrals]
  refine hrhs.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (einB8_sub_log hx).symm

/-- `q(1) = e^{-γ}` for the explicit adjoint function. -/
private lemma adjQB8_one : adjQB8 1 = exp (-eulerMascheroniConstant) := by
  have hcont : ContinuousWithinAt (fun x : ℝ => x * exp (-einB8 x)) (Set.Ici 0) 0 := by
    have hexp : ContinuousWithinAt (fun x : ℝ => exp (-einB8 x)) (Set.Ici 0) 0 := by
      have h : ContinuousWithinAt (fun x : ℝ => -einB8 x) (Set.Ici 0) 0 :=
        continuousWithinAt_einB8_zero.neg
      exact Real.continuous_exp.continuousAt.comp_continuousWithinAt h
    have h := continuous_id.continuousWithinAt.mul hexp
    convert h using 1
    funext x
    simp
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ => x * exp (-einB8 x)) (exp (-x - einB8 x)) x := by
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ => exp (-einB8 y))
        (exp (-einB8 x) * (-(1 - exp (-x)) / x)) x := by
      have h := (einB8_hasDerivAt hx).neg.exp
      refine h.congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    have h := (hasDerivAt_id x).mul hexp
    refine h.congr_deriv ?_
    have hxne : x ≠ 0 := ne_of_gt hx
    simp only [id_eq, one_mul]
    rw [show -x - einB8 x = -einB8 x + -x by ring, exp_add]
    field_simp
    ring
  have hint : IntegrableOn (fun x : ℝ => exp (-x - einB8 x)) (Set.Ioi 0) := by
    have h := integrableOn_exp_neg_ein 1 one_pos
    simpa only [neg_one_mul] using h
  have hlim : Tendsto (fun x : ℝ => x * exp (-einB8 x)) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    have hexp : Tendsto (fun x : ℝ => exp (-(einB8 x - log x))) atTop
        (𝓝 (exp (-eulerMascheroniConstant))) :=
      (Real.continuous_exp.tendsto _).comp tendsto_einB8_sub_log.neg
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [neg_sub, exp_sub, exp_log hx, exp_neg, div_eq_mul_inv]
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0 : ℝ)) hcont hderiv hint hlim
  have hval : ∫ x in Set.Ioi (0 : ℝ), exp (-x - einB8 x) = exp (-eulerMascheroniConstant) := by
    simpa using hmain
  rw [show adjQB8 1 = ∫ x in Set.Ioi (0 : ℝ), exp (-1 * x - einB8 x) from rfl]
  simpa only [neg_one_mul] using hval

/-- The adjoint function is nonnegative and bounded by `1/s`. -/
private lemma adjQB8_nonneg_le {s : ℝ} (hs : 0 < s) :
    0 ≤ adjQB8 s ∧ adjQB8 s ≤ 1 / s := by
  have hint : IntegrableOn (fun x : ℝ => exp (-s * x - einB8 x)) (Set.Ioi 0) :=
    integrableOn_exp_neg_ein s hs
  have hbase : IntegrableOn (fun x : ℝ => exp (-s * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (a := -s) (by linarith) 0
  constructor
  · refine setIntegral_nonneg measurableSet_Ioi ?_
    intro x hx
    exact (exp_pos _).le
  · rw [show adjQB8 s = ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x) from rfl]
    have hmono : ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x)
        ≤ ∫ x in Set.Ioi (0 : ℝ), exp (-s * x) := by
      refine integral_mono_ae hint hbase ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact exp_le_exp.mpr (by linarith [einB8_nonneg hx.le])
    refine hmono.trans_eq ?_
    rw [integral_exp_mul_Ioi (a := -s) (by linarith) 0, mul_zero, exp_zero]
    field_simp

/-- The adjoint pairing of `adjQB8` against the test function `p` of the adjoint method,
evaluated at `s = 3` and `s = 1`: `K(q) = q(1)`. -/
private lemma kConstB8_adjQB8_eq : kConstB8 adjQB8 = adjQB8 1 := by
  -- the test function of the adjoint method
  set p : ℝ → ℝ :=
    fun t => if t < 1 then 0 else if t ≤ 2 then 1 / t else (1 + log (t - 1)) / t with hp
  have hp_small : ∀ t : ℝ, t < 1 → p t = 0 := by
    intro t ht
    rw [hp]
    simp [ht]
  have hp_mid : ∀ t : ℝ, 1 ≤ t → t ≤ 2 → p t = 1 / t := by
    intro t h1 h2
    rw [hp]
    simp [not_lt.mpr h1, h2]
  have hp_large : ∀ t : ℝ, 2 < t → p t = (1 + log (t - 1)) / t := by
    intro t h2
    rw [hp]
    simp [not_lt.mpr (by linarith : (1 : ℝ) ≤ t), not_le.mpr h2]
  have hp_one : p 1 = 1 := by
    have h := hp_mid 1 le_rfl one_le_two
    simpa using h
  have hp_two : p 2 = 1 / 2 := hp_mid 2 one_le_two le_rfl
  have hp_three : p 3 = (1 + log 2) / 3 := by
    have h := hp_large 3 (by norm_num)
    rw [show (3 : ℝ) - 1 = 2 by norm_num] at h
    exact h
  have hp_bound : ∀ t : ℝ, 0 < t → t ≤ 3 → |p t| ≤ 1 := by
    intro t ht0 ht3
    rcases lt_or_ge t 1 with h1 | h1
    · rw [hp_small t h1]; simp
    · rcases le_or_gt t 2 with h2 | h2
      · rw [hp_mid t h1 h2, abs_of_pos (div_pos one_pos ht0), div_le_one ht0]
        linarith
      · rw [hp_large t h2]
        have htm : 0 < t - 1 := by linarith
        have hlog0 : 0 ≤ log (t - 1) := Real.log_nonneg (by linarith)
        have hlog1 : log (t - 1) ≤ t - 2 := by
          have h := Real.log_le_sub_one_of_pos htm
          linarith
        rw [abs_of_nonneg (div_nonneg (by linarith) ht0.le), div_le_one ht0]
        linarith
  have hp_cont : ∀ t ∈ Set.Ioi (0 : ℝ), t ≠ 1 → t ≠ 2 → ContinuousAt p t := by
    intro t ht ht1 ht2
    rcases lt_or_gt_of_ne ht1 with h1 | h1
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [Iio_mem_nhds h1] with u hu
      exact (hp_small u hu).symm
    · rcases lt_or_gt_of_ne ht2 with h2 | h2
      · have ht0 : (0 : ℝ) < t := by linarith
        refine ContinuousAt.congr (f := fun u : ℝ => 1 / u) ?_ ?_
        · exact continuousAt_const.div continuousAt_id (ne_of_gt ht0)
        · filter_upwards [Ioi_mem_nhds h1, Iic_mem_nhds h2] with u hu1 hu2
          exact (hp_mid u (le_of_lt hu1) hu2).symm
      · have hsub : ContinuousAt (fun u : ℝ => u - 1) t := by fun_prop
        have hlog : ContinuousAt (fun u : ℝ => log (u - 1)) t := by
          refine ContinuousAt.log ?_ (by linarith : t - 1 ≠ 0)
          fun_prop
        have ht0 : (0 : ℝ) < t := by linarith
        refine ContinuousAt.congr (f := fun u : ℝ => (1 + log (u - 1)) / u) ?_ ?_
        · exact (continuousAt_const.add hlog).div continuousAt_id (ne_of_gt ht0)
        · filter_upwards [Ioi_mem_nhds h2] with u hu
          exact (hp_large u hu).symm
  have hp_meas : Measurable p := by
    rw [hp]
    refine Measurable.ite measurableSet_Iio measurable_const ?_
    refine Measurable.ite measurableSet_Iic ?_ ?_
    · exact measurable_const.div measurable_id
    · exact (measurable_const.add
        (Real.measurable_log.comp (measurable_id.sub measurable_const))).div measurable_id
  -- continuity of the adjoint function on `(0, ∞)`
  have hq : ContinuousOn adjQB8 (Set.Ioi 0) := fun s hs =>
    (hasDerivAt_adjQB8_integral s hs).continuousAt.continuousWithinAt
  have hqAt : ∀ s : ℝ, 0 < s → ContinuousAt adjQB8 s := by
    intro s hs
    exact (hq s hs).continuousAt (Ioi_mem_nhds hs)
  -- the integrand of the pairing
  set g : ℝ → ℝ := fun t => p t * adjQB8 (t + 1) with hgdef
  have hg_eq : ∀ t : ℝ, g t = p t * adjQB8 (t + 1) := by
    intro t; rw [hgdef]
  have hg_cont : ∀ t ∈ Set.Ioi (0 : ℝ), t ≠ 1 → t ≠ 2 → ContinuousAt g t := by
    intro t ht ht1 ht2
    have ht0 : 0 < t := ht
    have h2 : ContinuousAt (fun u : ℝ => adjQB8 (u + 1)) t := by
      have hh : Tendsto (fun u : ℝ => u + 1) (𝓝 t) (𝓝 (t + 1)) := by
        exact tendsto_id.add_const 1
      exact (hqAt (t + 1) (by linarith)).tendsto.comp hh
    have h1 : ContinuousAt p t := hp_cont t ht ht1 ht2
    rw [hgdef]
    exact h1.mul h2
  -- global measurability of the adjoint function, through the continuous function `einc`
  set einc : ℝ → ℝ := fun x => if 0 < x then einB8 x else 0 with heinc
  have heinc_cont : Continuous einc := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with h | h | h
    · refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [Iio_mem_nhds h] with u hu
      rw [heinc]
      simp [not_lt.mpr (le_of_lt (Set.mem_Iio.mp hu))]
    · subst h
      have hb : ∀ u : ℝ, ‖einc u‖ ≤ ‖u‖ := by
        intro u
        rcases le_or_gt u 0 with hu | hu
        · rw [heinc]; simp [not_lt.mpr hu]
        · rw [heinc]; simp only [ite_eq_left hu, Real.norm_eq_abs]
          exact (abs_einB8_le hu.le).trans_eq (abs_of_pos hu).symm
      rw [ContinuousAt, show einc 0 = 0 by rw [heinc]; simp]
      have hnorm : Tendsto (fun u : ℝ => ‖einc u‖) (𝓝 0) (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (show Tendsto (fun u : ℝ => ‖u‖) (𝓝 0) (𝓝 0) from by
            simpa using (continuous_norm.tendsto (0 : ℝ)))
          (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hb)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    · have hev : einB8 =ᶠ[𝓝 x] einc := by
        filter_upwards [Ioi_mem_nhds h] with u hu
        rw [heinc]
        simp [Set.mem_Ioi.mp hu]
      exact (einB8_hasDerivAt h).continuousAt.congr hev
  have hq_meas : Measurable adjQB8 := by
    have hjoint : StronglyMeasurable
        (Function.uncurry (fun s x : ℝ => exp (-s * x - einc x))) := by
      refine Continuous.stronglyMeasurable ?_
      fun_prop
    have h := hjoint.integral_prod_right (ν := volume.restrict (Set.Ioi 0))
    have heq : ∀ s : ℝ,
        (∫ x, exp (-s * x - einc x) ∂(volume.restrict (Set.Ioi 0))) = adjQB8 s := by
      intro s
      rw [show adjQB8 s = ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x) from rfl]
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro x hx
      rw [heinc]
      simp [show (0 : ℝ) < x from hx]
    exact (funext heq) ▸ h.measurable
  have hg_meas : Measurable g := by
    rw [hgdef]
    exact hp_meas.mul (hq_meas.comp (measurable_id.add measurable_const))
  have hae_g : AEStronglyMeasurable g (volume.restrict (Set.uIcc (0 : ℝ) 3)) :=
    hg_meas.aestronglyMeasurable
  have hg_int : IntegrableOn g (Set.uIcc (0 : ℝ) 3) := by
    have hfin : volume (Set.uIcc (0 : ℝ) 3) < ⊤ := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), Real.volume_Icc]
      simp
    refine IntegrableOn.of_bound (s := Set.uIcc (0 : ℝ) 3) (μ := volume) hfin hae_g 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_uIcc] with t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 3 := by
      simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3)] using ht
    have ht0 : (0 : ℝ) ≤ t := ht'.1
    have ht3 : t ≤ 3 := ht'.2
    have hpt : |p t| ≤ 1 := by
      rcases lt_or_eq_of_le ht0 with h | h
      · exact hp_bound t h ht3
      · rw [← h]
        rw [hp_small 0 (by norm_num)]
        norm_num
    have hq1 := adjQB8_nonneg_le (s := t + 1) (by linarith)
    have hqt : adjQB8 (t + 1) ≤ 1 := by
      refine hq1.2.trans ?_
      rw [div_le_one (by linarith : (0 : ℝ) < t + 1)]
      linarith
    have hgt : |g t| = |p t| * adjQB8 (t + 1) := by
      rw [hg_eq, abs_mul, abs_of_nonneg hq1.1]
    rw [Real.norm_eq_abs, hgt]
    calc |p t| * adjQB8 (t + 1) ≤ 1 * 1 := mul_le_mul hpt hqt hq1.1 zero_le_one
      _ = 1 := one_mul 1
  -- interval integrability on every subinterval of `[0, 3]`
  have hinter : ∀ a b : ℝ, a ≤ b → 0 ≤ a → b ≤ 3 → IntervalIntegrable g volume a b := by
    intro a b hab ha hb
    have hsub : Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 3 := by
      intro t ht
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), Set.mem_Icc]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hg_int.mono_set hsub).intervalIntegrable
  -- the uniform bound `‖g‖ ≤ 1` on `(0, 3]`
  have hG_bd : ∀ t ∈ Set.uIoc (0 : ℝ) 3, ‖g t‖ ≤ 1 := by
    intro t ht
    simp only [Set.uIoc, Set.mem_Ioc, min_eq_left (by norm_num : (0 : ℝ) ≤ 3),
      max_eq_right (by norm_num : (0 : ℝ) ≤ 3)] at ht
    have ht0 : 0 < t := ht.1
    have ht3 : t ≤ 3 := ht.2
    have hpt : |p t| ≤ 1 := hp_bound t ht0 ht3
    have hq1 := adjQB8_nonneg_le (s := t + 1) (by linarith)
    have hqt : adjQB8 (t + 1) ≤ 1 := by
      refine hq1.2.trans ?_
      rw [div_le_one (by linarith : (0 : ℝ) < t + 1)]
      linarith
    have hgt : |g t| = |p t| * adjQB8 (t + 1) := by
      rw [hg_eq, abs_mul, abs_of_nonneg hq1.1]
    rw [Real.norm_eq_abs, hgt]
    calc |p t| * adjQB8 (t + 1) ≤ 1 * 1 := mul_le_mul hpt hqt hq1.1 zero_le_one
      _ = 1 := one_mul 1
  -- the primitive of `g` from `0` is `1`-Lipschitz, hence continuous
  have hG_cont : ContinuousOn (fun s : ℝ => ∫ t in (0 : ℝ)..s, g t) (Set.uIcc (0 : ℝ) 3) := by
    refine LipschitzOnWith.continuousOn (K := 1) ?_
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simp only [Set.uIcc, Set.mem_Icc] at hx hy
    have hx0 : 0 ≤ x := le_trans (le_min le_rfl (by norm_num : (0 : ℝ) ≤ 3)) hx.1
    have hx3 : x ≤ 3 := le_trans hx.2 (max_le (by norm_num : (0 : ℝ) ≤ 3) le_rfl)
    have hy0 : 0 ≤ y := le_trans (le_min le_rfl (by norm_num : (0 : ℝ) ≤ 3)) hy.1
    have hy3 : y ≤ 3 := le_trans hy.2 (max_le (by norm_num : (0 : ℝ) ≤ 3) le_rfl)
    have hsub2 : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 3 → Set.uIoc a b ⊆ Set.uIoc (0 : ℝ) 3 := by
      intro a b ha hab hb t ht
      rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 3), Set.mem_Ioc]
      exact ⟨lt_of_le_of_lt ha ht.1, le_trans ht.2 hb⟩
    rcases le_total x y with h | h
    · have hsplit : ∫ t in (0 : ℝ)..y, g t = (∫ t in (0 : ℝ)..x, g t) + ∫ t in x..y, g t := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hinter 0 x hx0 le_rfl hx3) (hinter x y h hx0 hy3)).symm
      have hd : dist (∫ t in (0 : ℝ)..x, g t) (∫ t in (0 : ℝ)..y, g t)
          = |∫ t in x..y, g t| := by
        rw [Real.dist_eq, hsplit, abs_sub_comm]
        congr 1
        ring
      rw [hd]
      calc |∫ t in x..y, g t| ≤ 1 * |y - x| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun t ht => hG_bd t (hsub2 x y hx0 h hy3 ht))
        _ = 1 * dist x y := by rw [Real.dist_eq, abs_sub_comm]
    · have hsplit : ∫ t in (0 : ℝ)..x, g t = (∫ t in (0 : ℝ)..y, g t) + ∫ t in y..x, g t := by
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hinter 0 y hy0 le_rfl hy3) (hinter y x h hy0 hx3)).symm
      have hd : dist (∫ t in (0 : ℝ)..x, g t) (∫ t in (0 : ℝ)..y, g t)
          = |∫ t in y..x, g t| := by
        rw [Real.dist_eq, hsplit]
        congr 1
        ring
      rw [hd]
      calc |∫ t in y..x, g t| ≤ 1 * |x - y| :=
            intervalIntegral.norm_integral_le_of_norm_le_const
              (fun t ht => hG_bd t (hsub2 y x hy0 h hx3 ht))
        _ = 1 * dist x y := by rw [Real.dist_eq]
  have hprim_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 3, s ≠ 1 → s ≠ 2 →
      HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) (g s) s := by
    intro s hs hs1 hs2
    have hcont : ContinuousAt g s := hg_cont s hs.1 hs1 hs2
    have hmem : Set.uIcc (0 : ℝ) 3 ∈ 𝓝 s := by
      refine Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2) ?_
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), Set.mem_Icc]
      exact ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    exact intervalIntegral.integral_hasDerivAt_right
      (hinter 0 s (le_of_lt hs.1) le_rfl (le_of_lt hs.2)) ⟨_, hmem, hae_g⟩ hcont
  have hsplit_all : ∀ u ∈ Set.Icc (1 : ℝ) 3,
      ∫ t in (u - 1)..u, g t = (∫ t in (0 : ℝ)..u, g t) - ∫ t in (0 : ℝ)..(u - 1), g t := by
    intro u hu
    refine eq_sub_iff_add_eq.mpr ?_
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hinter 0 (u - 1) (by linarith [hu.1]) le_rfl (by linarith [hu.2]))
      (hinter (u - 1) u (by linarith [hu.1]) (by linarith [hu.1])
        (by linarith [hu.2]))
  have hI_deriv : ∀ s ∈ Set.Ioo (1 : ℝ) 3, s ≠ 2 →
      HasDerivAt (fun u : ℝ => ∫ t in (u - 1)..u, g t) (g s - g (s - 1)) s := by
    intro s hs hs2
    have hs1 : (0 : ℝ) < s := by linarith [hs.1]
    have hev : (fun u : ℝ => ∫ t in (u - 1)..u, g t)
        =ᶠ[𝓝 s] fun u => (∫ t in (0 : ℝ)..u, g t) - ∫ t in (0 : ℝ)..(u - 1), g t := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
      exact hsplit_all u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
    have h1 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) (g s) s :=
      hprim_deriv s ⟨hs1, hs.2⟩ (by linarith [hs.1]) hs2
    have h2 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..(u - 1), g t) (g (s - 1)) s := by
      have hcomp : HasDerivAt (fun u : ℝ => u - 1) 1 s := by
        simpa using (hasDerivAt_id s).sub_const 1
      have houter : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) (g (s - 1)) (s - 1) :=
        hprim_deriv (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩
          (by intro h; apply hs2; linarith) (by intro h; linarith [hs.2])
      have hh := houter.comp s hcomp
      convert hh using 1
      · funext u
        rfl
      · ring
    exact (h1.sub h2).congr_of_eventuallyEq hev
  -- the pairing function
  set F : ℝ → ℝ := fun s => s * p s * adjQB8 s + ∫ t in (s - 1)..s, g t with hF
  have hF_deriv : ∀ s ∈ Set.Ioo (1 : ℝ) 2 ∪ Set.Ioo (2 : ℝ) 3, HasDerivAt F 0 s := by
    intro s hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hs2 : s ≠ 2 := by linarith
      have hA : HasDerivAt (fun u : ℝ => u * p u * adjQB8 u) (-adjQB8 (s + 1) / s) s := by
        have hev : (fun u : ℝ => u * p u * adjQB8 u) =ᶠ[𝓝 s] adjQB8 := by
          filter_upwards [Ioo_mem_nhds h1 h2] with u hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          rw [hp_mid u hu.1.le hu.2.le, div_eq_mul_inv, one_mul, mul_inv_cancel₀ hu0, one_mul]
        have h0 := (hasDerivAt_adjQB8_integral s (by linarith)).congr_of_eventuallyEq hev
        convert h0 using 1
        rw [adjQB8_succ_eq (show (0 : ℝ) < s by linarith)]
        field_simp
      have hI := hI_deriv s ⟨by linarith, by linarith⟩ hs2
      have hps : p s * adjQB8 (s + 1) = adjQB8 (s + 1) / s := by
        rw [hp_mid s (by linarith) (by linarith), one_div, div_eq_mul_inv, mul_comm]
      have hp0 : p (s - 1) = 0 := hp_small (s - 1) (by linarith)
      rw [hF]
      refine (hA.add hI).congr_deriv ?_
      rw [hg_eq s, hg_eq (s - 1), show (s : ℝ) - 1 + 1 = s by ring, hps, hp0, zero_mul,
        sub_zero]
      ring
    · have hs2 : s ≠ 2 := by linarith
      have hs1 : (0 : ℝ) < s := by linarith
      have hA : HasDerivAt (fun u : ℝ => u * p u * adjQB8 u)
          ((1 / (s - 1)) * adjQB8 s + (1 + log (s - 1)) * (-adjQB8 (s + 1) / s)) s := by
        have hev : (fun u : ℝ => u * p u * adjQB8 u)
            =ᶠ[𝓝 s] (fun u => (1 + log (u - 1)) * adjQB8 u) := by
          filter_upwards [Ioo_mem_nhds h1 h2] with u hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          rw [hp_large u hu.1]
          field_simp
        have hlog : HasDerivAt (fun u : ℝ => 1 + log (u - 1)) (1 / (s - 1)) s := by
          have hsub : HasDerivAt (fun u : ℝ => u - 1) 1 s := by
            simpa using (hasDerivAt_id s).sub_const 1
          have hcomp := (Real.hasDerivAt_log (by linarith : s - 1 ≠ 0)).comp s hsub
          have hlog' : HasDerivAt (fun u : ℝ => log (u - 1)) (1 / (s - 1)) s := by
            convert hcomp using 1
            · ext u
              rfl
            · rw [one_div, mul_one]
          exact hlog'.const_add 1
        have h0 := (hlog.mul (hasDerivAt_adjQB8_integral s hs1)).congr_of_eventuallyEq hev
        convert h0 using 1
        rw [adjQB8_succ_eq hs1]
        field_simp
      have hI := hI_deriv s ⟨by linarith, by linarith⟩ hs2
      have hps : p s * adjQB8 (s + 1) = ((1 + log (s - 1)) / s) * adjQB8 (s + 1) := by
        rw [hp_large s h1]
      have hps1 : p (s - 1) * adjQB8 s = (1 / (s - 1)) * adjQB8 s := by
        rw [hp_mid (s - 1) (by linarith) (by linarith)]
      rw [hF]
      refine (hA.add hI).congr_deriv ?_
      rw [hg_eq s, hg_eq (s - 1), show (s : ℝ) - 1 + 1 = s by ring, hps, hps1]
      field_simp
      ring
  -- continuity of `F` on the two closed intervals
  have hA_cont : ∀ a b : ℝ, a ≤ b → 1 ≤ a → b ≤ 2 →
      ContinuousOn (fun s : ℝ => s * p s * adjQB8 s) (Set.uIcc a b) := by
    intro a b hab ha hb
    have hq' : ContinuousOn adjQB8 (Set.uIcc a b) := by
      refine hq.mono ?_
      intro x hx
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1])
    have heq : ∀ u ∈ Set.uIcc a b, u * p u * adjQB8 u = adjQB8 u := by
      intro u hu
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at hu
      have hu1 : (1 : ℝ) ≤ u := le_trans ha hu.1
      have hu2 : u ≤ 2 := le_trans hu.2 hb
      rcases hu1.eq_or_lt with h | h
      · rw [← h, hp_one]; ring
      · rw [hp_mid u hu1 hu2, div_eq_mul_inv, one_mul,
          mul_inv_cancel₀ (by linarith : u ≠ 0), one_mul]
    refine hq'.congr (fun u hu => ?_)
    rw [heq u hu]
  have hI_cont : ∀ a b : ℝ, a ≤ b → 1 ≤ a → b ≤ 3 →
      ContinuousOn (fun u : ℝ => ∫ t in (u - 1)..u, g t) (Set.uIcc a b) := by
    intro a b hab ha hb
    have hG1 : ContinuousOn (fun u : ℝ => ∫ t in (0 : ℝ)..u, g t) (Set.uIcc a b) := by
      refine hG_cont.mono ?_
      intro x hx
      rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), Set.mem_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hG2 : ContinuousOn (fun u : ℝ => ∫ t in (0 : ℝ)..(u - 1), g t) (Set.uIcc a b) := by
      have hcomp : ContinuousOn (fun u : ℝ => u - 1) (Set.uIcc a b) := by fun_prop
      have hmaps : Set.MapsTo (fun u : ℝ => u - 1) (Set.uIcc a b) (Set.uIcc (0 : ℝ) 3) := by
        intro u hu
        rw [Set.uIcc_of_le hab, Set.mem_Icc] at hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3), Set.mem_Icc]
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hh := hG_cont.comp hcomp hmaps
      convert hh using 1
      funext u
      rfl
    refine (hG1.sub hG2).congr ?_
    intro u hu
    rw [Set.uIcc_of_le hab, Set.mem_Icc] at hu
    exact hsplit_all u ⟨le_trans ha hu.1, by linarith [hu.2, hb]⟩
  have hA_cont23 : ContinuousOn (fun s : ℝ => s * p s * adjQB8 s) (Set.uIcc (2 : ℝ) 3) := by
    have hq2 : ContinuousOn adjQB8 (Set.uIcc (2 : ℝ) 3) := by
      refine hq.mono ?_
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3), Set.mem_Icc] at hx
      exact Set.mem_Ioi.mpr (by linarith [hx.1])
    have hlog1 : ContinuousOn (fun u : ℝ => 1 + log (u - 1)) (Set.uIcc (2 : ℝ) 3) := by
      have hsub : ContinuousOn (fun u : ℝ => u - 1) (Set.uIcc (2 : ℝ) 3) := by fun_prop
      have hlog' : ContinuousOn (fun u : ℝ => log (u - 1)) (Set.uIcc (2 : ℝ) 3) := by
        refine ContinuousOn.log hsub ?_
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3), Set.mem_Icc] at hu
        linarith [hu.1]
      exact continuousOn_const.add hlog'
    have hprod : ContinuousOn (fun u : ℝ => (1 + log (u - 1)) * adjQB8 u)
        (Set.uIcc (2 : ℝ) 3) := hlog1.mul hq2
    refine hprod.congr ?_
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3), Set.mem_Icc] at hu
    have hcase : u * p u = 1 + log (u - 1) := by
      rcases hu.1.eq_or_lt with h | h
      · rw [← h, hp_two]; norm_num
      · rw [hp_large u h]; field_simp
    show u * p u * adjQB8 u = (1 + log (u - 1)) * adjQB8 u
    rw [hcase]
  have hF_cont12 : ContinuousOn F (Set.uIcc (1 : ℝ) 2) := by
    rw [hF]
    exact (hA_cont 1 2 one_le_two le_rfl (by norm_num)).add
      (hI_cont 1 2 one_le_two le_rfl (by norm_num))
  have hF_cont23 : ContinuousOn F (Set.uIcc (2 : ℝ) 3) := by
    rw [hF]
    refine (hA_cont23).add (hI_cont 2 3 (by norm_num) (by norm_num) le_rfl)
  -- `F` is constant
  have hFTC12 : F 2 = F 1 := by
    have hcont : ContinuousOn F (Set.Icc (1 : ℝ) 2) := by
      simpa only [Set.uIcc_of_le one_le_two] using hF_cont12
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (1 : ℝ)) (b := 2)
      (by norm_num) hcont (f' := fun _ => (0 : ℝ))
      (fun x hx => hF_deriv x (Or.inl hx)) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h
    linarith
  have hFTC23 : F 3 = F 2 := by
    have hcont : ContinuousOn F (Set.Icc (2 : ℝ) 3) := by
      simpa only [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 3)] using hF_cont23
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := (2 : ℝ)) (b := 3)
      (by norm_num) hcont (f' := fun _ => (0 : ℝ))
      (fun x hx => hF_deriv x (Or.inr hx)) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h
    linarith
  -- values at the endpoints
  have hF1 : F 1 = adjQB8 1 := by
    rw [hF]
    change 1 * p 1 * adjQB8 1 + ∫ t in (1 : ℝ) - 1..1, g t = adjQB8 1
    rw [show (1 : ℝ) - 1 = 0 by norm_num]
    have hz : ∫ t in (0 : ℝ)..1, g t = 0 := by
      rw [intervalIntegral.integral_congr_ae (f := g) (g := fun _ => (0 : ℝ)) ?_,
        intervalIntegral.integral_zero]
      filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 by
        rw [MeasureTheory.ae_iff]; simp] with t ht1 htmem
      rw [Set.uIoc_of_le zero_le_one, Set.mem_Ioc] at htmem
      rw [hg_eq t, hp_small t (lt_of_le_of_ne htmem.2 ht1), zero_mul]
    rw [hz, hp_one]
    ring
  have hF3 : F 3 = kConstB8 adjQB8 := by
    rw [hF]
    change 3 * p 3 * adjQB8 3 + ∫ t in (3 : ℝ) - 1..3, g t
      = adjQB8 3 * (1 + log 2) + ∫ t in (2 : ℝ)..3, (1 + log (t - 1)) * adjQB8 (t + 1) / t
    rw [show (3 : ℝ) - 1 = 2 by norm_num]
    have hz : ∫ t in (2 : ℝ)..3, g t
        = ∫ t in (2 : ℝ)..3, (1 + log (t - 1)) * adjQB8 (t + 1) / t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 2 by
          rw [MeasureTheory.ae_iff]; simp,
        show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 3 by
          rw [MeasureTheory.ae_iff]; simp] with t ht2 ht3 hmem
      rw [Set.uIoc_of_le (by norm_num : (2 : ℝ) ≤ 3), Set.mem_Ioc] at hmem
      rw [hg_eq t, hp_large t hmem.1]
      field_simp
    rw [hz]
    have h3 : 3 * p 3 = 1 + log 2 := by
      rw [hp_three, mul_comm, div_mul_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
    rw [h3]
    ring
  rw [← hF3, ← hF1, hFTC23, hFTC12]

/-- LEAF: Nathanson Theorem 9.4, the delay relation of the adjoint function: for s > 0,
q'(s) = - the integral of x exp (- s x - Ein x) by differentiation under the integral, and
integrating by parts with d/dx exp (- s x - Ein x) = - (s + (1 - e ^ -x) / x) times the
integrand gives s q'(s) = - q(s + 1). Class MEDIUM: dominated differentiation of a
parameter integral plus integration by parts on (0, ∞). -/
theorem leafB8_adjQ_deriv (s : ℝ) (hs : 0 < s) :
    HasDerivAt adjQB8 (-adjQB8 (s + 1) / s) s := by
  have h := hasDerivAt_adjQB8_integral s hs
  convert h using 1
  rw [adjQB8_succ_eq hs]
  field_simp

/-- LEAF: Nathanson Theorem 9.4, normalization of the adjoint function: s q(s) → 1 as
s → ∞, by the substitution x = y / s, s q(s) = the integral over y > 0 of
exp (- y - Ein (y / s)), and Ein (y / s) → 0 with 0 ≤ Ein, dominated convergence. Class
MEDIUM: dominated convergence on (0, ∞) and continuity of Ein at 0. -/
theorem leafB8_adjQ_tendsto :
    Filter.Tendsto (fun s => s * adjQB8 s) Filter.atTop (nhds 1) := by
  have hbound : ∀ᶠ s : ℝ in atTop, ‖s * adjQB8 s - 1‖ ≤ 1 / s := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s := by linarith
    have hid : s * adjQB8 s - 1
        = -(∫ x in Set.Ioi (0 : ℝ), (1 - exp (-x)) / x * exp (-s * x - einB8 x)) := by
      rw [mul_adjQB8_eq hs0]; ring
    rw [hid, norm_neg, Real.norm_eq_abs]
    exact abs_ratio_integral_le hs0
  have hinv : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hnorm : Tendsto (fun s : ℝ => ‖s * adjQB8 s - 1‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun _ => norm_nonneg _) hbound
  have hzero : Tendsto (fun s : ℝ => s * adjQB8 s - 1) atTop (𝓝 0) := by
    rwa [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := hzero.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
  simpa [sub_add_cancel] using h2

/-- LEAF: Nathanson Theorem 9.4, the Mertens type constant: for the explicit adjoint
function, K(q) = q(3) (1 + log 2) + the integral over [2, 3] of
(1 + log (t - 1)) q(t + 1) / t equals e ^ -γ, through Ein x = log x + γ + E_1(x) and the
integral of e ^ -t / t. Numerically K(q) = 0.5614595. Class HARD: Laplace transform
identities and γ as a limit of the exponential integral. -/
theorem leafB8_adjQ_K : kConstB8 adjQB8 = exp (-eulerMascheroniConstant) := by
  rw [kConstB8_adjQB8_eq, adjQB8_one]

/-- Twin of leafB8_adjoint of Split1122bBoundary8.lean, statement copied verbatim, from
the three LEAFs above with q the explicit adjoint function adjQB8. -/
theorem leafB8_adjoint_twin :
    ∃ q : ℝ → ℝ, IsAdjB8 q ∧ kConstB8 q = exp (-eulerMascheroniConstant) :=
  ⟨adjQB8, ⟨fun s hs => leafB8_adjQ_deriv s hs, leafB8_adjQ_tendsto⟩, leafB8_adjQ_K⟩

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leafB8_adjoint_twin