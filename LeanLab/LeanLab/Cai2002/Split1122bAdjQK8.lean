/-
Split of the LEAF leafB8_adjQ_K of Split1122bAdjoint8.lean: K(q) = e ^ -γ for the explicit
adjoint function q of Nathanson Theorem 9.4, as quoted by Bordignon, Johnston and
Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, page 6.
Argument: with p(t) = 0 on (0, 1), p(t) = 1 / t on [1, 2], p(t) = (1 + log (t - 1)) / t on
[2, 3], one has (s p(s))' = p(s - 1), so the adjoint pairing s p(s) q(s) plus the integral
of p(t) q(t + 1) over [s - 1, s] is constant on [1, 3]; at s = 3 it is K(q), at s = 1 it is
q(1). Then d/dx (x e ^ -Ein x) = e ^ (-x - Ein x), so q(1) is the limit of X e ^ -Ein X,
which is e ^ -γ since Ein X = log X + γ + o(1).
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split1122bAdjoint8

open Real Filter Topology
open MeasureTheory Set

noncomputable section

namespace LeanLab.Cai2002

/-! ### Helpers for the exponential integral Ein and for the adjoint pairing

Private helper lemmas, proved here so that the three leaves below need no extra import. -/

private lemma one_sub_exp_neg_le (t : ℝ) : 1 - exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

private lemma one_sub_exp_neg_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ 1 - exp (-t) := by
  have h : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma ein_f_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - exp (-t)) / t ∧ (1 - exp (-t)) / t ≤ 1 := by
  refine ⟨div_nonneg (one_sub_exp_neg_nonneg ht) ht, ?_⟩
  rcases ht.eq_or_lt with h | h
  · subst h; simp
  · rw [div_le_one h]; exact one_sub_exp_neg_le t

private lemma ein_f_meas : Measurable (fun t : ℝ => (1 - exp (-t)) / t) := by fun_prop

private lemma ein_f_ii {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (1 - exp (-t)) / t) volume 0 x := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ein_f_meas.aestronglyMeasurable ?_
  rw [uIoc_of_le hx]
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
  have hb := ein_f_bounds (le_of_lt ht.1)
  show ‖(1 - exp (-t)) / t‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2

private lemma ein_f_cont {t : ℝ} (ht : t ≠ 0) :
    ContinuousAt (fun t : ℝ => (1 - exp (-t)) / t) t := by
  fun_prop (disch := exact ht)

private lemma ein_abs_le {x : ℝ} (hx : 0 ≤ x) : |einB8 x| ≤ x := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := 1)
    (f := fun t : ℝ => (1 - exp (-t)) / t) (fun t ht => by
      rw [uIoc_of_le hx] at ht
      have hb := ein_f_bounds (le_of_lt ht.1)
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]; exact hb.2)
  simpa [einB8, abs_of_nonneg hx] using h

private lemma ein_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt einB8 ((1 - exp (-x)) / x) x := by
  unfold einB8
  exact intervalIntegral.integral_hasDerivAt_right (ein_f_ii hx.le)
    ein_f_meas.stronglyMeasurable.stronglyMeasurableAtFilter (ein_f_cont hx.ne')

private lemma log_mul_exp_neg_integrableOn :
    IntegrableOn (fun t : ℝ => log t * exp (-t)) (Ioi 0) := by
  by_contra h
  have h1 := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h] at h1
  have h2 := one_half_lt_eulerMascheroniConstant
  rw [h1] at h2; norm_num at h2

private lemma log_mul_exp_neg_ii {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => log t * exp (-t)) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  exact log_mul_exp_neg_integrableOn.mono_set Ioc_subset_Ioi_self

private lemma ein_ibp_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (1 - exp (-t)) * log t)
      (exp (-t) * log t + (1 - exp (-t)) * t⁻¹) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - exp (-t)) (exp (-t)) t := by
    have h := ((hasDerivAt_neg t).exp).const_sub 1
    simpa using h
  exact h1.mul (Real.hasDerivAt_log ht.ne')

/-- Integration by parts, in difference form: for `0 < e ≤ x` the difference of `Ein` is the
difference of `(1 - e^{-x}) log x - ∫₀^x log t · e^{-t}`. -/
private lemma einB8_sub_of_pos {e x : ℝ} (he : 0 < e) (hex : e ≤ x) :
    einB8 x - einB8 e =
      ((1 - exp (-x)) * log x - ∫ t in (0 : ℝ)..x, log t * exp (-t)) -
        ((1 - exp (-e)) * log e - ∫ t in (0 : ℝ)..e, log t * exp (-t)) := by
  have hx : 0 < x := he.trans_le hex
  have hpos : ∀ t ∈ uIcc e x, 0 < t := fun t ht => by
    rw [uIcc_of_le hex] at ht; exact he.trans_le ht.1
  have hE : einB8 x - einB8 e = ∫ t in e..x, (1 - exp (-t)) / t := by
    unfold einB8; exact intervalIntegral.integral_interval_sub_left (ein_f_ii hx.le) (ein_f_ii he.le)
  have hgI : (∫ t in (0 : ℝ)..x, log t * exp (-t)) - ∫ t in (0 : ℝ)..e, log t * exp (-t)
      = ∫ t in e..x, log t * exp (-t) :=
    intervalIntegral.integral_interval_sub_left (log_mul_exp_neg_ii hx.le) (log_mul_exp_neg_ii he.le)
  have hcont_u' : ContinuousOn
      (fun t : ℝ => exp (-t) * log t + (1 - exp (-t)) * t⁻¹) (uIcc e x) := by
    intro t ht
    have hne := (hpos t ht).ne'
    exact (by fun_prop (disch := exact hne) : ContinuousAt
      (fun t : ℝ => exp (-t) * log t + (1 - exp (-t)) * t⁻¹) t).continuousWithinAt
  have hcont_g : ContinuousOn (fun t : ℝ => log t * exp (-t)) (uIcc e x) := by
    intro t ht
    have hne := (hpos t ht).ne'
    exact (by fun_prop (disch := exact hne) : ContinuousAt
      (fun t : ℝ => log t * exp (-t)) t).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => ein_ibp_hasDerivAt (hpos t ht)) hcont_u'.intervalIntegrable
  have hcongr : ∫ t in e..x, (1 - exp (-t)) / t
      = ∫ t in e..x, ((exp (-t) * log t + (1 - exp (-t)) * t⁻¹) - log t * exp (-t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    ring
  rw [hE, hcongr, intervalIntegral.integral_sub hcont_u'.intervalIntegrable
    hcont_g.intervalIntegrable, hFTC, ← hgI]
  ring

/-- `(1 - e^{-e}) log e - ∫₀^e log t · e^{-t} → 0` as `e → 0⁺`. -/
private lemma ein_G_tendsto_zero :
    Tendsto (fun e : ℝ => (1 - exp (-e)) * log e - ∫ t in (0 : ℝ)..e, log t * exp (-t))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun e : ℝ => (1 - exp (-e)) * log e) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun e : ℝ => |log e * e|) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
      simpa using h
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (one_sub_exp_neg_nonneg he.le),
      abs_of_pos he, mul_comm |log e| e]
    exact mul_le_mul_of_nonneg_right (one_sub_exp_neg_le e) (abs_nonneg _)
  have h2 : Tendsto (fun e : ℝ => ∫ t in (0 : ℝ)..e, log t * exp (-t)) (𝓝[>] 0) (𝓝 0) := by
    have hint : IntegrableOn (fun t : ℝ => log t * exp (-t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
      exact log_mul_exp_neg_integrableOn.mono_set Ioc_subset_Ioi_self
    have hc := intervalIntegral.continuousOn_primitive_interval hint 0 (by simp)
    have hc' : ContinuousWithinAt (fun e : ℝ => ∫ t in (0 : ℝ)..e, log t * exp (-t))
        (Ioi 0) 0 := by
      refine hc.mono_of_mem_nhdsWithin ?_
      rw [uIcc_of_le zero_le_one]
      exact Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self
    simpa using hc'.tendsto
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

/-- Integration by parts in the form of Abramowitz and Stegun 5.1.39 with 5.1.40:
`Ein x = (1 - e^{-x}) log x - ∫₀^x log t · e^{-t}` for `x > 0`. -/
private lemma einB8_eq {x : ℝ} (hx : 0 < x) :
    einB8 x = (1 - exp (-x)) * log x - ∫ t in (0 : ℝ)..x, log t * exp (-t) := by
  have hlim : Tendsto
      (fun e => einB8 e - ((1 - exp (-e)) * log e - ∫ t in (0 : ℝ)..e, log t * exp (-t)))
      (𝓝[>] 0) (𝓝 0) := by
    have hE : Tendsto einB8 (𝓝[>] 0) (𝓝 0) := by
      have habs : Tendsto (fun e : ℝ => |e|) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h
      refine squeeze_zero_norm' ?_ habs
      filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
      rw [Real.norm_eq_abs, abs_of_pos he]; exact ein_abs_le he.le
    simpa using hE.sub ein_G_tendsto_zero
  have hev :
      (fun e => einB8 e - ((1 - exp (-e)) * log e - ∫ t in (0 : ℝ)..e, log t * exp (-t)))
        =ᶠ[𝓝[>] 0]
      fun _ => einB8 x - ((1 - exp (-x)) * log x - ∫ t in (0 : ℝ)..x, log t * exp (-t)) := by
    filter_upwards [Ioo_mem_nhdsGT hx] with e he
    have h := einB8_sub_of_pos he.1 he.2.le
    linarith
  have h := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  linarith

/-- Nathanson Theorem 9.4, adjoint pairing: for any `q` with `s q'(s) = - q(s + 1)` on `s > 0`,
`K(q) = q(1)`. By parts on `[2, 3]` with `q(t + 1) = - t q'(t)`, then `t = u + 1` and the
delay relation again on `[1, 2]`. -/
private lemma adjQK_pairing_of_deriv (q : ℝ → ℝ)
    (hq : ∀ s : ℝ, 0 < s → HasDerivAt q (-q (s + 1) / s) s) : kConstB8 q = q 1 := by
  have hqc : ∀ s : ℝ, 0 < s → ContinuousAt q s := fun s hs => (hq s hs).continuousAt
  -- Step A: FTC on f t = (1 + log (t-1)) * q t over [2,3]
  have hA : ∫ t in (2 : ℝ)..3,
      (1 / (t - 1) * q t + (1 + log (t - 1)) * (-q (t + 1) / t))
      = (1 + log (3 - 1)) * q 3 - (1 + log (2 - 1)) * q 2 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (1 + log (t - 1)) * q t)
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      have hl : HasDerivAt (fun t => 1 + log (t - 1)) (1 / (t - 1)) t := by
        have h := ((hasDerivAt_id t).sub_const 1).log ht1.ne'
        simpa using h.const_add 1
      exact hl.mul (hq t (by linarith [ht.1]))
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      have ht1 : 0 < t - 1 := by linarith [ht.1]
      have ht0 : 0 < t := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      have c1 : ContinuousAt (fun t : ℝ => t - 1) t := continuousAt_id.sub continuousAt_const
      have cq1 : ContinuousAt (fun t => q (t + 1)) t :=
        ContinuousAt.comp (f := fun x : ℝ => x + 1) (g := q) (hqc (t + 1) (by linarith))
          (continuousAt_id.add continuousAt_const)
      exact ((continuousAt_const.div c1 ht1.ne').mul (hqc t ht0)).add
        ((continuousAt_const.add (c1.log ht1.ne')).mul (cq1.neg.div continuousAt_id ht0.ne'))
  -- Step B: ∫_1^2 -q(u+1)/u = q 2 - q 1
  have hB : ∫ u in (1 : ℝ)..2, -q (u + 1) / u = q 2 - q 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact hq t (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      apply ContinuousAt.continuousWithinAt
      have cq1 : ContinuousAt (fun t => q (t + 1)) t :=
        ContinuousAt.comp (f := fun x : ℝ => x + 1) (g := q) (hqc (t + 1) (by linarith))
          (continuousAt_id.add continuousAt_const)
      exact cq1.neg.div continuousAt_id ht0.ne'
  -- Step C: substitution
  have hC : ∫ t in (2 : ℝ)..3, 1 / (t - 1) * q t = ∫ u in (1 : ℝ)..2, q (u + 1) / u := by
    have h := intervalIntegral.integral_comp_add_right (fun x : ℝ => 1 / (x - 1) * q x) (1 : ℝ)
      (a := 1) (b := 2)
    have e : ∫ x in (1 : ℝ)..2, 1 / (x + 1 - 1) * q (x + 1) = ∫ u in (1 : ℝ)..2, q (u + 1) / u := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only
      rw [add_sub_cancel_right]; ring
    rw [← e, h]; norm_num
  have hneg : ∫ u in (1 : ℝ)..2, q (u + 1) / u = -(q 2 - q 1) := by
    rw [← hB, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    ring
  -- integrability of the two pieces on [2,3]
  have hI1 : IntervalIntegrable (fun t => 1 / (t - 1) * q t) volume 2 3 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun t : ℝ => t - 1) t := continuousAt_id.sub continuousAt_const
    exact (continuousAt_const.div c1 ht1.ne').mul (hqc t (by linarith))
  have hI2 : IntervalIntegrable (fun t => (1 + log (t - 1)) * (-q (t + 1) / t)) volume 2 3 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    intro t ht
    have ht1 : 0 < t - 1 := by linarith [ht.1]
    have ht0 : 0 < t := by linarith [ht.1]
    apply ContinuousAt.continuousWithinAt
    have c1 : ContinuousAt (fun t : ℝ => t - 1) t := continuousAt_id.sub continuousAt_const
    have cq1 : ContinuousAt (fun t => q (t + 1)) t :=
      ContinuousAt.comp (f := fun x : ℝ => x + 1) (g := q) (hqc (t + 1) (by linarith))
        (continuousAt_id.add continuousAt_const)
    exact (continuousAt_const.add (c1.log ht1.ne')).mul (cq1.neg.div continuousAt_id ht0.ne')
  rw [intervalIntegral.integral_add hI1 hI2] at hA
  have hD : ∫ t in (2 : ℝ)..3, (1 + log (t - 1)) * q (t + 1) / t
      = -∫ t in (2 : ℝ)..3, (1 + log (t - 1)) * (-q (t + 1) / t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    ring
  unfold kConstB8
  rw [hD]
  rw [hC, hneg] at hA
  norm_num at hA
  linarith

/-- LEAF: Nathanson Theorem 9.4, adjoint pairing evaluated at s = 3 and s = 1: with
p(t) = 0 on (0, 1), 1 / t on [1, 2] and (1 + log (t - 1)) / t on [2, 3], s p(s) is
continuous at 2 and satisfies (s p(s))' = p(s - 1) on (1, 3), so by leafB8_adjQ_deriv
s q'(s) = - q(s + 1) the pairing s p(s) q(s) + the integral of p(t) q(t + 1) over
[s - 1, s] has zero derivative on (1, 2) and (2, 3); its value at 3 is kConstB8 q and its
limit at 1 from the right is q(1). Class MEDIUM: FTC for parameter integrals and
continuity of q on [1, 4]. -/
theorem leafB8_adjQK_pairing : kConstB8 adjQB8 = adjQB8 1 :=
  adjQK_pairing_of_deriv adjQB8 leafB8_adjQ_deriv

/-- LEAF: Ein x = log x + γ + E_1(x) with E_1(x) → 0, so Ein x - log x → γ as x → ∞,
Abramowitz and Stegun 5.1.39. Class HARD: needs the integral representation of the
Euler Mascheroni constant, γ = the integral over [0, 1] of (1 - e ^ -t) / t minus the
integral over [1, ∞) of e ^ -t / t. -/
theorem leafB8_ein_asymp :
    Tendsto (fun x => einB8 x - log x) atTop (𝓝 eulerMascheroniConstant) := by
  have hA : Tendsto (fun x : ℝ => exp (-x) * log x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_nonneg (exp_pos _).le (log_nonneg hx)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      rw [mul_comm x]
      exact mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
        (exp_pos _).le
  have hB := intervalIntegral_tendsto_integral_Ioi 0 log_mul_exp_neg_integrableOn tendsto_id
  have h := hA.neg.sub hB
  rw [Real.eulerMascheroniConstant_eq_neg_integral_log]
  refine (h.congr' ?_).trans_eq (by simp)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [einB8_eq hx]
  simp only [id]
  ring

/-- LEAF: g(x) = x e ^ -Ein x is continuous at 0 from the right and, for x > 0,
g'(x) = e ^ -Ein x - x Ein'(x) e ^ -Ein x = e ^ (-x - Ein x) since
Ein'(x) = (1 - e ^ -x) / x by FTC, the integrand extending continuously to 0.
Class MEDIUM: FTC for einB8 plus continuity of the integrand. -/
theorem leafB8_ein_deriv :
    ContinuousWithinAt (fun x => x * exp (-einB8 x)) (Set.Ici 0) 0 ∧
      ∀ x ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun x => x * exp (-einB8 x)) (exp (-1 * x - einB8 x)) x := by
  constructor
  · have hE : ContinuousWithinAt einB8 (Set.Ici 0) 0 := by
      have habs : Tendsto (fun e : ℝ => |e|) (𝓝[≥] 0) (𝓝 0) := by
        have h := (continuous_abs.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
        simpa using h
      have h0 : einB8 0 = 0 := by simp [einB8]
      rw [ContinuousWithinAt, h0]
      refine squeeze_zero_norm' ?_ habs
      filter_upwards [self_mem_nhdsWithin] with e (he : 0 ≤ e)
      rw [Real.norm_eq_abs, abs_of_nonneg he]; exact ein_abs_le he
    exact continuousWithinAt_id.mul
      (Real.continuous_exp.continuousAt.comp_continuousWithinAt hE.neg)
  · intro x hx
    have hx' : (0 : ℝ) < x := hx
    have h : HasDerivAt (fun x => x * exp (-einB8 x))
        (1 * exp (-einB8 x) + x * (exp (-einB8 x) * -((1 - exp (-x)) / x))) x :=
      (hasDerivAt_id' x).mul ((ein_hasDerivAt hx').neg.exp)
    refine h.congr_deriv ?_
    rw [show -1 * x - einB8 x = -x + -einB8 x by ring, Real.exp_add]
    field_simp
    ring

/-- q(1) = e ^ -γ, proved from leafB8_ein_deriv and leafB8_ein_asymp by the improper FTC. -/
theorem adjQB8_one : adjQB8 1 = exp (-eulerMascheroniConstant) := by
  obtain ⟨hc, hd⟩ := leafB8_ein_deriv
  have hlim : Tendsto (fun x => x * exp (-einB8 x)) atTop
      (𝓝 (exp (-eulerMascheroniConstant))) := by
    have h1 : Tendsto (fun x => exp (-(einB8 x - log x))) atTop
        (𝓝 (exp (-eulerMascheroniConstant))) :=
      (continuous_exp.tendsto _).comp leafB8_ein_asymp.neg
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [neg_sub, exp_sub, exp_log hx, exp_neg, div_eq_mul_inv]
  have := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hc hd
    (fun x _ => (exp_pos _).le) hlim
  unfold adjQB8
  rw [this]
  simp

/-- Twin of leafB8_adjQ_K, statement verbatim, proved from the three LEAFs above. -/
theorem leafB8_adjQ_K_twin : kConstB8 adjQB8 = exp (-eulerMascheroniConstant) := by
  rw [leafB8_adjQK_pairing, adjQB8_one]

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leafB8_adjQ_K_twin
