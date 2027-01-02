/-
AI wrote this Lean code. Codex task394, 2026-11-05.
Supporting steps and a supply decomposition of page 337, display 1.4.
The integral comparison in gammaSeq_norm_le adapts Mathlib Gamma.Beta.
Copyright 2023 David Loeffler. Released under Apache 2.0 as in Mathlib LICENSE.
Binary Goldbach is open.
-/
import Mathlib
open Complex Filter Topology Set MeasureTheory intervalIntegral Metric
namespace LeanLab.Zinoviev1997.Decomp394b
/-- Supporting finite Euler product differentiation for display 1.4 on p. 337. -/
theorem gammaSeq_logDeriv {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    logDeriv (fun z : ℂ => Complex.GammaSeq z n) s =
      Complex.log (n : ℂ) - ∑ j ∈ Finset.range (n+1), 1 / (s+j) := by
  have hshift (j : ℕ) : s+(j : ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hpow := (hasDerivAt_id s).const_cpow (c := (n : ℂ))
    (Or.inl (by exact_mod_cast hn))
  simp only [id_eq, mul_one] at hpow
  have hpnez : (n : ℂ)^s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn]
  have hf : (n : ℂ)^s * n.factorial ≠ 0 :=
    mul_ne_zero hpnez (by exact_mod_cast Nat.factorial_ne_zero n)
  have hg : (∏ j ∈ Finset.range (n+1), (s+(j : ℂ))) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun j hj => hshift j
  have hdf : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ)^z * n.factorial) s :=
    hpow.differentiableAt.mul_const _
  have hdg : DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range (n+1), (z+(j : ℂ))) s := by
    fun_prop
  have hprod : logDeriv (fun z : ℂ => ∏ j ∈ Finset.range (n+1), (z+(j : ℂ))) s =
      ∑ j ∈ Finset.range (n+1), 1/(s+(j : ℂ)) := by
    rw [logDeriv_fun_prod (fun j hj => hshift j) (fun j hj => by fun_prop)]
    apply Finset.sum_congr rfl
    intro j hj
    simp [logDeriv_apply]
  change logDeriv (fun z : ℂ => ((n : ℂ)^z * n.factorial) /
    (∏ j ∈ Finset.range (n+1), (z+(j : ℂ)))) s = _
  rw [logDeriv_fun_div s hf hg hdf hdg, hprod,
    logDeriv_mul_const s (n.factorial : ℂ) (by exact_mod_cast Nat.factorial_ne_zero n)]
  congr 1
  rw [logDeriv_apply, hpow.deriv]
  field_simp

/-- Supporting finite reciprocal rearrangement for display 1.4 on p. 337. -/
theorem gamma_reciprocal_rearrangement (w : ℂ) (n : ℕ) :
    (1/2 : ℂ) * (∑ j ∈ Finset.range (n+1), 1/(w/2+j)) =
      1/w + (1/2 : ℂ) * (harmonic n : ℂ) -
      ∑ k ∈ Finset.range n,
        (1/(2*((k+1 : ℕ) : ℂ)) - 1/(w+2*(k+1 : ℕ))) := by
  have hscale (u : ℂ) : (1/2 : ℂ) * (1/(u/2)) = 1/u := by
    simp only [one_div, inv_div]
    ring
  induction n with
  | zero => simpa using hscale w
  | succ n ih =>
    rw [Finset.sum_range_succ (n := n+1), harmonic_succ]
    conv_rhs => rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have he : w/2 + ((n : ℂ)+1) = (w+2*((n : ℂ)+1))/2 := by ring
    rw [mul_add, ih, he]
    rw [hscale]
    simp only [one_div, mul_inv_rev]
    ring

/-- Supporting finite Euler approximation formula for display 1.4 on p. 337. -/
theorem gammaSeq_normalized_logDeriv {w : ℂ} (hw : 0 < w.re) {n : ℕ} (hn : n ≠ 0) :
    (1/2 : ℂ) * logDeriv (fun z : ℂ => Complex.GammaSeq z n) (w/2) =
      (1/2 : ℂ) * (Complex.log (n : ℂ) - (harmonic n : ℂ)) - 1/w +
      ∑ k ∈ Finset.range n,
        (1/(2*((k+1 : ℕ) : ℂ)) - 1/(w+2*(k+1 : ℕ))) := by
  rw [gammaSeq_logDeriv (by simpa using (show 0 < w.re/2 by linarith)) hn]
  have hr := gamma_reciprocal_rearrangement w n
  linear_combination -hr

/-- Supporting real finite Euler formula for display 1.4 on p. 337. -/
theorem gammaSeq_real_normalized {σ T : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : n ≠ 0) :
    (1/2 : ℝ) * (logDeriv (fun z : ℂ => Complex.GammaSeq z n)
      (((σ : ℂ)+T*I)/2)).re =
      (1/2 : ℝ) * (Real.log n - (harmonic n : ℝ)) -
      (1/((σ : ℂ)+T*I)).re +
      ∑ k ∈ Finset.range n,
        (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re := by
  have hc := gammaSeq_normalized_logDeriv
    (w := (σ : ℂ)+T*I) (by simpa using hσ) hn
  have hr := congrArg Complex.re hc
  have he : (∑ k ∈ Finset.range n,
      (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ)))).re =
      ∑ k ∈ Finset.range n,
      (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re := by
    exact map_sum Complex.reAddGroupHom _ _
  rw [Complex.add_re, he] at hr
  simpa [Complex.log_re] using hr

/-- Supporting limit of the finite Euler derivatives for display 1.4 on p. 337.
Summability is an explicit input. No derivative limit for Gamma is assumed here. -/
theorem gammaSeq_real_logDeriv_limit {σ T : ℝ} (hσ : 0 < σ)
    (hs : Summable (fun k : ℕ =>
      (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re)) :
    Tendsto (fun n : ℕ => (1/2 : ℝ) *
      (logDeriv (fun z : ℂ => Complex.GammaSeq z n) (((σ : ℂ)+T*I)/2)).re)
      atTop (nhds (-Real.eulerMascheroniConstant/2 - (1/((σ : ℂ)+T*I)).re +
        ∑' k : ℕ,
          (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re)) := by
  have hh : Tendsto (fun n : ℕ => (1/2 : ℝ) * (Real.log n - (harmonic n : ℝ)))
      atTop (nhds (-Real.eulerMascheroniConstant/2)) := by
    convert (Real.tendsto_harmonic_sub_log.neg).const_mul (1/2 : ℝ) using 1
    · funext n
      ring
    · ring
  have ht := (hh.sub_const (1/((σ : ℂ)+T*I)).re).add hs.hasSum.tendsto_sum_nat
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (gammaSeq_real_normalized hσ hn).symm

/-- Supporting differentiability of the finite Euler approximations for display 1.4 on p. 337. -/
theorem gammaSeq_differentiableAt {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.GammaSeq z n) s := by
  have hshift (j : ℕ) : s+(j : ℂ) ≠ 0 := by
    intro he
    have hr := congrArg Complex.re he
    simp at hr
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ)^z) s :=
    differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast hn))
  have hprod : DifferentiableAt ℂ (fun z : ℂ =>
      ∏ j ∈ Finset.range (n+1), (z+(j : ℂ))) s := by fun_prop
  have hne : (∏ j ∈ Finset.range (n+1), (s+(j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj => hshift j
  exact (hpow.mul_const (n.factorial : ℂ)).div hprod hne

/-- Supporting bound for the uniform Euler limit needed in display 1.4 on p. 337. -/
theorem gammaSeq_norm_le {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : n ≠ 0) :
    ‖Complex.GammaSeq s n‖ ≤ Real.Gamma s.re := by
  let f : ℝ → ℂ := Set.indicator (Ioc 0 (n : ℝ)) fun x : ℝ =>
    ((1-x/n)^n : ℝ) * (x : ℂ)^(s-1)
  let g : ℝ → ℝ := fun x => Real.exp (-x) * x^(s.re-1)
  have hf : Integrable f (volume.restrict (Ioi 0)) := by
    dsimp only [f]
    rw [integrable_indicator_iff (measurableSet_Ioc : MeasurableSet (Ioc (_ : ℝ) _)),
      IntegrableOn, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      ← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
        (by positivity : (0 : ℝ) ≤ n)]
    apply IntervalIntegrable.continuousOn_mul
    · refine intervalIntegral.intervalIntegrable_cpow' ?_
      rwa [Complex.sub_re, Complex.one_re, ← zero_sub, sub_lt_sub_iff_right]
    · fun_prop
  have hg : Integrable g (volume.restrict (Ioi 0)) := Real.GammaIntegral_convergent hs
  have hb : ∀ x ∈ Ioi (0 : ℝ), ‖f x‖ ≤ g x := by
    intro x hx
    dsimp only [f, g]
    rcases lt_or_ge (n : ℝ) x with hxn | hxn
    · rw [indicator_of_notMem (notMem_Ioc_of_gt hxn), norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨hx,hxn⟩), norm_mul,
        Complex.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr
          (div_le_one_of_le₀ hxn (by positivity))) _),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hxn)
        (Real.rpow_nonneg hx.le _)
  have he : Complex.GammaSeq s n = ∫ x in Ioi (0 : ℝ), f x := by
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn]
    dsimp only [f]
    rw [MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  rw [he]
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), ‖f x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (0 : ℝ), g x := by
      apply integral_mono_ae hf.norm hg
      exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hb)
    _ = Real.Gamma s.re := (Real.Gamma_eq_integral hs).symm

/-- Supporting equicontinuity of the Euler approximations for display 1.4 on p. 337. -/
theorem gammaSeq_equicontinuousAt {s : ℂ} (hs : 0 < s.re) :
    EquicontinuousAt (fun n : ℕ => fun z : ℂ => Complex.GammaSeq z n) s := by
  have hzero (z : ℂ) : Complex.GammaSeq z 0 = 0 := by
    by_cases hz : z = 0 <;> simp [Complex.GammaSeq, hz, Complex.zero_cpow]
  have hdiff (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
      DifferentiableAt ℂ (fun w : ℂ => Complex.GammaSeq w n) z := by
    by_cases hn : n = 0
    · subst n
      have he : (fun w : ℂ => Complex.GammaSeq w 0) = fun _ => 0 := funext hzero
      rw [he]
      fun_prop
    · exact gammaSeq_differentiableAt hz hn
  let M := Real.Gamma s.re + 1
  have hM : 0 < M := by
    dsimp [M]
    linarith [Real.Gamma_pos_of_pos hs]
  have hgc : ContinuousAt (fun z : ℂ => Real.Gamma z.re) s :=
    (Real.differentiableOn_Gamma_Ioi.differentiableAt
      (isOpen_Ioi.mem_nhds hs)).continuousAt.comp Complex.continuous_re.continuousAt
  have hbounded : ∀ᶠ z : ℂ in nhds s, 0 < z.re ∧ Real.Gamma z.re < M := by
    have hg := hgc.tendsto.eventually
      (eventually_lt_nhds (show Real.Gamma s.re < M by dsimp [M]; linarith))
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hs, hg] with z hz hgz
    exact ⟨hz, hgz⟩
  obtain ⟨R, hR, hRB⟩ := Metric.mem_nhds_iff.mp hbounded
  let r := R/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hlocal {z : ℂ} (hz : z ∈ closedBall s (3*r)) :
      0 < z.re ∧ Real.Gamma z.re ≤ M := by
    have hzR : z ∈ ball s R := by
      rw [mem_ball]
      exact lt_of_le_of_lt (mem_closedBall.mp hz) (by dsimp [r]; linarith)
    have hh := hRB hzR
    exact ⟨hh.1, hh.2.le⟩
  have hnorm (n : ℕ) {z : ℂ} (hz : z ∈ closedBall s (3*r)) :
      ‖Complex.GammaSeq z n‖ ≤ M := by
    by_cases hn : n = 0
    · subst n
      rw [hzero, norm_zero]
      exact hM.le
    · exact (gammaSeq_norm_le (hlocal hz).1 hn).trans (hlocal hz).2
  have hder (n : ℕ) {z : ℂ} (hz : z ∈ closedBall s r) :
      ‖deriv (fun w : ℂ => Complex.GammaSeq w n) z‖ ≤ M/r := by
    have hbig {w : ℂ} (hw : w ∈ closedBall z r) : w ∈ closedBall s (3*r) := by
      calc
        dist w s ≤ dist w z + dist z s := dist_triangle _ _ _
        _ ≤ r+r := add_le_add hw hz
        _ ≤ 3*r := by linarith
    have hsub : closedBall z r ⊆ {w : ℂ | 0 < w.re} := fun w hw => (hlocal (hbig hw)).1
    rw [← Complex.cderiv_eq_deriv (Complex.isOpen_re_gt 0)
      (fun w hw => (hdiff n w hw).differentiableWithinAt) hr hsub]
    apply Complex.norm_cderiv_le hr
    intro w hw
    exact hnorm n (hbig (mem_closedBall.mpr (mem_sphere.mp hw).le))
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hC : 0 ≤ M/r := by positivity
  have hCp : 0 < M/r+1 := by positivity
  refine ⟨min r (ε/(M/r+1)), lt_min hr (div_pos hε hCp), ?_⟩
  intro y hy n
  have hyr : y ∈ closedBall s r := (lt_of_lt_of_le hy (min_le_left _ _)).le
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun w : ℂ => Complex.GammaSeq w n)
    (fun z hz => hdiff n z (hlocal ((closedBall_subset_closedBall (by linarith)) hz)).1)
    (fun z hz => hder n hz) (convex_closedBall s r)
    (mem_closedBall_self hr.le) hyr
  have hsmall := lt_of_lt_of_le hy (min_le_right r (ε/(M/r+1)))
  rw [lt_div_iff₀ hCp] at hsmall
  have hp : M/r * dist y s < ε := by nlinarith [dist_nonneg (x := y) (y := s)]
  rw [dist_eq_norm, norm_sub_rev]
  exact hh.trans_lt (by simpa only [dist_eq_norm] using hp)

/-- LEAF. Page 337, display 1.4, a supporting uniform Euler limit for the Gamma factor.
The pointwise Euler limit is upgraded by local Gamma bounds, Cauchy estimates,
equicontinuity and compactness. This supplies the Gamma derivative limit without a cited input. -/
theorem gammaSeq_locally_uniform :
    TendstoLocallyUniformlyOn (fun n : ℕ => fun s : ℂ => Complex.GammaSeq s n)
      Complex.Gamma atTop {s : ℂ | 0 < s.re} := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact (Complex.isOpen_re_gt 0)).mpr
  intro K hKS hK
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : Equicontinuous (fun n : ℕ => fun z : K => Complex.GammaSeq z n) := by
    apply (equicontinuous_restrict_iff (fun n : ℕ => fun z : ℂ => Complex.GammaSeq z n)).mpr
    intro z hz
    exact (gammaSeq_equicontinuousAt (hKS hz)).equicontinuousWithinAt K
  have hp : Tendsto (fun n : ℕ => fun z : K => Complex.GammaSeq z n) atTop
      (nhds (fun z : K => Complex.Gamma z)) :=
    tendsto_pi_nhds.mpr fun z => Complex.GammaSeq_tendsto_Gamma z
  have hu := (he.tendsto_uniformFun_iff_pi atTop (fun z : K => Complex.Gamma z)).mpr hp
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact UniformFun.tendsto_iff_tendstoUniformly.mp hu

/-- The derivative limit for display 1.4 on p. 337.
The local uniform Euler limit is proved. No cited input remains. -/
theorem gammaSeq_logDeriv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => logDeriv (fun z : ℂ => Complex.GammaSeq z n) s)
      atTop (nhds (Complex.digamma s)) := by
  apply Complex.logDeriv_tendsto (Complex.isOpen_re_gt 0) hs gammaSeq_locally_uniform
  · filter_upwards [eventually_ne_atTop 0] with n hn
    intro z hz
    exact (gammaSeq_differentiableAt hz hn).differentiableWithinAt
  · exact Complex.Gamma_ne_zero_of_re_pos hs

/-- The gamma reciprocal identity needed in display 1.4 on p. 337.
The local uniform Euler limit is proved. No cited input remains. Its finite formula and sum limit are proved. -/
theorem digamma_real_series_of_summable {σ T : ℝ} (hσ : 0 < σ)
    (hs : Summable (fun k : ℕ =>
      (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re)) :
    (1/2 : ℝ) * (Complex.digamma (((σ : ℂ)+T*I)/2)).re =
      -Real.eulerMascheroniConstant/2 - (1/((σ : ℂ)+T*I)).re +
        ∑' k : ℕ,
          (1/(2*((k+1 : ℕ) : ℂ)) - 1/((σ : ℂ)+T*I+2*(k+1 : ℕ))).re := by
  have ha := ((Complex.continuous_re.tendsto _).comp
    (gammaSeq_logDeriv_tendsto (s := ((σ : ℂ)+T*I)/2)
      (by simpa using (show 0 < σ/2 by linarith)))).const_mul (1/2 : ℝ)
  exact tendsto_nhds_unique ha (gammaSeq_real_logDeriv_limit hσ hs)

end LeanLab.Zinoviev1997.Decomp394b

namespace LeanLab.Zinoviev1997.State1546
open Complex MeasureTheory

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- Finite certificate for display 1.7, p. 338, through n = 200. -/
theorem vonMangoldt_initial_bound : ∑ n ∈ Finset.range 201, ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 < 0.578 := by
  have h2 : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  have h3 : Real.log 3 < 1.099 := by linarith [Real.log_three_lt_d9]
  have h5 : Real.log 5 < 1.610 := by linarith [Real.log_five_lt_d9]
  have h7 : Real.log (7 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    norm_num [Finset.sum_range_succ] at h
    linarith
  have h11 : Real.log (11 : ℝ) ≤ 4 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 11) (by norm_num : (11 : ℝ) ≤ 2^4)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h13 : Real.log (13 : ℝ) ≤ 4 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 13) (by norm_num : (13 : ℝ) ≤ 2^4)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h17 : Real.log (17 : ℝ) ≤ 5 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 17) (by norm_num : (17 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h19 : Real.log (19 : ℝ) ≤ 5 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 19) (by norm_num : (19 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h23 : Real.log (23 : ℝ) ≤ 5 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 23) (by norm_num : (23 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h29 : Real.log (29 : ℝ) ≤ 5 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 29) (by norm_num : (29 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h31 : Real.log (31 : ℝ) ≤ 5 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 31) (by norm_num : (31 : ℝ) ≤ 2^5)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h37 : Real.log (37 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 37) (by norm_num : (37 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h41 : Real.log (41 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 41) (by norm_num : (41 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h43 : Real.log (43 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 43) (by norm_num : (43 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h47 : Real.log (47 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 47) (by norm_num : (47 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h53 : Real.log (53 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 53) (by norm_num : (53 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h59 : Real.log (59 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 59) (by norm_num : (59 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h61 : Real.log (61 : ℝ) ≤ 6 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 61) (by norm_num : (61 : ℝ) ≤ 2^6)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h67 : Real.log (67 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 67) (by norm_num : (67 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h71 : Real.log (71 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 71) (by norm_num : (71 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h73 : Real.log (73 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 73) (by norm_num : (73 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h79 : Real.log (79 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 79) (by norm_num : (79 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h83 : Real.log (83 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 83) (by norm_num : (83 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h89 : Real.log (89 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 89) (by norm_num : (89 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h97 : Real.log (97 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 97) (by norm_num : (97 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h101 : Real.log (101 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 101) (by norm_num : (101 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h103 : Real.log (103 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 103) (by norm_num : (103 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h107 : Real.log (107 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 107) (by norm_num : (107 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h109 : Real.log (109 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 109) (by norm_num : (109 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h113 : Real.log (113 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 113) (by norm_num : (113 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h127 : Real.log (127 : ℝ) ≤ 7 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 127) (by norm_num : (127 : ℝ) ≤ 2^7)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h131 : Real.log (131 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 131) (by norm_num : (131 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h137 : Real.log (137 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 137) (by norm_num : (137 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h139 : Real.log (139 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 139) (by norm_num : (139 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h149 : Real.log (149 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 149) (by norm_num : (149 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h151 : Real.log (151 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 151) (by norm_num : (151 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h157 : Real.log (157 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 157) (by norm_num : (157 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h163 : Real.log (163 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 163) (by norm_num : (163 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h167 : Real.log (167 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 167) (by norm_num : (167 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h173 : Real.log (173 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 173) (by norm_num : (173 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h179 : Real.log (179 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 179) (by norm_num : (179 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h181 : Real.log (181 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 181) (by norm_num : (181 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h191 : Real.log (191 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 191) (by norm_num : (191 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h193 : Real.log (193 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 193) (by norm_num : (193 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h197 : Real.log (197 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 197) (by norm_num : (197 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have h199 : Real.log (199 : ℝ) ≤ 8 * (0.694 : ℝ) := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 199) (by norm_num : (199 : ℝ) ≤ 2^8)
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [ArithmeticFunction.vonMangoldt_apply,
    isPrimePow_iff_card_primeFactors_eq_one, Nat.primeFactors]
  linarith

/-- Integral tail supporting display 1.7, p. 338. -/
theorem log_sq_tail_bound (M : ℕ) (hM : 200 ≤ M) :
    ∑ n ∈ Finset.Icc 201 M, Real.log n / (n : ℝ)^2 ≤ 0.0315 := by
  have hm : (200 : ℝ) ≤ M := by exact_mod_cast hM
  have ha : AntitoneOn (fun u : ℝ => Real.log u / u^2) (Set.Icc 200 M) := by
    intro a ha b hb hab
    have ha0 : 0 < a := by linarith [ha.1]
    have hb0 : 0 < b := by linarith [hb.1]
    have hl := Real.log_div_self_antitoneOn
      (show Real.exp 1 ≤ a by linarith [ha.1, Real.exp_one_lt_d9])
      (show Real.exp 1 ≤ b by linarith [hb.1, Real.exp_one_lt_d9]) hab
    have hinv := one_div_le_one_div_of_le ha0 hab
    have hp := mul_le_mul hl hinv (by positivity : 0 ≤ 1 / b)
      (div_nonneg (Real.log_nonneg (by linarith [ha.1])) ha0.le)
    convert hp using 1 <;> field_simp <;> ring
  have hi := ha.sum_le_integral_Ico hM
  have he : (∑ n ∈ Finset.Icc 201 M, Real.log n / (n : ℝ)^2) =
      ∑ n ∈ Finset.Ico 200 M, Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)^2 := by
    simpa only [Nat.reduceAdd, Finset.Ico_add_one_right_eq_Icc, Nat.cast_add, Nat.cast_one] using
      (Finset.sum_Ico_add' (fun n : ℕ => Real.log n / (n : ℝ)^2) 200 M 1).symm
  simp only [Nat.cast_add, Nat.cast_one] at hi
  rw [← he] at hi
  norm_num only [Nat.cast_ofNat] at hi
  have hpos : ∀ u ∈ Set.uIcc (200 : ℝ) M, 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le hm] at hu
    linarith [hu.1]
  have hc : ContinuousOn (fun u : ℝ => Real.log u / u^2) (Set.uIcc 200 M) :=
    (continuousOn_id.log (fun u hu => (hpos u hu).ne')).div (continuousOn_id.pow 2)
      (fun u hu => pow_ne_zero 2 (hpos u hu).ne')
  have hd : ∀ u ∈ Set.uIcc (200 : ℝ) M,
      HasDerivAt (fun u : ℝ => -(Real.log u + 1) / u) (Real.log u / u^2) u := by
    intro u hu
    convert (((Real.hasDerivAt_log (hpos u hu).ne').add_const 1).neg.div (hasDerivAt_id u) (hpos u hu).ne') using 1
    · rfl
    · dsimp
      field_simp [(hpos u hu).ne']
      <;> ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [hint] at hi
  have h200 : Real.log (200 : ℝ) < 5.3 := by
    have he : Real.log (200 : ℝ) = 3 * Real.log 2 + 2 * Real.log 5 := by
      rw [show (200 : ℝ) = 2^3 * 5^2 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
      norm_num
    rw [he]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hnn : 0 ≤ (Real.log M + 1) / (M : ℝ) := by
    apply div_nonneg
    · linarith [Real.log_natCast_nonneg M]
    · positivity
  simp only [neg_div] at hi
  linarith


/-- LEAF. Unit U-1546. Display (1.7), p. 338: `Σ_{n ≥ 1} Λ(n) n⁻² < 0.61`, every partial sum.
The true value is `-ζ'(2)/ζ(2) = 0.5699...`. -/
theorem vonMangoldt_sq_sum (M : ℕ) :
    ∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 < 0.61 := by
  by_cases hm : M ≤ 201
  · have hh : ∑ n ∈ Finset.range M, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 ≤
        ∑ n ∈ Finset.range 201, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      intro n _ _
      exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
    linarith [vonMangoldt_initial_bound]
  · have hm' : 201 ≤ M := by omega
    rw [← Finset.sum_range_add_sum_Ico (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ)^2) hm']
    have he : Finset.Ico 201 M = Finset.Icc 201 (M-1) := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    have htail : ∑ n ∈ Finset.Ico 201 M, ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 ≤ 0.0315 := by
      calc
        _ ≤ ∑ n ∈ Finset.Ico 201 M, Real.log n / (n : ℝ)^2 := by
          apply Finset.sum_le_sum
          intro n _
          exact div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (sq_nonneg _)
        _ = ∑ n ∈ Finset.Icc 201 (M-1), Real.log n / (n : ℝ)^2 := by rw [he]
        _ ≤ _ := log_sq_tail_bound (M-1) (by omega)
    linarith [vonMangoldt_initial_bound]

/-- Display 1.7, p. 338, with the analytic L-function logarithmic derivative.
This bound uses no GRH and no primitivity assumption. -/
theorem log_derivative_norm_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (T : ℝ) :
    ‖deriv (DirichletCharacter.LFunction χ) ((2 : ℂ) + T*I) /
      DirichletCharacter.LFunction χ ((2 : ℂ) + T*I)‖ ≤ 0.61 := by
  have hbound := vonMangoldt_sq_sum
  let s : ℂ := 2 + T*I
  have hs : 1 < s.re := by simp [s]
  have hnonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 :=
    fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  have hsum : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ)^2) :=
    summable_of_sum_range_le hnonneg (fun M => (hbound M).le)
  have htsum : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 ≤ 0.61 :=
    Real.tsum_le_of_sum_range_le hnonneg (fun M => (hbound M).le)
  have ht : ∀ n : ℕ, ‖LSeries.term ((fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖ ≤
      ArithmeticFunction.vonMangoldt n / (n : ℝ)^2 := by
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn]
      simp only [Pi.mul_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have he : (n : ℝ)^s.re = (n : ℝ)^2 := by simp [s]
      rw [he]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one n)
        ArithmeticFunction.vonMangoldt_nonneg
  have hnormsum : Summable (fun n : ℕ => ‖LSeries.term ((fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) s n‖) :=
    hsum.of_nonneg_of_le (fun n => norm_nonneg _) ht
  have hn : ‖LSeries ((fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ))) s‖ ≤ 0.61 :=
    (norm_tsum_le_tsum_norm hnormsum).trans
      ((Summable.tsum_le_tsum ht hnormsum hsum).trans htsum)
  have he := χ.LSeries_twist_vonMangoldt_eq hs
  change LSeries (fun n : ℕ => χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) s = _ at he
  rw [he, neg_div, norm_neg] at hn
  change ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ 0.61
  rwa [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]

end LeanLab.Zinoviev1997.State1546
