import LeanLab.RamareSaouter2003.Decomp419bAuxA_r8m4

/-! Private helper module for Decomp359g: the off-ordinate count identity. -/

namespace LeanLab.RamareSaouter2003.HelpersStage2

open Complex Set Filter Topology MeasureTheory Real
open scoped Topology ComplexConjugate Interval

open LeanLab.RamareSaouter2003.HelpersBacklund_r8m4
open LeanLab.RamareSaouter2003.HelpersArg359g
open LeanLab.RamareSaouter2003.HelpersCount359g
open LeanLab.RamareSaouter2003.L1Zeta

private theorem mem_slitPlane_of_pos_re_r8m4 {z : ℂ} (hz : 0 < z.re) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact Or.inl hz

private theorem mem_slitPlane_of_pos_im_r8m4 {z : ℂ} (hz : 0 < z.im) :
    z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  exact Or.inr hz.ne'

private lemma hasDerivAt_vertical_r8m4 (x c t : ℝ) :
    HasDerivAt (fun u : ℝ => ((x + c : ℝ) : ℂ) + (u : ℂ) * I) I t := by
  have hC : HasDerivAt (fun u : ℂ => ((x + c : ℝ) : ℂ) + u * I) I (t : ℂ) := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (((x + c : ℝ) : ℂ))
  simpa using hC.comp_ofReal

private lemma hasDerivAt_horizontal_r8m4 (c T σ : ℝ) :
    HasDerivAt (fun u : ℝ => (u : ℂ) + (c : ℂ) + (T : ℂ) * I) 1 σ := by
  have hC : HasDerivAt (fun u : ℂ => u + (c : ℂ) + (T : ℂ) * I) 1 (σ : ℂ) := by
    have h1 : HasDerivAt (fun u : ℂ => u + ((c : ℂ) + (T : ℂ) * I)) 1 (σ : ℂ) := by
      simpa using (hasDerivAt_id (σ : ℂ)).add_const ((c : ℂ) + (T : ℂ) * I)
    simpa [add_assoc] using h1
  simpa using hC.comp_ofReal

private theorem shift_path_arg_r8m4 (c T : ℝ) (hT : 0 < T) (hc : 0 < 5 / 4 + c) :
    ((∫ t in (0 : ℝ)..T,
        (1 / ((((5 / 4 : ℝ) : ℂ) + (c : ℂ)) + (t : ℂ) * I)) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4),
        (1 / ((σ : ℂ) + (c : ℂ) + (T : ℂ) * I))).im =
      Complex.arg (((1 / 2 + c : ℝ) : ℂ) + (T : ℂ) * I) := by
  let V : ℝ → ℂ := fun t => (((5 / 4 : ℝ) : ℂ) + (c : ℂ)) + (t : ℂ) * I
  let H : ℝ → ℂ := fun σ => (σ : ℂ) + (c : ℂ) + (T : ℂ) * I
  have hVeq : V = fun t : ℝ => ((5 / 4 + c : ℝ) : ℂ) + (t : ℂ) * I := by
    funext t; simp [V]
  have hHeq : H = fun σ : ℝ => (σ : ℂ) + (c : ℂ) + (T : ℂ) * I := rfl
  have hVmem : ∀ t ∈ Icc (0 : ℝ) T, V t ∈ slitPlane := by
    intro t ht
    have hre : 0 < (V t).re := by
      rw [hVeq]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
      linarith [ht.1]
    exact mem_slitPlane_of_pos_re_r8m4 hre
  have hHmem : ∀ σ ∈ Icc (1 / 2 : ℝ) (5 / 4), H σ ∈ slitPlane := by
    intro σ hσ
    have him : 0 < (H σ).im := by
      simp only [H, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add]
      linarith [hT]
    exact mem_slitPlane_of_pos_im_r8m4 him
  have hVcont : ContinuousOn (fun t : ℝ => Complex.log (V t)) (Icc (0 : ℝ) T) := by
    intro t ht
    have hd : HasDerivAt V I t := by
      rw [hVeq]
      simpa using hasDerivAt_vertical_r8m4 (5 / 4) c t
    have hcl := hd.clog_real (hVmem t ht)
    exact hcl.continuousAt.continuousWithinAt
  have hHcont : ContinuousOn (fun σ : ℝ => Complex.log (H σ)) (Icc (1 / 2 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hd : HasDerivAt H 1 σ := by
      rw [hHeq]
      simpa using hasDerivAt_horizontal_r8m4 c T σ
    have hcl := hd.clog_real (hHmem σ hσ)
    exact hcl.continuousAt.continuousWithinAt
  have hVint : IntervalIntegrable (fun t : ℝ => (1 / V t) * I) volume 0 T := by
    have hcint : ContinuousOn (fun t : ℝ => (1 / V t) * I) (Icc (0 : ℝ) T) := by
      refine ContinuousOn.mul ?_ continuousOn_const
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · intro t ht
        have hd : HasDerivAt V I t := by
          rw [hVeq]
          simpa using hasDerivAt_vertical_r8m4 (5 / 4) c t
        exact hd.continuousAt.continuousWithinAt
      · intro t ht hz
        exact slitPlane_ne_zero (hVmem t ht) hz
    have hcint' : ContinuousOn (fun t : ℝ => (1 / V t) * I) (Set.uIcc (0 : ℝ) T) := by
      rwa [Set.uIcc_of_le (le_of_lt hT)]
    exact hcint'.intervalIntegrable
  have hHint : IntervalIntegrable (fun σ : ℝ => 1 / H σ) volume (1 / 2) (5 / 4) := by
    have hcint : ContinuousOn (fun σ : ℝ => 1 / H σ) (Icc (1 / 2 : ℝ) (5 / 4)) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · intro σ hσ
        have hd : HasDerivAt H 1 σ := by
          rw [hHeq]
          simpa using hasDerivAt_horizontal_r8m4 c T σ
        exact hd.continuousAt.continuousWithinAt
      · intro σ hσ hz
        exact slitPlane_ne_zero (hHmem σ hσ) hz
    have hcint' : ContinuousOn (fun σ : ℝ => 1 / H σ) (Set.uIcc (1 / 2 : ℝ) (5 / 4)) := by
      rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)]
    exact hcint'.intervalIntegrable
  have hV_eq : (∫ t in (0 : ℝ)..T, (1 / V t) * I) =
      Complex.log (V T) - Complex.log (V 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hT) hVcont ?_ hVint
    intro t ht
    have hVt := hVmem t ⟨ht.1.le, ht.2.le⟩
    have hd : HasDerivAt V I t := by
      rw [hVeq]
      simpa using hasDerivAt_vertical_r8m4 (5 / 4) c t
    have hcl := hd.clog_real hVt
    convert hcl using 1
    ring
  have hH_eq : (∫ σ in (1 / 2 : ℝ)..(5 / 4), 1 / H σ) =
      Complex.log (H (5 / 4)) - Complex.log (H (1 / 2)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)
      hHcont ?_ hHint
    intro σ hσ
    have hHσ := hHmem σ ⟨hσ.1.le, hσ.2.le⟩
    have hd : HasDerivAt H 1 σ := by
      rw [hHeq]
      simpa using hasDerivAt_horizontal_r8m4 c T σ
    exact hd.clog_real hHσ
  have hVT_eq_H : V T = H (5 / 4) := by
    simp [V, H]
  have hV0 : V 0 = (((5 / 4 + c : ℝ)) : ℂ) := by
    simp [V]
  have hV0pos : (0 : ℝ) < 5 / 4 + c := hc
  have hHhalf : H (1 / 2) = (((1 / 2 + c : ℝ) : ℂ) + (T : ℂ) * I) := by
    simp [H]
  have hV0posC : 0 < (V 0).re := by
    rw [hV0]; simp [hV0pos]
  have hargV0 : Complex.arg (V 0) = 0 := by
    rw [hV0]
    have : (0 : ℝ) < 5 / 4 + c := hc
    exact Complex.arg_ofReal_of_nonneg this.le
  have him : ((∫ t in (0 : ℝ)..T,
        (1 / ((((5 / 4 : ℝ) : ℂ) + (c : ℂ)) + (t : ℂ) * I)) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4),
        (1 / ((σ : ℂ) + (c : ℂ) + (T : ℂ) * I))).im =
      (Complex.log (V T) - Complex.log (V 0) - (Complex.log (H (5 / 4)) - Complex.log (H (1 / 2)))).im := by
    change ((∫ t in (0 : ℝ)..T, (1 / V t) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), 1 / H σ).im = _
    rw [hV_eq, hH_eq]
  rw [him]
  have hcanc : Complex.log (V T) - Complex.log (V 0) -
      (Complex.log (H (5 / 4)) - Complex.log (H (1 / 2))) =
      Complex.log (H (1 / 2)) - Complex.log (V 0) := by
    rw [← hVT_eq_H]
    ring
  rw [hcanc, hV0, hHhalf]
  simp only [Complex.sub_im, Complex.log_im]
  rw [show Complex.arg (((5 / 4 + c : ℝ) : ℂ)) = 0 from
    Complex.arg_ofReal_of_nonneg (le_of_lt hc)]
  ring


private theorem integral_im_on_r8m4 {F : ℝ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).im = (∫ y in a..b, F y).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private theorem integral_re_on_r8m4 {F : ℝ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).re = (∫ y in a..b, F y).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private theorem logDeriv_GammaR_r8m4 {s : ℂ} (hs : 0 < (s / 2).re) :
    logDeriv Complex.Gammaℝ s =
      -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpiC : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) := by
    rw [← Complex.ofReal_log (le_of_lt Real.pi_pos)]
  have hcpow_ne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    rw [Complex.cpow_ne_zero_iff]; exact Or.inl hpi
  have h1 : HasDerivAt (fun u : ℂ => -u / 2) (-1 / 2 : ℂ) s := by
    simpa using ((hasDerivAt_id s).neg : HasDerivAt (fun u : ℂ => -u) (-1) s).div_const (2 : ℂ)
  have hd1 : DifferentiableAt ℂ (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s :=
    (h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)).differentiableAt
  have hA : logDeriv (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) s
      = -(Real.log Real.pi : ℂ) / 2 := by
    have hd := h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl hpi)
    rw [logDeriv_apply, hd.deriv, hpiC]
    field_simp
  have hg : DifferentiableAt ℂ (fun u : ℂ => u / 2) s := by
    have := (hasDerivAt_id s).div_const (2 : ℂ)
    exact this.differentiableAt
  have hd2 : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
    refine Complex.differentiableAt_Gamma _ (fun m h => ?_)
    have hr : (s / 2).re = -(m : ℝ) := by
      have := congrArg Complex.re h
      simpa using this
    rw [hr] at hs
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hdg : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s := hd2.comp s hg
  have hB : logDeriv (fun u : ℂ => Complex.Gamma (u / 2)) s
      = Complex.digamma (s / 2) / 2 := by
    have hcomp := logDeriv_comp (f := Complex.Gamma) (g := fun u : ℂ => u / 2) hd2 hg
    simp only [Function.comp_def] at hcomp
    have hderiv : deriv (fun u : ℂ => u / 2) s = 1 / 2 :=
      ((hasDerivAt_id s).div_const (2 : ℂ)).deriv
    rw [hcomp, hderiv, Complex.digamma_def]
    ring
  have hne2 : (fun u : ℂ => Complex.Gamma (u / 2)) s ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos hs
  have hprod : Complex.Gammaℝ
      = (fun u : ℂ => (Real.pi : ℂ) ^ (-u / 2)) * (fun u : ℂ => Complex.Gamma (u / 2)) := by
    funext u
    exact Complex.Gammaℝ_def u
  rw [hprod, logDeriv_mul s hcpow_ne hne2 hd1 hdg, hA, hB]

private theorem xi_eq_prod_r8m4 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
      = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s / 2 := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hcomp : (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 =
      s * (s - 1) * completedRiemannZeta s / 2 := by
    rw [completedRiemannZeta_eq]
    have h10 : (1 - s) ≠ 0 := sub_ne_zero.mpr h1.symm
    field_simp
    ring
  rw [hcomp, riemannZeta_def_of_ne_zero h0]
  field_simp

private theorem differentiableAt_GammaR_r8m4 {s : ℂ} (hs : Complex.Gammaℝ s ≠ 0) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hinv : DifferentiableAt ℂ (fun z => (Complex.Gammaℝ z)⁻¹) s :=
    Complex.differentiable_Gammaℝ_inv.differentiableAt
  have h := hinv.inv (inv_ne_zero hs)
  have h' : (fun z => (Complex.Gammaℝ z)⁻¹)⁻¹ = Complex.Gammaℝ := by
    funext z; exact inv_inv _
  rwa [h'] at h

private theorem logDeriv_xi_split_r8m4 {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (hz : riemannZeta s ≠ 0) :
    logDeriv (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2) s
      = 1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2
        + Complex.digamma (s / 2) / 2 + logDeriv riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have h1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hΓ : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs
  have hne1 : s * (s - 1) ≠ 0 := mul_ne_zero h0 h1'
  have hne2 : s * (s - 1) * Complex.Gammaℝ s ≠ 0 := mul_ne_zero hne1 hΓ
  have hne3 : s * (s - 1) * Complex.Gammaℝ s * riemannZeta s ≠ 0 := mul_ne_zero hne2 hz
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z) s := differentiableAt_id
  have hd2 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hdΓ : DifferentiableAt ℂ Complex.Gammaℝ s := differentiableAt_GammaR_r8m4 hΓ
  have hdζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta h1
  have h2re : (s / 2).re = s.re / 2 := by simp [Complex.div_re]
  have hev : (fun z => (z * (z - 1) * completedRiemannZeta₀ z + 1) / 2)
      =ᶠ[𝓝 s] (fun z => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) := by
    have hopen : {z : ℂ | 0 < z.re} ∈ 𝓝 s :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1, hopen] with z hz0 hz1 hzr
    exact xi_eq_prod_r8m4 hzr hz1
  rw [(logDeriv_congr_nhds hev).self_of_nhds]
  have e1 : logDeriv (fun z : ℂ => z * (z - 1)) s = 1 / s + 1 / (s - 1) := by
    rw [show (fun z : ℂ => z * (z - 1)) = (fun z : ℂ => z) * (fun z : ℂ => z - 1) from rfl,
      logDeriv_mul s h0 h1' hd1 hd2]
    congr 1
    · rw [logDeriv_apply]; simp
    · rw [logDeriv_apply]; simp
  have e2 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) s
      = (1 / s + 1 / (s - 1))
        + (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2) := by
    have h := logDeriv_mul (f := fun z : ℂ => z * (z - 1)) (g := Complex.Gammaℝ) s hne1 hΓ
      (hd1.mul hd2) hdΓ
    rw [e1, logDeriv_GammaR_r8m4 (by rw [h2re]; linarith)] at h
    rw [show ((fun z : ℂ => z * (z - 1)) * Complex.Gammaℝ)
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) from rfl] at h
    exact h
  have e3 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) s
      = (1 / s + 1 / (s - 1) + (-(Real.log Real.pi : ℂ) / 2 + Complex.digamma (s / 2) / 2))
        + logDeriv riemannZeta s := by
    have h := logDeriv_mul (f := fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) (g := riemannZeta) s
      hne2 hz ((hd1.mul hd2).mul hdΓ) hdζ
    rw [e2] at h
    rw [show ((fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z) * riemannZeta)
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) from rfl] at h
    exact h
  have e4 : logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) s
      = logDeriv (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) s := by
    have h := logDeriv_div (f := fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z)
      (g := fun _ : ℂ => (2 : ℂ)) s hne3 (by norm_num)
      (((hd1.mul hd2).mul hdΓ).mul hdζ) (differentiableAt_const (c := (2 : ℂ)))
    simp only [logDeriv_const, Pi.zero_apply, sub_zero] at h
    rw [show ((fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z) / (fun _ : ℂ => (2 : ℂ)))
      = (fun z : ℂ => z * (z - 1) * Complex.Gammaℝ z * riemannZeta z / 2) from rfl] at h
    exact h
  rw [e4, e3]
  ring

private theorem deriv_conj_conj'_r8m4 (f : ℂ → ℂ) (p : ℂ) :
    deriv (fun z : ℂ => conj (f (conj z))) (conj p) = conj (deriv f p) := by
  trans deriv (conj ∘ f ∘ conj) (conj p)
  · rfl
  simp

private theorem digamma_ofReal_im_r8m4 {x : ℝ} (hx : 0 < x) :
    (Complex.digamma (x : ℂ)).im = 0 := by
  have hG : (Complex.Gamma (x : ℂ)).im = 0 := by
    rw [Complex.Gamma_ofReal]; simp
  have hfun : (fun z : ℂ => conj (Complex.Gamma (conj z))) = Complex.Gamma := by
    funext z; rw [Complex.Gamma_conj, Complex.conj_conj]
  have hd : deriv (fun z : ℂ => conj (Complex.Gamma (conj z))) (x : ℂ)
      = conj (deriv Complex.Gamma (x : ℂ)) := by
    have h := deriv_conj_conj'_r8m4 Complex.Gamma (x : ℂ)
    have hxconj : (starRingEnd ℂ) ((x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by simp
    simpa only [hxconj] using h
  rw [hfun] at hd
  have hderiv_im : (deriv Complex.Gamma (x : ℂ)).im = 0 := by
    have h := congrArg Complex.im hd
    simp only [Complex.conj_im] at h
    linarith
  rw [Complex.digamma_def, logDeriv_apply, Complex.div_im, hderiv_im, hG]
  simp

private theorem differentiableOn_digamma_r8m4 :
    DifferentiableOn ℂ Complex.digamma {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun m h => by
      have hz' : 0 < z.re := hz
      have hr : z.re = -(m : ℝ) := by have := congrArg Complex.re h; simpa using this
      rw [hr] at hz'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.re} := hd.analyticOnNhd hU
  have hfun : Complex.digamma = deriv Complex.Gamma / Complex.Gamma := by
    funext x; rw [Complex.digamma_def, logDeriv_apply, Pi.div_apply]
  rw [hfun]
  exact (ha.deriv.div ha (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)).differentiableOn

theorem continuousOn_digamma_r8m4 :
    ContinuousOn Complex.digamma {z : ℂ | 0 < z.re} :=
  differentiableOn_digamma_r8m4.continuousOn

private theorem gamma_half_path_im_r8m4 (T : ℝ) (hT : 0 < T) :
    ((∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℂ) * Complex.digamma (((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / 2))) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4),
        ((1 / 2 : ℂ) * Complex.digamma ((((σ : ℂ) + (T : ℂ) * I) / 2)))).im =
    ∫ y in (0 : ℝ)..(T / 2), (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re := by
  let g : ℝ → ℂ := fun y => Complex.digamma (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I)
  let gL : ℝ → ℂ := fun y => Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
  let gH : ℝ → ℂ := fun x => Complex.digamma ((x : ℂ) + ((T / 2 : ℝ) : ℂ) * I)
  have hVsub : (∫ t in (0 : ℝ)..T,
        ((1 / 2 : ℂ) * Complex.digamma (((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / 2))) * I)
      = I * ∫ y in (0 : ℝ)..(T / 2), g y := by
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        ((1 / 2 : ℂ) * Complex.digamma (((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / 2))) * I
          = (I / 2 : ℂ) * g (t / 2) := by
      intro t _
      have harg : ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) / 2) =
          (((5 / 8 : ℝ) : ℂ) + (((t / 2 : ℝ)) : ℂ) * I) := by push_cast; ring
      simp only [g, harg]
      ring
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_div (f := g) (a := (0 : ℝ)) (b := T) (c := (2 : ℝ))
      (by norm_num)]
    simp only [zero_div, Complex.real_smul, Complex.ofReal_ofNat]
    ring
  have hHsub : (∫ σ in (1 / 2 : ℝ)..(5 / 4),
        ((1 / 2 : ℂ) * Complex.digamma ((((σ : ℂ) + (T : ℂ) * I) / 2))))
      = ∫ x in (1 / 4 : ℝ)..(5 / 8), gH x := by
    have hpt : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) (5 / 4),
        ((1 / 2 : ℂ) * Complex.digamma ((((σ : ℂ) + (T : ℂ) * I) / 2)))
          = (1 / 2 : ℂ) * gH (σ / 2) := by
      intro σ _
      have harg : (((σ : ℂ) + (T : ℂ) * I) / 2) =
          (((σ / 2 : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I := by push_cast; ring
      simp only [gH, harg]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_div (f := gH) (a := (1 / 2 : ℝ)) (b := (5 / 4 : ℝ))
      (c := (2 : ℝ)) (by norm_num)]
    simp only [Complex.real_smul, Complex.ofReal_ofNat]
    ring
  rw [hVsub, hHsub]
  let z : ℂ := ((1 / 4 : ℝ) : ℂ)
  let w : ℂ := ((5 / 8 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hdiff : DifferentiableOn ℂ Complex.digamma ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    refine differentiableOn_digamma_r8m4.mono ?_
    intro s hs
    rw [Complex.mem_reProdIm,
      Set.uIcc_of_le (by simp [z, w]; norm_num : z.re ≤ w.re),
      Set.uIcc_of_le (by simp [z, w]; linarith [hT.le] : z.im ≤ w.im)] at hs
    simp only [Set.mem_Icc, z, w, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add] at hs
    have hre : 0 < s.re := by linarith [hs.1.1]
    simpa using hre
  have hb := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Complex.digamma z w hdiff
  have hb' : (∫ x in (1 / 4 : ℝ)..(5 / 8), Complex.digamma ((x : ℂ))) -
      (∫ x in (1 / 4 : ℝ)..(5 / 8), gH x) +
      I * (∫ y in (0 : ℝ)..(T / 2), g y) -
      I * (∫ y in (0 : ℝ)..(T / 2), gL y) = 0 := by
    simpa [z, w, g, gL, gH, smul_eq_mul] using hb
  have hcontG : ContinuousOn g (Set.uIcc (0 : ℝ) (T / 2)) := by
    have hc : ContinuousOn (fun y : ℝ => (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I))
        (Set.uIcc (0 : ℝ) (T / 2)) := by fun_prop
    refine continuousOn_digamma_r8m4.comp hc ?_
    intro y hy
    show 0 < (((5 / 8 : ℝ) : ℂ) + (y : ℂ) * I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero]
    norm_num
  have hcontL : ContinuousOn gL (Set.uIcc (0 : ℝ) (T / 2)) := by
    have hc : ContinuousOn (fun y : ℝ => (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        (Set.uIcc (0 : ℝ) (T / 2)) := by fun_prop
    refine continuousOn_digamma_r8m4.comp hc ?_
    intro y hy
    show 0 < (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero]
    norm_num
  have hcontH : ContinuousOn gH (Set.uIcc (1 / 4 : ℝ) (5 / 8)) := by
    have hc : ContinuousOn (fun x : ℝ => (x : ℂ) + ((T / 2 : ℝ) : ℂ) * I)
        (Set.uIcc (1 / 4 : ℝ) (5 / 8)) := by fun_prop
    refine continuousOn_digamma_r8m4.comp hc ?_
    intro x hx
    have hx1 : (1 / 4 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
    show 0 < ((x : ℂ) + ((T / 2 : ℝ) : ℂ) * I).re
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero]
    linarith
  have hcontB : ContinuousOn (fun x : ℝ => Complex.digamma ((x : ℂ)))
      (Set.uIcc (1 / 4 : ℝ) (5 / 8)) := by
    refine continuousOn_digamma_r8m4.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x : ℂ))
      (Set.uIcc (1 / 4 : ℝ) (5 / 8))) ?_
    intro x hx
    have hx1 : (1 / 4 : ℝ) ≤ x := by
      rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
    show 0 < ((x : ℂ)).re
    simpa using (by linarith : (0 : ℝ) < x)
  have hBim : (∫ x in (1 / 4 : ℝ)..(5 / 8), Complex.digamma ((x : ℂ))).im = 0 := by
    rw [← integral_im_on_r8m4 hcontB]
    have hzero : (∫ x in (1 / 4 : ℝ)..(5 / 8), (Complex.digamma ((x : ℂ))).im) =
        ∫ x in (1 / 4 : ℝ)..(5 / 8), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hx1 : (1 / 4 : ℝ) ≤ x := by
        rcases Set.mem_uIcc.mp hx with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
      simpa using digamma_ofReal_im_r8m4 (by linarith : (0 : ℝ) < x)
    rw [hzero]
    simp
  have hpath_eq : I * (∫ y in (0 : ℝ)..(T / 2), g y) -
      (∫ x in (1 / 4 : ℝ)..(5 / 8), gH x) =
      I * (∫ y in (0 : ℝ)..(T / 2), gL y) -
      (∫ x in (1 / 4 : ℝ)..(5 / 8), Complex.digamma ((x : ℂ))) := by
    linear_combination hb'
  have him := congrArg Complex.im hpath_eq
  rw [him]
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_add]
  rw [integral_re_on_r8m4 hcontL, hBim]
  ring


private lemma intervalIntegrable_Icc_r8m4 {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ContinuousOn F (Set.Icc a b)) : IntervalIntegrable F volume a b := by
  have h' : ContinuousOn F (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  exact h'.intervalIntegrable

private lemma integral_five_r8m4 {a b : ℝ} {f1 f2 f3 f4 f5 : ℝ → ℂ}
    (h1 : IntervalIntegrable f1 volume a b) (h2 : IntervalIntegrable f2 volume a b)
    (h3 : IntervalIntegrable f3 volume a b) (h4 : IntervalIntegrable f4 volume a b)
    (h5 : IntervalIntegrable f5 volume a b) :
    (∫ x in a..b, (f1 x + f2 x + f3 x + f4 x + f5 x))
      = (∫ x in a..b, f1 x) + (∫ x in a..b, f2 x) + (∫ x in a..b, f3 x)
        + (∫ x in a..b, f4 x) + (∫ x in a..b, f5 x) := by
  have h12 : IntervalIntegrable (fun x => f1 x + f2 x) volume a b := h1.add h2
  have h123 : IntervalIntegrable (fun x => f1 x + f2 x + f3 x) volume a b := h12.add h3
  have h1234 : IntervalIntegrable (fun x => f1 x + f2 x + f3 x + f4 x) volume a b := h123.add h4
  rw [intervalIntegral.integral_add h1234 h5, intervalIntegral.integral_add h123 h4,
    intervalIntegral.integral_add h12 h3, intervalIntegral.integral_add h1 h2]

private lemma arg_pair_vertical_r8m4 (T : ℝ) (hT : 0 < T) :
    Complex.arg (((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I) +
      Complex.arg (((-(1 / 2) : ℝ) : ℂ) + (T : ℂ) * I) = Real.pi := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I
  have hzre : z.re = 1 / 2 := by simp [z]
  have hzim : z.im = T := by simp [z]
  have hneg : (((-(1 / 2) : ℝ) : ℂ) + (T : ℂ) * I) = -(starRingEnd ℂ z) := by
    apply Complex.ext
    · simp [z, hzre]
    · simp [z, hzim]
  rw [hneg]
  have hargne : Complex.arg z ≠ Real.pi := by
    intro h
    have hh := (Complex.arg_eq_pi_iff.mp h).2
    rw [hzim] at hh
    linarith
  have hconj_neg : (starRingEnd ℂ z).im < 0 := by
    simp only [Complex.conj_im, hzim]
    linarith
  have hconj : Complex.arg (starRingEnd ℂ z) = - Complex.arg z := by
    rw [Complex.arg_conj, if_neg hargne]
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hconj_neg, hconj]
  ring

theorem off_ordinate_count_identity_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) =
      ((∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8) / Real.pi +
      ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im /
        Real.pi := by
  classical
  have hT0 : 0 < T := by linarith
  let X : ℂ → ℂ := fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
  let V0 : ℝ → ℂ := fun t => (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)
  let H0 : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * I
  let v1 : ℝ → ℂ := fun t => (1 / V0 t) * I
  let v2 : ℝ → ℂ := fun t => (1 / (V0 t - 1)) * I
  let v3 : ℝ → ℂ := fun _ => (-(Real.log Real.pi : ℂ) / 2) * I
  let v4 : ℝ → ℂ := fun t =>
    ((1 / 2 : ℂ) * Complex.digamma ((V0 t) / 2)) * I
  let v5 : ℝ → ℂ := fun t => logDeriv riemannZeta (V0 t) * I
  let h1 : ℝ → ℂ := fun σ => 1 / H0 σ
  let h2 : ℝ → ℂ := fun σ => 1 / (H0 σ - 1)
  let h3 : ℝ → ℂ := fun _ => -(Real.log Real.pi : ℂ) / 2
  let h4 : ℝ → ℂ := fun σ => (1 / 2 : ℂ) * Complex.digamma ((H0 σ) / 2)
  let h5 : ℝ → ℂ := fun σ => logDeriv riemannZeta (H0 σ)
  have hreV0 : ∀ t : ℝ, (V0 t).re = 5 / 4 := by intro t; simp [V0]
  have himV0 : ∀ t : ℝ, (V0 t).im = t := by intro t; simp [V0]
  have hreH0 : ∀ σ : ℝ, (H0 σ).re = σ := by intro σ; simp [H0]
  have himH0 : ∀ σ : ℝ, (H0 σ).im = T := by intro σ; simp [H0]
  have hVne : ∀ t ∈ Set.Icc (0 : ℝ) T, riemannZeta (V0 t) ≠ 0 := by
    intro t ht
    apply riemannZeta_ne_zero_of_one_le_re
    rw [hreV0]; norm_num
  have hHne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), riemannZeta (H0 σ) ≠ 0 := by
    intro σ hσ
    by_cases h1le : (1 : ℝ) ≤ σ
    · apply riemannZeta_ne_zero_of_one_le_re
      rw [hreH0]; exact h1le
    · intro hzero
      have hσlt : σ < 1 := lt_of_not_ge h1le
      exact hord (H0 σ) hzero (by rw [hreH0]; linarith [hσ.1])
        (by rw [hreH0]; exact hσlt) (by rw [himH0])
  have hV0_ne : ∀ t ∈ Set.Icc (0 : ℝ) T, V0 t ≠ 0 := by
    intro t ht hz
    have hre := hreV0 t
    rw [hz] at hre
    norm_num at hre
  have hV1_ne : ∀ t ∈ Set.Icc (0 : ℝ) T, V0 t - 1 ≠ 0 := by
    intro t ht hz
    have hre : (V0 t - 1).re = 1 / 4 := by rw [Complex.sub_re, hreV0]; norm_num
    rw [hz] at hre
    norm_num at hre
  have hH0_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), H0 σ ≠ 0 := by
    intro σ hσ hz
    have him := himH0 σ
    rw [hz] at him
    norm_num at him
    linarith [hT0]
  have hH1_ne : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4), H0 σ - 1 ≠ 0 := by
    intro σ hσ hz
    have him : (H0 σ - 1).im = T := by rw [Complex.sub_im, himH0]; simp
    rw [hz] at him
    norm_num at him
    linarith [hT0]
  have hcont_zeta_at : ∀ s : ℂ, s ≠ 1 → riemannZeta s ≠ 0 →
      ContinuousAt (logDeriv riemannZeta) s := by
    intro s hs1 hsz
    have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
    have hfun : logDeriv riemannZeta = deriv riemannZeta / riemannZeta := by
      funext z; rw [logDeriv_apply, Pi.div_apply]
    rw [hfun]
    exact ha.deriv.continuousAt.div ha.continuousAt hsz
  have hcontV1 : ContinuousOn v1 (Set.Icc (0 : ℝ) T) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · dsimp [V0]; fun_prop
    · intro t ht; exact hV0_ne t ht
  have hcontV2 : ContinuousOn v2 (Set.Icc (0 : ℝ) T) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · dsimp [V0]; fun_prop
    · intro t ht; exact hV1_ne t ht
  have hcontV3 : ContinuousOn v3 (Set.Icc (0 : ℝ) T) := continuousOn_const
  have hcontDigV : ContinuousOn (fun t : ℝ => Complex.digamma ((V0 t) / 2))
      (Set.Icc (0 : ℝ) T) := by
    have hc : ContinuousOn (fun t : ℝ => (V0 t) / 2) (Set.Icc (0 : ℝ) T) := by
      dsimp [V0]; fun_prop
    refine continuousOn_digamma_r8m4.comp hc ?_
    intro t ht
    show 0 < ((V0 t) / 2).re
    have hre : ((V0 t) / 2).re = 5 / 8 := by
      rw [show ((V0 t) / 2).re = (V0 t).re / 2 by simp [Complex.div_re], hreV0]
      norm_num
    rw [hre]; norm_num
  have hcontV4 : ContinuousOn v4 (Set.Icc (0 : ℝ) T) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    exact continuousOn_const.mul hcontDigV
  have hcontV5core : ContinuousOn (fun t : ℝ => logDeriv riemannZeta (V0 t))
      (Set.Icc (0 : ℝ) T) := by
    intro t ht
    have hs1 : V0 t ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      rw [hreV0] at this
      simp at this
      norm_num at this
    have hline : ContinuousAt V0 t := by dsimp [V0]; fun_prop
    exact ((hcont_zeta_at (V0 t) hs1 (hVne t ht)).comp hline).continuousWithinAt
  have hcontV5 : ContinuousOn v5 (Set.Icc (0 : ℝ) T) :=
    hcontV5core.mul continuousOn_const
  have hcontH1 : ContinuousOn h1 (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · dsimp [H0]; fun_prop
    · intro σ hσ; exact hH0_ne σ hσ
  have hcontH2 : ContinuousOn h2 (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · dsimp [H0]; fun_prop
    · intro σ hσ; exact hH1_ne σ hσ
  have hcontH3 : ContinuousOn h3 (Set.Icc (1 / 2 : ℝ) (5 / 4)) := continuousOn_const
  have hcontDigH : ContinuousOn (fun σ : ℝ => Complex.digamma ((H0 σ) / 2))
      (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    have hc : ContinuousOn (fun σ : ℝ => (H0 σ) / 2) (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
      dsimp [H0]; fun_prop
    refine continuousOn_digamma_r8m4.comp hc ?_
    intro σ hσ
    show 0 < ((H0 σ) / 2).re
    have hre : ((H0 σ) / 2).re = σ / 2 := by
      rw [show ((H0 σ) / 2).re = (H0 σ).re / 2 by simp [Complex.div_re], hreH0]
    rw [hre]; linarith [hσ.1]
  have hcontH4 : ContinuousOn h4 (Set.Icc (1 / 2 : ℝ) (5 / 4)) :=
    continuousOn_const.mul hcontDigH
  have hcontH5 : ContinuousOn h5 (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hs1 : H0 σ ≠ 1 := by
      intro h
      have hh := congrArg Complex.im h
      rw [himH0] at hh
      simp at hh
      linarith
    have hline : ContinuousAt H0 σ := by dsimp [H0]; fun_prop
    exact ((hcont_zeta_at (H0 σ) hs1 (hHne σ hσ)).comp hline).continuousWithinAt
  have hv1int : IntervalIntegrable v1 volume (0 : ℝ) T :=
    intervalIntegrable_Icc_r8m4 hT0.le hcontV1
  have hv2int : IntervalIntegrable v2 volume (0 : ℝ) T :=
    intervalIntegrable_Icc_r8m4 hT0.le hcontV2
  have hv3int : IntervalIntegrable v3 volume (0 : ℝ) T :=
    intervalIntegrable_Icc_r8m4 hT0.le hcontV3
  have hv4int : IntervalIntegrable v4 volume (0 : ℝ) T :=
    intervalIntegrable_Icc_r8m4 hT0.le hcontV4
  have hv5int : IntervalIntegrable v5 volume (0 : ℝ) T :=
    intervalIntegrable_Icc_r8m4 hT0.le hcontV5
  have hh1int : IntervalIntegrable h1 volume (1 / 2 : ℝ) (5 / 4) :=
    intervalIntegrable_Icc_r8m4 (by norm_num) hcontH1
  have hh2int : IntervalIntegrable h2 volume (1 / 2 : ℝ) (5 / 4) :=
    intervalIntegrable_Icc_r8m4 (by norm_num) hcontH2
  have hh3int : IntervalIntegrable h3 volume (1 / 2 : ℝ) (5 / 4) :=
    intervalIntegrable_Icc_r8m4 (by norm_num) hcontH3
  have hh4int : IntervalIntegrable h4 volume (1 / 2 : ℝ) (5 / 4) :=
    intervalIntegrable_Icc_r8m4 (by norm_num) hcontH4
  have hh5int : IntervalIntegrable h5 volume (1 / 2 : ℝ) (5 / 4) :=
    intervalIntegrable_Icc_r8m4 (by norm_num) hcontH5
  have hVpt : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      logDeriv X (V0 t) * I = v1 t + v2 t + v3 t + v4 t + v5 t := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
      simpa [Set.uIcc_of_le hT0.le] using ht
    have hU : 0 < (V0 t).re := by rw [hreV0]; norm_num
    have hne1 : V0 t ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      rw [hreV0] at hh
      simp at hh
      norm_num at hh
    have hsplit := logDeriv_xi_split_r8m4 (s := V0 t) hU hne1 (hVne t htIcc)
    change logDeriv X (V0 t) * I = _
    dsimp only [X]
    rw [hsplit]
    dsimp only [v1, v2, v3, v4, v5]
    ring
  have hHpt : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) (5 / 4),
      logDeriv X (H0 σ) = h1 σ + h2 σ + h3 σ + h4 σ + h5 σ := by
    intro σ hσ
    have hσIcc : σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 4) := by
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)] at hσ
      exact hσ
    have hU : 0 < (H0 σ).re := by rw [hreH0]; linarith [hσIcc.1]
    have hne1 : H0 σ ≠ 1 := by
      intro h
      have hh := congrArg Complex.im h
      rw [himH0] at hh
      simp at hh
      linarith
    have hsplit := logDeriv_xi_split_r8m4 (s := H0 σ) hU hne1 (hHne σ hσIcc)
    change logDeriv X (H0 σ) = _
    dsimp only [X]
    rw [hsplit]
    dsimp only [h1, h2, h3, h4, h5]
    ring
  have hVint_eq : (∫ t in (0 : ℝ)..T, logDeriv X (V0 t) * I) =
      (∫ t in (0 : ℝ)..T, v1 t) + (∫ t in (0 : ℝ)..T, v2 t) +
        (∫ t in (0 : ℝ)..T, v3 t) + (∫ t in (0 : ℝ)..T, v4 t) +
        (∫ t in (0 : ℝ)..T, v5 t) := by
    rw [intervalIntegral.integral_congr hVpt,
      integral_five_r8m4 hv1int hv2int hv3int hv4int hv5int]
  have hHint_eq : (∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv X (H0 σ)) =
      (∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ) + (∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ) +
        (∫ σ in (1 / 2 : ℝ)..(5 / 4), h3 σ) + (∫ σ in (1 / 2 : ℝ)..(5 / 4), h4 σ) +
        (∫ σ in (1 / 2 : ℝ)..(5 / 4), h5 σ) := by
    rw [intervalIntegral.integral_congr hHpt,
      integral_five_r8m4 hh1int hh2int hh3int hh4int hh5int]
  have hcount := xi_rightPath_count_r8m4 T hT hord
  have hcount' : ((∫ t in (0 : ℝ)..T, logDeriv X (V0 t) * I) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv X (H0 σ)).im =
      Real.pi * L1Zeta.NZr T := by
    simpa [X, V0, H0] using hcount
  have hV1H1 : ((∫ t in (0 : ℝ)..T, v1 t) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ).im =
      Complex.arg (((1 / 2 : ℝ) : ℂ) + (T : ℂ) * I) := by
    have hbase := shift_path_arg_r8m4 0 T hT0 (by norm_num : (0 : ℝ) < 5 / 4 + 0)
    have hv : (∫ t in (0 : ℝ)..T, v1 t) =
        ∫ t in (0 : ℝ)..T,
          (1 / ((((5 / 4 : ℝ) : ℂ) + (0 : ℂ)) + (t : ℂ) * I)) * I := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [v1, V0]
      simp
    have hh : (∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ) =
        ∫ σ in (1 / 2 : ℝ)..(5 / 4), (1 / ((σ : ℂ) + (0 : ℂ) + (T : ℂ) * I)) := by
      apply intervalIntegral.integral_congr
      intro σ _
      dsimp only [h1, H0]
      simp
    rw [hv, hh]
    simpa using hbase
  have hV2H2 : ((∫ t in (0 : ℝ)..T, v2 t) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ).im =
      Complex.arg ((((1 / 2 + (-1) : ℝ)) : ℂ) + (T : ℂ) * I) := by
    have hbase := shift_path_arg_r8m4 (-1) T hT0 (by norm_num : (0 : ℝ) < 5 / 4 + (-1))
    have hv : (∫ t in (0 : ℝ)..T, v2 t) =
        ∫ t in (0 : ℝ)..T,
          (1 / ((((5 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ)) + (t : ℂ) * I)) * I := by
      apply intervalIntegral.integral_congr
      intro t _
      have hd : V0 t - 1 = ((((5 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ)) + (t : ℂ) * I) := by
        dsimp only [V0]
        push_cast
        ring
      show (1 / (V0 t - 1)) * I = (1 / ((((5 / 4 : ℝ) : ℂ) + ((-1 : ℝ) : ℂ)) +
        (t : ℂ) * I)) * I
      rw [hd]
    have hh : (∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ) =
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          (1 / ((σ : ℂ) + ((-1 : ℝ) : ℂ) + (T : ℂ) * I)) := by
      apply intervalIntegral.integral_congr
      intro σ _
      have hd : H0 σ - 1 = ((σ : ℂ) + ((-1 : ℝ) : ℂ) + (T : ℂ) * I) := by
        dsimp only [H0]
        push_cast
        ring
      show (1 / (H0 σ - 1)) = (1 / ((σ : ℂ) + ((-1 : ℝ) : ℂ) + (T : ℂ) * I))
      rw [hd]
    rw [hv, hh]
    simpa using hbase
  have hV3H3 : ((∫ t in (0 : ℝ)..T, v3 t) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), h3 σ).im = -(T / 2 * Real.log Real.pi) := by
    have hv : (∫ t in (0 : ℝ)..T, v3 t) =
        (-(Real.log Real.pi : ℂ) / 2) * I * (T : ℂ) := by
      simp only [v3, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      push_cast
      ring
    have hh : (∫ σ in (1 / 2 : ℝ)..(5 / 4), h3 σ) =
        (-(Real.log Real.pi : ℂ) / 2) * ((3 / 4 : ℝ) : ℂ) := by
      simp only [h3, intervalIntegral.integral_const, Complex.real_smul]
      norm_num
      ring_nf
    rw [hv, hh]
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, sub_zero]
    ring_nf
  have hV4H4 : ((∫ t in (0 : ℝ)..T, v4 t) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), h4 σ).im =
      ∫ y in (0 : ℝ)..(T / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re := by
    have hg := gamma_half_path_im_r8m4 T hT0
    simpa only [v4, h4, V0, H0] using hg
  have hV5H5 : ((∫ t in (0 : ℝ)..T, v5 t) -
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), h5 σ).im =
      ((∫ t in (0 : ℝ)..T,
          logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im := by
    simp only [v5, h5, V0, H0]
  have harg2 : Complex.arg ((((1 / 2 + (-1) : ℝ)) : ℂ) + (T : ℂ) * I) =
      Complex.arg (((-(1 / 2) : ℝ) : ℂ) + (T : ℂ) * I) := by
    congr 1
    push_cast
    ring
  have hpair : ((∫ t in (0 : ℝ)..T, v1 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ).im +
      ((∫ t in (0 : ℝ)..T, v2 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ).im = Real.pi := by
    rw [hV1H1, hV2H2, harg2]
    exact arg_pair_vertical_r8m4 T hT0
  have hkey : Real.pi * L1Zeta.NZr T =
      Real.pi + (-(T / 2 * Real.log Real.pi)) +
        (∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) +
      ((∫ t in (0 : ℝ)..T,
          logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im := by
    have hdecomp : ((∫ t in (0 : ℝ)..T, logDeriv X (V0 t) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv X (H0 σ)).im =
        (((∫ t in (0 : ℝ)..T, v1 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ) +
        ((∫ t in (0 : ℝ)..T, v2 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ) +
        ((∫ t in (0 : ℝ)..T, v3 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h3 σ) +
        ((∫ t in (0 : ℝ)..T, v4 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h4 σ) +
        ((∫ t in (0 : ℝ)..T, v5 t) - ∫ σ in (1 / 2 : ℝ)..(5 / 4), h5 σ)).im := by
      rw [hVint_eq, hHint_eq]
      ring
    have hstep : (((∫ t in (0 : ℝ)..T, v1 t) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4), h1 σ) +
        ((∫ t in (0 : ℝ)..T, v2 t) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4), h2 σ) +
        ((∫ t in (0 : ℝ)..T, v3 t) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4), h3 σ) +
        ((∫ t in (0 : ℝ)..T, v4 t) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4), h4 σ) +
        ((∫ t in (0 : ℝ)..T, v5 t) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4), h5 σ)).im =
      Real.pi + (-(T / 2 * Real.log Real.pi)) +
        (∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) +
      ((∫ t in (0 : ℝ)..T,
          logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im := by
      simp only [Complex.add_im]
      rw [hV1H1, hV2H2, harg2, hV3H3, hV4H4, hV5H5]
      have hargsum := arg_pair_vertical_r8m4 T hT0
      linarith [hargsum]
    rw [← hcount', hdecomp, hstep]
  have hlogpi : Real.log (T / 2) = Real.log Real.pi + Real.log (T / (2 * Real.pi)) := by
    rw [show T / 2 = Real.pi * (T / (2 * Real.pi)) by field_simp [Real.pi_ne_zero] ]
    rw [Real.log_mul Real.pi_ne_zero (by positivity)]
  have hmain : Real.pi * (L1Zeta.NZr T -
      (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)) =
      (∫ y in (0 : ℝ)..(T / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8 +
      ((∫ t in (0 : ℝ)..T,
          logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im := by
    have hπF : Real.pi * (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8) =
        T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 + 7 * Real.pi / 8 := by
      field_simp
    rw [mul_sub, hπF, hlogpi]
    rw [hkey]
    ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hfinal := congrArg (fun x => x / Real.pi) hmain
  rw [mul_div_cancel_left₀ _ hpi] at hfinal
  rw [← add_div]
  exact hfinal

end LeanLab.RamareSaouter2003.HelpersStage2

/-! Private helper module for Decomp359g: the vertical bound at real part five quarters. -/

namespace LeanLab.RamareSaouter2003.HelpersStage3

open Complex Set Filter Topology MeasureTheory Real
open scoped Topology ComplexConjugate

open LeanLab.RamareSaouter2003.HelpersBacklund_r8m4
open LeanLab.RamareSaouter2003.HelpersArg359g
open LeanLab.RamareSaouter2003.HelpersCount359g
open LeanLab.RamareSaouter2003.HelpersStage2
open LeanLab.RamareSaouter2003.L1Zeta
open LeanLab.RamareSaouter2003.HelpersBacklund_r8m4.GammaSharp

private lemma norm_neg_log_one_sub_le_two_mul_r8m4 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    -Real.log (1 - r) ≤ 2 * r := by
  have hpos : 0 < 1 - r := by linarith
  have heq : -Real.log (1 - r) = Real.log ((1 - r)⁻¹) := by
    rw [Real.log_inv]
  rw [heq, Real.log_le_iff_le_exp (inv_pos.mpr hpos)]
  have hexp : 1 + 2 * r ≤ Real.exp (2 * r) := by
    simpa [add_comm] using (Real.add_one_le_exp (2 * r))
  have hfrac : (1 - r)⁻¹ ≤ 1 + 2 * r := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    nlinarith
  linarith

private lemma norm_log_one_sub_le_r8m4 {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ -Real.log (1 - ‖z‖) := by
  let r : ℝ := ‖z‖
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := hz
  have hreal : HasSum (fun n : ℕ => r ^ n / (n : ℝ)) (-Real.log (1 - r)) := by
    have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := r)
      (by simpa [abs_of_nonneg hr0] using hr1)
    have h' : HasSum (fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) (n + 1))
        (-Real.log (1 - r)) := by
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hsumm' : Summable (fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) (n + 1)) :=
      h'.summable
    have hsumm : Summable (fun n : ℕ => r ^ n / (n : ℝ)) :=
      (summable_nat_add_iff 1).mp hsumm'
    have h2 := hsumm.tsum_eq_zero_add
    simp only [Nat.cast_zero, pow_zero, div_zero, zero_add] at h2
    rw [← h'.tsum_eq, ← h2]
    exact hsumm.hasSum
  have heqnorm : (fun n : ℕ => ‖z ^ n / (n : ℂ)‖) =
      fun n : ℕ => (fun m : ℕ => r ^ m / (m : ℝ)) n := by
    funext n
    simp [r, Complex.norm_natCast]
  have hsumm_norm : Summable (fun n : ℕ => ‖z ^ n / (n : ℂ)‖) := by
    rw [heqnorm]; exact hreal.summable
  have hcs := Complex.hasSum_taylorSeries_neg_log hz
  have hts := hcs.tsum_eq
  have hlog : Complex.log (1 - z) = -(∑' n : ℕ, z ^ n / (n : ℂ)) := by
    rw [hts]
    ring
  rw [hlog, norm_neg]
  calc ‖∑' n : ℕ, z ^ n / (n : ℂ)‖
      ≤ ∑' n : ℕ, ‖z ^ n / (n : ℂ)‖ := norm_tsum_le_tsum_norm hsumm_norm
    _ = ∑' n : ℕ, r ^ n / (n : ℝ) := by rw [heqnorm]
    _ = -Real.log (1 - r) := hreal.tsum_eq

private lemma prime_rpow_five_quarters_le_half_r8m4 (p : Nat.Primes) :
    (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 2 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have h1 : (p : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(5 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp2 (by norm_num)
  have h2 : (2 : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    norm_num
  have h3 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  linarith

private lemma summable_neg_log_prime_5_4_r8m4 :
    Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-(5 / 4 : ℝ)))) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    ((Nat.Primes.summable_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)).mul_left 2)
  · have hpos : 0 < 1 - (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      have := prime_rpow_five_quarters_le_half_r8m4 p
      linarith
    exact neg_nonneg.mpr (Real.log_nonpos hpos.le (by
      have := Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-(5 / 4 : ℝ))
      linarith))
  · exact norm_neg_log_one_sub_le_two_mul_r8m4
      (Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) _)
      (prime_rpow_five_quarters_le_half_r8m4 p)

private lemma term_bound_vertical_r8m4 (p : Nat.Primes) (t : ℝ) :
    ‖-Complex.log (1 - (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)))‖ ≤
      -Real.log (1 - (p : ℝ) ^ (-(5 / 4 : ℝ))) := by
  let s : ℂ := ((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I
  let z : ℂ := (p : ℂ) ^ (-s)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
  have hnormz : ‖z‖ = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
    dsimp only [z, s]
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
    congr 1
    simp
  have hhalf := prime_rpow_five_quarters_le_half_r8m4 p
  have hlt : ‖z‖ < 1 := by rw [hnormz]; linarith
  have h := norm_log_one_sub_le_r8m4 hlt
  rw [hnormz] at h
  simpa [z, s, norm_neg] using h

private lemma continuous_term_vertical_r8m4 (p : Nat.Primes) :
    Continuous (fun t : ℝ =>
      -Complex.log (1 - (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hcp : Continuous (fun z : ℂ => (p : ℂ) ^ z) := continuous_const_cpow' hp0
  have hlin : Continuous (fun t : ℝ => (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) := by
    fun_prop
  have hzcont : Continuous (fun t : ℝ => (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) :=
    hcp.comp hlin
  have hsubcont : Continuous (fun t : ℝ =>
      1 - (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) :=
    continuous_const.sub hzcont
  have hmem : ∀ t : ℝ,
      (1 - (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I))) ∈ Complex.slitPlane := by
    intro t
    let z : ℂ := (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I))
    have hnormz : ‖z‖ = (p : ℝ) ^ (-(5 / 4 : ℝ)) := by
      dsimp only [z]
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
      congr 1
      simp
    have hle : ‖z‖ ≤ 1 / 2 := by rw [hnormz]; exact prime_rpow_five_quarters_le_half_r8m4 p
    have hre : 0 < (1 - z).re := by
      have h1 := Complex.abs_re_le_norm z
      have h2 := (abs_le.mp h1).2
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    rw [Complex.mem_slitPlane_iff]
    exact Or.inl hre
  have hcontlog : Continuous (fun t : ℝ =>
      Complex.log (1 - (p : ℂ) ^ (-(((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)))) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hsubcont.continuousAt).clog (hmem t)
  exact hcontlog.neg

private theorem zeta_re_eq_tsum_rpow_r8m4 {σ : ℝ} (hσ : 1 < σ) :
    (riemannZeta ((σ : ℝ) : ℂ)).re = ∑' n : ℕ, (n : ℝ) ^ (-σ) := by
  have hs : (1 : ℝ) < (((σ : ℝ)) : ℂ).re := by simpa using hσ
  have hσ0 : ¬ (σ = 0) := by linarith
  have hsumm : Summable fun n : ℕ => 1 / (n : ℂ) ^ ((σ : ℝ) : ℂ) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  rw [zeta_eq_tsum_one_div_nat_cpow hs, Complex.re_tsum hsumm]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : ¬ ((σ : ℝ) : ℂ) = 0 := by simpa using hσ0
    simp [Complex.zero_cpow h1, Real.zero_rpow (by linarith : (-σ : ℝ) ≠ 0)]
  · have h1 : (n : ℂ) ^ ((σ : ℝ) : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [h1, one_div, ← Complex.ofReal_inv, Complex.ofReal_re,
      Real.rpow_neg (Nat.cast_nonneg n)]

private lemma rpow_quarter_bound_r8m4 : (3 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 0.76 := by
  have hleft : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hright : (0.76 : ℝ) ^ (4 : ℕ) = 0.33362176 := by norm_num
  have hpow : ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) ≤ (0.76 : ℝ) ^ (4 : ℕ) := by
    rw [hleft, hright]
    norm_num
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    (by norm_num : (0 : ℝ) ≤ 0.76) (by norm_num : (4 : ℕ) ≠ 0)).mp hpow

private lemma zeta_five_quarters_lt_48_r8m4 :
    (riemannZeta (((5 / 4 : ℝ) : ℂ))).re < 4.8 := by
  have hσ : (1 : ℝ) < 5 / 4 := by norm_num
  rw [zeta_re_eq_tsum_rpow_r8m4 hσ]
  let f : ℝ → ℝ := fun x => x ^ (-(5 / 4 : ℝ))
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num : -(5 / 4 : ℝ) < -1)
  have hanti : AntitoneOn f (Set.Ici ((4 : ℕ) - 1 : ℝ)) := by
    intro a ha b hb hab
    have ha0 : (0 : ℝ) < a := by norm_num at ha ⊢; linarith
    exact Real.rpow_le_rpow_of_nonpos ha0 hab (by norm_num)
  have hint : IntegrableOn f (Set.Ioi ((4 : ℕ) - 1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : -(5 / 4 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < ((4 : ℕ) : ℝ) - 1)
  have hnonneg : ∀ t ∈ Set.Ioi ((4 : ℕ) - 1 : ℝ), 0 ≤ f t := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    exact Real.rpow_nonneg (by norm_num at ht; linarith) _
  have htail := AntitoneOn.abs_tsum_sub_sum_range_le_integral (f := f) (N := 4)
    (by norm_num) hanti hint hnonneg
  have hintval : ∫ x in Set.Ioi ((4 : ℕ) - 1 : ℝ), f x = 4 * (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have h := integral_Ioi_rpow_of_lt (a := -(5 / 4 : ℝ)) (by norm_num) (c := (3 : ℝ)) (by norm_num)
    rw [show (-(5 / 4 : ℝ)) + 1 = -(1 / 4 : ℝ) by norm_num] at h
    dsimp only [f]
    rw [show (((4 : ℕ) - 1 : ℝ)) = (3 : ℝ) by norm_num]
    rw [h]
    field_simp
  have hsum_le : ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) -
      ∑ n ∈ Finset.range 4, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ ∫ x in Set.Ioi ((4 : ℕ) - 1 : ℝ), f x := by
    have hnn : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) -
        ∑ n ∈ Finset.range 4, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      apply sub_nonneg.mpr
      exact hsumm.sum_le_tsum (Finset.range 4) (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [abs_of_nonneg hnn] at htail
    exact htail
  have hpart : ∑ n ∈ Finset.range 4, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 + 1 / 2 + 0.254 := by
    have h0 : ((0 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) = 0 := by
      norm_num [Real.zero_rpow (by norm_num : -(5 / 4 : ℝ) ≠ 0)]
    have h1 : ((1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) = 1 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
      calc (2 : ℝ) ^ (-(5 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
            apply Real.rpow_le_rpow_of_exponent_le <;> norm_num
        _ = 1 / 2 := by norm_num
    have h31 : (3 : ℝ) ^ (-(5 / 4 : ℝ)) =
        (3 : ℝ) ^ (-(1 : ℝ)) * (3 : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [show (-(5 / 4 : ℝ)) = (-(1 : ℝ)) + (-(1 / 4 : ℝ)) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    have h32 : (3 : ℝ) ^ (-(1 : ℝ)) = 1 / 3 := by norm_num
    have h34 := rpow_quarter_bound_r8m4
    have h3 : ((3 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 0.254 := by
      rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, h31, h32]
      nlinarith
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_ofNat, h0, h1]
    linarith
  have hquarter := rpow_quarter_bound_r8m4
  have hfinal : ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4.794 := by
    have := hsum_le
    rw [hintval] at this
    linarith
  linarith


private lemma intervalIntegrable_of_contOn_Icc_r8m4 {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ContinuousOn F (Set.Icc a b)) : IntervalIntegrable F volume a b := by
  have h' : ContinuousOn F (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  exact h'.intervalIntegrable

private lemma exp_pi_div_two_gt_48_r8m4 : (4.8 : ℝ) < Real.exp (Real.pi / 2) := by
  have hx : 0 ≤ Real.pi / 2 := by positivity
  have hs := Real.sum_le_exp_of_nonneg hx 7
  have hpi : (1.57 : ℝ) ≤ Real.pi / 2 := by
    linarith [Real.pi_gt_d4]
  have hsum_lower : (∑ i ∈ Finset.range 7, (1.57 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤
      ∑ i ∈ Finset.range 7, (Real.pi / 2) ^ i / (Nat.factorial i : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    apply div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (by norm_num) hpi i
  have hval : (4.8 : ℝ) < ∑ i ∈ Finset.range 7, (1.57 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  linarith

private lemma continuousOn_logDeriv_zeta_at_r8m4 {s : ℂ} (hs1 : s ≠ 1)
    (hsz : riemannZeta s ≠ 0) : ContinuousAt (logDeriv riemannZeta) s := by
  have ha : AnalyticAt ℂ riemannZeta s := analyticOn_riemannZeta s (by simpa using hs1)
  have hfun : logDeriv riemannZeta = deriv riemannZeta / riemannZeta := by
    funext z; rw [logDeriv_apply, Pi.div_apply]
  rw [hfun]
  exact ha.deriv.continuousAt.div ha.continuousAt hsz

theorem vertical_bound_five_quarters_r8m4 (T : ℝ) (hT : 1400 ≤ T) :
    |(∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I).im| ≤ Real.pi / 2 := by
  classical
  let V : ℝ → ℂ := fun t => (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)
  let term : Nat.Primes → ℝ → ℂ := fun p t =>
    -Complex.log (1 - (p : ℂ) ^ (-(V t)))
  let E : ℝ → ℂ := fun t => ∑' p : Nat.Primes, term p t
  let E0real : ℝ := ∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-(5 / 4 : ℝ)))
  have hsumD : Summable (fun p : Nat.Primes => -Real.log (1 - (p : ℝ) ^ (-(5 / 4 : ℝ)))) :=
    summable_neg_log_prime_5_4_r8m4
  have hcontE : Continuous E := by
    refine continuous_tsum (fun p => ?_) hsumD (fun p t => ?_)
    · simpa only [term, V] using continuous_term_vertical_r8m4 p
    · simpa only [term, V] using term_bound_vertical_r8m4 p t
  have hexpE : ∀ t : ℝ, Complex.exp (E t) = riemannZeta (V t) := by
    intro t
    have hs : 1 < (V t).re := by simp [V]; norm_num
    have h := riemannZeta_eulerProduct_exp_log (s := V t) hs
    simpa [E, term] using h
  have hterm0 : ∀ p : Nat.Primes,
      term p 0 = ((-Real.log (1 - (p : ℝ) ^ (-(5 / 4 : ℝ))) : ℝ) : ℂ) := by
    intro p
    let r : ℝ := (p : ℝ) ^ (-(5 / 4 : ℝ))
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hpl : r < 1 := by
      have hpow : 1 < (p : ℝ) ^ (5 / 4 : ℝ) := Real.one_lt_rpow hp1 (by norm_num)
      have h := inv_lt_one_of_one_lt₀ hpow
      dsimp only [r]
      rw [Real.rpow_neg hp0.le]
      simpa using h
    have hbase : (1 : ℂ) - (p : ℂ) ^ (-(V 0)) = ((1 - r : ℝ) : ℂ) := by
      have harg : -(V 0) = ((-(5 / 4 : ℝ)) : ℂ) := by
        dsimp only [V]; push_cast; ring
      rw [harg]
      have hcast : (p : ℂ) = (((p : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      have hpow : (p : ℂ) ^ ((-(5 / 4 : ℝ)) : ℂ) = ((r : ℝ) : ℂ) := by
        rw [hcast, ← Complex.ofReal_neg,
          ← Complex.ofReal_cpow (Nat.cast_nonneg (p : ℕ)) (-(5 / 4 : ℝ))]
      rw [hpow]
      rw [Complex.ofReal_sub, Complex.ofReal_one]
    have hpos : 0 ≤ 1 - r := by linarith
    dsimp only [term]
    rw [hbase, ← Complex.ofReal_log hpos, Complex.ofReal_neg]
  have hE0 : E 0 = (E0real : ℂ) := by
    dsimp only [E, E0real]
    simp_rw [hterm0]
    rw [← Complex.ofReal_tsum]
  have hE0_log : E0real = Real.log ((riemannZeta (((5 / 4 : ℝ) : ℂ))).re) := by
    have h0 := hexpE 0
    have hV0 : V 0 = (((5 / 4 : ℝ) : ℂ)) := by dsimp only [V]; simp
    rw [hV0, hE0, ← Complex.ofReal_exp] at h0
    have hre : Real.exp E0real = (riemannZeta (((5 / 4 : ℝ) : ℂ))).re := by
      simpa [Complex.exp_ofReal_re] using congrArg Complex.re h0
    rw [← hre, Real.log_exp]
  have hnormE : ‖E T‖ ≤ E0real := by
    have hsummNorm : Summable (fun p : Nat.Primes => ‖term p T‖) :=
      Summable.of_nonneg_of_le (fun p => norm_nonneg _)
        (fun p => term_bound_vertical_r8m4 p T) hsumD
    calc ‖E T‖ = ‖∑' p : Nat.Primes, term p T‖ := rfl
      _ ≤ ∑' p : Nat.Primes, ‖term p T‖ := norm_tsum_le_tsum_norm hsummNorm
      _ ≤ E0real := hsummNorm.tsum_le_tsum (fun p => term_bound_vertical_r8m4 p T) hsumD
  have hVderiv : ∀ t : ℝ, HasDerivAt V I t := by
    intro t
    have hC : HasDerivAt (fun u : ℂ => (((5 / 4 : ℝ) : ℂ) + u * I)) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (((5 / 4 : ℝ) : ℂ))
    simpa only [V] using hC.comp_ofReal
  have hfderiv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasDerivAt (fun u : ℝ => riemannZeta (V u)) (deriv riemannZeta (V t) * I) t := by
    intro t ht
    have hre : (V t).re = 5 / 4 := by simp [V]
    have hne1 : V t ≠ 1 := by
      intro h
      have hh := congrArg Complex.re h
      rw [hre] at hh
      simp at hh
      norm_num at hh
    have hd : DifferentiableAt ℂ riemannZeta (V t) := differentiableAt_riemannZeta hne1
    have hcomp := (hd.hasDerivAt).comp (h := V) (x := t) (hVderiv t)
    simpa [Function.comp_def, mul_comm] using hcomp
  have hint : IntervalIntegrable
      (fun t : ℝ => (deriv riemannZeta (V t) * I) / riemannZeta (V t)) volume 0 T := by
    refine intervalIntegrable_of_contOn_Icc_r8m4 (by linarith : (0 : ℝ) ≤ T) (by
      intro t ht
      have hre : (V t).re = 5 / 4 := by simp [V]
      have hne1 : V t ≠ 1 := by
        intro h
        have hh := congrArg Complex.re h
        rw [hre] at hh
        simp at hh
        norm_num at hh
      have hzn : riemannZeta (V t) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by rw [hre]; norm_num)
      have ha : AnalyticAt ℂ riemannZeta (V t) := analyticOn_riemannZeta (V t) (by simpa using hne1)
      have hline : ContinuousAt V t := by dsimp only [V]; fun_prop
      have hnum : ContinuousAt (fun u : ℝ => deriv riemannZeta (V u) * I) t :=
        ((ha.deriv.continuousAt).mul continuousAt_const).comp hline
      have hden : ContinuousAt (fun u : ℝ => riemannZeta (V u)) t :=
        (ha.continuousAt).comp hline
      exact (hnum.div hden hzn).continuousWithinAt)
  have hInt_lift := Backlund585.integral_log_lift585 (a := (0 : ℝ)) (b := T)
    (by linarith : (0 : ℝ) ≤ T)
    (hcontE.continuousOn) hfderiv (fun t _ => hexpE t) hint
  have hIntV : (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I) = E T - E 0 := by
    rw [← hInt_lift]
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [logDeriv_apply]
    ring
  have hE0im : (E 0).im = 0 := by rw [hE0]; simp
  have habs : |(∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I).im| ≤ Real.pi / 2 := by
    calc |(∫ t in (0 : ℝ)..T, logDeriv riemannZeta (V t) * I).im|
        = |(E T).im| := by
          rw [hIntV]
          simp only [Complex.sub_im, hE0im, sub_zero]
      _ ≤ ‖E T‖ := Complex.abs_im_le_norm (E T)
      _ ≤ E0real := hnormE
      _ = Real.log ((riemannZeta (((5 / 4 : ℝ) : ℂ))).re) := hE0_log
      _ ≤ Real.pi / 2 := by
        have hpos : 0 < (riemannZeta (((5 / 4 : ℝ) : ℂ))).re := by
          have h0 := hexpE 0
          have hV0 : V 0 = (((5 / 4 : ℝ) : ℂ)) := by dsimp only [V]; simp
          rw [hV0, hE0, ← Complex.ofReal_exp] at h0
          have hre : Real.exp E0real = (riemannZeta (((5 / 4 : ℝ) : ℂ))).re := by
            simpa [Complex.exp_ofReal_re] using congrArg Complex.re h0
          rw [← hre]; exact Real.exp_pos _
        rw [Real.log_le_iff_le_exp hpos]
        exact (zeta_five_quarters_lt_48_r8m4).le.trans
          (exp_pi_div_two_gt_48_r8m4.le)
  simpa only [V] using habs


private lemma reflection_sum_bound_linear_r8m4 (z : ℂ) (h : ℝ) (hzr : 1 / 4 ≤ z.re)
    (hzim : 700 ≤ z.im) (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) (n : ℕ) :
    |(∑ k ∈ Finset.range (n + 1),
      -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) := by
  set y : ℝ := z.im with hydef
  have hy : 700 ≤ y := hzim
  have hypos : 0 < y := by linarith
  have hterm (k : ℕ) :
      |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
        (3 / 2 : ℝ) * (h ^ 2 / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := by
    have hb := log_im_term_bound z h hzr hzim hh0 hh k
    have hnorm : ‖(h : ℂ) ^ 2 / (z + k) ^ 2‖ =
        h ^ 2 / ‖z + k‖ ^ 2 := by
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hden : ‖z + k‖ ^ 2 = (z.re + k) ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [pow_two]
    rw [hnorm, hden] at hb
    have hden_ge : ((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 ≤ (z.re + k) ^ 2 + z.im ^ 2 := by
      have hx : (k : ℝ) + 1 / 4 ≤ z.re + k := by linarith
      have hx2 : ((k : ℝ) + 1 / 4) ^ 2 ≤ (z.re + k) ^ 2 :=
        (sq_le_sq₀ (by positivity) (by linarith)).mpr hx
      have hyy : y = z.im := rfl
      rw [hyy]; linarith
    have hdpos : 0 < ((k : ℝ) + 1 / 4) ^ 2 + y ^ 2 := by positivity
    have hfrac : h ^ 2 / ((z.re + k) ^ 2 + z.im ^ 2) ≤
        h ^ 2 / (((k : ℝ) + 1 / 4) ^ 2 + y ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg h) hdpos hden_ge
    rw [Complex.neg_im, abs_neg]
    exact hb.2.trans (mul_le_mul_of_nonneg_left hfrac (by norm_num))
  have hsum_abs : |(∑ k ∈ Finset.range (n + 1),
      -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      ∑ k ∈ Finset.range (n + 1),
        |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| := by
    rw [← Complex.imCLM_apply, map_sum]
    exact Finset.abs_sum_le_sum_abs _ _
  refine hsum_abs.trans ?_
  have hsum_term : ∑ k ∈ Finset.range (n + 1),
      |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)).im| ≤
      (3 / 2 : ℝ) * h ^ 2 *
        (1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
    rw [Finset.sum_range_succ']
    have h0 : |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + 0) ^ 2)).im| ≤
        (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) := by
      have ht := hterm 0
      have hfrac0 : h ^ 2 / ((((0 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2) ≤ h ^ 2 / y ^ 2 := by
        apply div_le_div_of_nonneg_left (sq_nonneg h) (by positivity : (0 : ℝ) < y ^ 2)
        have hq : 0 ≤ (((0 : ℕ) : ℝ) + 1 / 4) ^ 2 := sq_nonneg _
        linarith
      have hle := ht.trans (mul_le_mul_of_nonneg_left hfrac0 (by norm_num : (0 : ℝ) ≤ 3 / 2))
      have heq : (3 / 2 : ℝ) * (h ^ 2 / y ^ 2) = (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) := by
        field_simp [hypos.ne']
      linarith
    have htail : ∑ i ∈ Finset.range n,
        |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + (i + 1 : ℕ)) ^ 2)).im| ≤
        (3 / 2 : ℝ) * h ^ 2 *
          ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have ht := hterm (i + 1)
      have hle : h ^ 2 / ((((i + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2) ≤
          h ^ 2 / (((i : ℝ) + 1) ^ 2 + y ^ 2) := by
        apply div_le_div_of_nonneg_left (sq_nonneg h) (by positivity)
        have hcast : (((i + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        have hi0 : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
        nlinarith
      have hle' := ht.trans (mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3 / 2))
      calc |(-Complex.log (1 - (h : ℂ) ^ 2 / (z + (i + 1 : ℕ)) ^ 2)).im|
          ≤ (3 / 2 : ℝ) * (h ^ 2 / ((((i + 1 : ℕ) : ℝ) + 1 / 4) ^ 2 + y ^ 2)) := ht
        _ ≤ (3 / 2 : ℝ) * (h ^ 2 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 3 / 2)
        _ = (3 / 2 : ℝ) * h ^ 2 * (1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
              field_simp
    have hle := add_le_add htail h0
    have hR : (3 / 2 : ℝ) * h ^ 2 *
          (∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) +
        (3 / 2 : ℝ) * h ^ 2 * (1 / y ^ 2) =
        (3 / 2 : ℝ) * h ^ 2 *
          (1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2)) := by
      rw [mul_add, add_comm]
    rw [hR] at hle
    simpa only [Nat.cast_zero, add_zero] using hle
  refine hsum_term.trans ?_
  have hanti : AntitoneOn (fun t : ℝ => 1 / (t ^ 2 + y ^ 2)) (Icc (0 : ℝ) (0 + (n : ℝ))) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha.1
    have hb0 : 0 ≤ b := hb.1
    have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hd1 : 0 < a ^ 2 + y ^ 2 := by positivity
    have hd2 : 0 < b ^ 2 + y ^ 2 := by positivity
    have hd12 : a ^ 2 + y ^ 2 ≤ b ^ 2 + y ^ 2 := by linarith
    exact one_div_le_one_div_of_le hd1 hd12
  have hsum_int : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤
      ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) := by
    have h := hanti.sum_le_integral (x₀ := 0) (a := n)
    simpa [zero_add, one_div] using h
  have hint_val : ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) ≤ Real.pi / (2 * y) := by
    have h1 : ∫ x in (0 : ℝ)..(n : ℝ), 1 / (x ^ 2 + y ^ 2) =
        ∫ x in (0 : ℝ)..(n : ℝ), (y ^ 2 + x ^ 2)⁻¹ := by
      apply intervalIntegral.integral_congr
      intro x _
      change 1 / (x ^ 2 + y ^ 2) = (y ^ 2 + x ^ 2)⁻¹
      rw [inv_eq_one_div]
      congr 1
      ring
    rw [h1, integral_inv_sq_add_sq hypos.ne']
    have hval : ((0 : ℝ) / y) = 0 := by simp
    rw [hval, Real.arctan_zero, sub_zero]
    have harctan : Real.arctan ((n : ℝ) / y) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hle2 : y⁻¹ * Real.arctan ((n : ℝ) / y) ≤ y⁻¹ * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_left harctan (inv_nonneg.mpr hypos.le)
    refine hle2.trans ?_
    rw [show y⁻¹ * (Real.pi / 2) = Real.pi / (2 * y) by field_simp [hypos.ne'] ]
  have hsum_le : ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤ Real.pi / (2 * y) :=
    hsum_int.trans hint_val
  have hmul := mul_le_mul_of_nonneg_left
    (show 1 / y ^ 2 + ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) ^ 2 + y ^ 2) ≤
      1 / y ^ 2 + Real.pi / (2 * y) by linarith [hsum_le])
    (show (0 : ℝ) ≤ (3 / 2) * h ^ 2 by positivity)
  exact hmul

private theorem Gamma_reflection_phase_bound_linear_r8m4 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    ∃ θ : ℝ, |θ| ≤ (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) ∧
      Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 =
        (‖Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2‖ : ℂ) *
          Complex.exp ((θ : ℂ) * I) := by
  have hz : z.im ≠ 0 := by linarith
  let B : ℝ := (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im))
  let P : ℕ → ℂ := fun n => ∏ k ∈ Finset.range (n + 1),
    (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)⁻¹
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.range (n + 1),
    -Complex.log (1 - (h : ℂ) ^ 2 / (z + k) ^ 2)
  let θn : ℕ → ℝ := fun n => (S n).im
  have hθn : ∀ n, θn n ∈ Icc (-B) B :=
    fun n => abs_le.mp (reflection_sum_bound_linear_r8m4 z h hc hy hh0 hh n)
  obtain ⟨θ, hθ, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hθn
  have hne (k : ℕ) : 1 - (h : ℂ) ^ 2 / (z + k) ^ 2 ≠ 0 := by
    have hzn : z + k ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have hzp : z + k + h ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have hzm : z + k - h ≠ 0 := by intro he; exact hz (by simpa using congrArg Complex.im he)
    have heq : 1 - (h : ℂ) ^ 2 / (z + k) ^ 2 =
        ((z + k + h) * (z + k - h)) / (z + k) ^ 2 := by
      field_simp [hzn]
      ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero hzp hzm) (pow_ne_zero _ hzn)
  have hexp (n : ℕ) : Complex.exp (S n) = P n := by
    dsimp only [S, P]
    rw [Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro k hk
    rw [Complex.exp_neg, Complex.exp_log (hne k)]
  have hpolar (n : ℕ) : P n = (‖P n‖ : ℂ) * Complex.exp ((θn n : ℂ) * I) := by
    rw [← hexp n, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact (Complex.re_add_im (S n)).symm
  have hP := (Gamma_reflected_ratio_tendsto z h hz).comp hφ.tendsto_atTop
  have hnorm := (Complex.continuous_ofReal.tendsto _).comp hP.norm
  have hphase := ((Complex.continuous_ofReal.tendsto _).comp hlim).mul_const I
  have hphaseExp := (Complex.continuous_exp.tendsto _).comp hphase
  have hpolarLim := hnorm.mul hphaseExp
  have heq := tendsto_nhds_unique hP (hpolarLim.congr'
    (Eventually.of_forall (fun n => (hpolar (φ n)).symm)))
  exact ⟨θ, by simpa only [B] using abs_le.mpr hθ, heq⟩

private theorem Gamma_reflection_arg_bound_linear_r8m4 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im)
    (hh0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    |Complex.arg (Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2)| ≤
      (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) := by
  obtain ⟨θ, hθ, heq⟩ := Gamma_reflection_phase_bound_linear_r8m4 z h hc hy hh0 hh
  have hz : z.im ≠ 0 := by linarith
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
  have hΓm : Complex.Gamma (z - h) ≠ 0 := by simpa [sub_eq_add_neg] using hΓ (-h)
  have hratio : Complex.Gamma (z + h) * Complex.Gamma (z - h) / Complex.Gamma z ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (hΓ h) hΓm) (pow_ne_zero _ hΓ0)
  have hB_lt : (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) < Real.pi := by
    have hz2 : (1 : ℝ) ≤ z.im := by linarith
    have hsq : h ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := (sq_le_sq₀ hh0 (by norm_num)).mpr hh
    have hinv : 1 / z.im ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hpi : Real.pi / (2 * z.im) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_lt_four]
    have h12 : 1 / z.im ^ 2 + Real.pi / (2 * z.im) ≤ 2 := by linarith
    have hmul : h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) ≤
        (3 / 8 : ℝ) ^ 2 * 2 :=
      mul_le_mul hsq h12 (by positivity) (by norm_num)
    nlinarith [hmul, Real.pi_gt_three]
  have hlog := Complex.log_exp (x := (θ : ℂ) * I)
    (by simp; have ht := (abs_le.mp hθ).1; linarith [hB_lt])
    (by simp; have ht := (abs_le.mp hθ).2; linarith [hB_lt])
  have harg : Complex.arg (Complex.exp ((θ : ℂ) * I)) = θ := by
    rw [← Complex.log_im, hlog]
    simp
  rw [heq, Complex.arg_real_mul _ (norm_pos_iff.mpr hratio), harg]
  exact hθ

private theorem Gamma_reflection_integral_bound_linear_r8m4 (z : ℂ) (h : ℝ)
    (hc : 1 / 4 ≤ z.re) (hy : 700 ≤ z.im) (h0 : 0 ≤ h) (hh : h ≤ 3 / 8) :
    |∫ t in (0 : ℝ)..h,
        (Complex.digamma (z + t) - Complex.digamma (z - t)).im| ≤
      (3 / 2 : ℝ) * h ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) := by
  have hz : z.im ≠ 0 := by linarith
  have hpole (t : ℝ) : ∀ n : ℕ, z + t ≠ -(n : ℂ) := by
    intro n he
    exact hz (by simpa using congrArg Complex.im he)
  have hΓ (t : ℝ) : Complex.Gamma (z + t) ≠ 0 := Complex.Gamma_ne_zero (hpole t)
  have hD (t : ℝ) : DifferentiableAt ℂ Complex.Gamma (z + t) :=
    Complex.differentiableAt_Gamma _ (hpole t)
  have hΓ0 : Complex.Gamma z ≠ 0 := by simpa using hΓ 0
  have hΓm (t : ℝ) : Complex.Gamma (z - t) ≠ 0 := by
    simpa [sub_eq_add_neg] using hΓ (-t)
  let R : ℝ → ℂ := fun t => Complex.Gamma (z + t) * Complex.Gamma (z - t) / Complex.Gamma z ^ 2
  have hRn (t : ℝ) : R t ≠ 0 :=
    div_ne_zero (mul_ne_zero (hΓ t) (hΓm t)) (pow_ne_zero _ hΓ0)
  have hRslit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) : R t ∈ Complex.slitPlane :=
    Gamma_reflection_slitPlane_sharp z t hc hy ht.1 (ht.2.trans hh)
  have hdR (t : ℝ) : HasDerivAt R
      (R t * (Complex.digamma (z + t) - Complex.digamma (z - t))) t := by
    have hp := ((hD t).hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_add z)).comp_ofReal
    have hDm : DifferentiableAt ℂ Complex.Gamma (z - t) := by
      simpa [sub_eq_add_neg] using hD (-t)
    have hm := (hDm.hasDerivAt.comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).const_sub z)).comp_ofReal
    have hd := (hp.mul hm).div_const (Complex.Gamma z ^ 2)
    convert hd using 1 <;>
      simp only [R, Function.comp_def, mul_one, mul_neg_one, Complex.digamma_def, logDeriv]
    · funext u
      simp only [Pi.mul_apply]
    · simp only [Pi.div_apply]
      field_simp [hΓ t, hΓm t, hΓ0]
      ring
  have hlogd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) h) :
      HasDerivAt (fun t => Complex.log (R t))
        (Complex.digamma (z + t) - Complex.digamma (z - t)) t := by
    have hd := (hdR t).clog_real (hRslit t ht)
    simpa only [mul_div_cancel_left₀ _ (hRn t)] using hd
  have hlogc : ContinuousOn (fun t => Complex.log (R t)) (Icc (0 : ℝ) h) :=
    fun t ht => ((hdR t).continuousAt.clog (hRslit t ht)).continuousWithinAt
  have hA (t : ℝ) : AnalyticAt ℂ Complex.Gamma (z + t) :=
    (Meromorphic.Gamma (z + t)).analyticAt (hD t).continuousAt
  have hψ (t : ℝ) : ContinuousAt Complex.digamma (z + t) := by
    simpa only [Complex.digamma_def, logDeriv] using
      (hA t).deriv.continuousAt.div (hA t).continuousAt (hΓ t)
  have hpcont : Continuous (fun t : ℝ => Complex.digamma (z + t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hψ t).comp (f := fun u : ℝ => z + (u : ℂ)) (by fun_prop)
  have hmcont : Continuous (fun t : ℝ => Complex.digamma (z - t)) := by
    simpa only [Function.comp_def, sub_eq_add_neg, Complex.ofReal_neg] using hpcont.comp (continuous_neg : Continuous fun t : ℝ => -t)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 hlogc
    (fun t ht => hlogd t ⟨ht.1.le, ht.2.le⟩) ((hpcont.sub hmcont).intervalIntegrable 0 h)
  have hR0 : R 0 = 1 := by
    dsimp only [R]
    simp only [Complex.ofReal_zero, add_zero, sub_zero]
    field_simp [hΓ0]
  rw [hR0, Complex.log_one, sub_zero] at hi
  have him := congrArg Complex.im hi
  rw [Complex.log_im] at him
  have hcontF : ContinuousOn (fun t : ℝ =>
      Complex.digamma (z + (t : ℂ)) - Complex.digamma (z - (t : ℂ)))
      (Set.uIcc (0 : ℝ) h) :=
    (hpcont.sub hmcont).continuousOn
  have hrewrite : (∫ t in (0 : ℝ)..h,
      (Complex.digamma (z + (t : ℂ)) - Complex.digamma (z - (t : ℂ))).im) =
      (∫ t in (0 : ℝ)..h,
        Complex.digamma (z + (t : ℂ)) - Complex.digamma (z - (t : ℂ))).im := by
    have hint := Complex.imCLM.intervalIntegral_comp_comm
      (f := fun t : ℝ => Complex.digamma (z + (t : ℂ)) - Complex.digamma (z - (t : ℂ)))
      (μ := volume) (a := (0 : ℝ)) (b := h) hcontF.intervalIntegrable
    simpa using hint
  rw [hrewrite, him]
  exact Gamma_reflection_arg_bound_linear_r8m4 z h hc hy h0 hh


private theorem Gamma_reflection_parameter_bound_linear_r8m4
    (T δ : ℝ) (hT : 1400 ≤ T) (hδ : 0 ≤ δ) (hδmax : δ ≤ 3 / 4) :
    |∫ t in (0 : ℝ)..(δ / 2),
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
      Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im| ≤
      1 / T := by
  let z : ℂ := ((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hzre : (1 / 4 : ℝ) ≤ z.re := by simp [z]
  have hzim : (700 : ℝ) ≤ z.im := by simp [z]; linarith
  have h := Gamma_reflection_integral_bound_linear_r8m4 z (δ / 2) hzre hzim
    (by positivity) (by linarith)
  have hzinteq : z = (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := rfl
  refine h.trans ?_
  have hT0 : 0 < T := by linarith
  have hh2 : (δ / 2) ^ 2 ≤ (3 / 8) ^ 2 := by
    have hδ2 : δ / 2 ≤ 3 / 8 := by linarith
    have hδ0 : 0 ≤ δ / 2 := by positivity
    exact (sq_le_sq₀ hδ0 (by norm_num)).mpr hδ2
  have hzimT : z.im = T / 2 := by simp [z]
  have h4 : 4 / T ^ 2 ≤ (4 / 1400) / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith
  have hsumle : 4 / T ^ 2 + Real.pi / T ≤ (4 / 1400 + Real.pi) / T := by
    have h := add_le_add_right h4 (Real.pi / T)
    have heq : (4 / 1400) / T + Real.pi / T = (4 / 1400 + Real.pi) / T := by
      field_simp [hT0.ne']
    linarith
  have hfirst : (1 : ℝ) / z.im ^ 2 = 4 / T ^ 2 := by
    rw [hzimT]
    field_simp [hT0.ne']
    norm_num
  have hsecond : Real.pi / (2 * z.im) = Real.pi / T := by
    rw [hzimT]
    field_simp [hT0.ne']
  have hmul : (3 / 2 : ℝ) * (δ / 2) ^ 2 * (1 / z.im ^ 2 + Real.pi / (2 * z.im)) ≤
      (3 / 2 : ℝ) * ((3 / 8) ^ 2) * ((4 / 1400 + Real.pi) / T) := by
    rw [hfirst, hsecond]
    calc (3 / 2 : ℝ) * (δ / 2) ^ 2 * (4 / T ^ 2 + Real.pi / T)
        = ((3 / 2 : ℝ) * (δ / 2) ^ 2) * (4 / T ^ 2 + Real.pi / T) := by ring
      _ ≤ ((3 / 2 : ℝ) * ((3 / 8) ^ 2)) * (4 / T ^ 2 + Real.pi / T) := by
          exact mul_le_mul_of_nonneg_right (by nlinarith [hh2]) (by positivity)
      _ ≤ ((3 / 2 : ℝ) * ((3 / 8) ^ 2)) * ((4 / 1400 + Real.pi) / T) := by
          exact mul_le_mul_of_nonneg_left hsumle (by positivity)
  refine hmul.trans ?_
  have hconst : (3 / 2 : ℝ) * ((3 / 8) ^ 2) * (4 / 1400 + Real.pi) ≤ 1 := by
    nlinarith [Real.pi_lt_d2]
  have hdiv := div_le_div_of_nonneg_right hconst hT0.le
  have hone : (3 / 2 : ℝ) * ((3 / 8) ^ 2) * ((4 / 1400 + Real.pi) / T) =
      ((3 / 2 : ℝ) * ((3 / 8) ^ 2) * (4 / 1400 + Real.pi)) / T := by ring
  rw [hone]
  simpa only [one_div] using hdiv

private lemma arg_pair_line_r8m4 (a T : ℝ) (hT : 0 < T) :
    Complex.arg ((a : ℂ) + (T : ℂ) * I) + Complex.arg (((-a : ℝ) : ℂ) + (T : ℂ) * I) =
      Real.pi := by
  let z : ℂ := (a : ℂ) + (T : ℂ) * I
  have hzim : z.im = T := by simp [z]
  have hneg : (((-a : ℝ) : ℂ) + (T : ℂ) * I) = -(starRingEnd ℂ z) := by
    apply Complex.ext
    · simp [z]
    · simp [z, hzim]
  rw [hneg]
  have hargne : Complex.arg z ≠ Real.pi := by
    intro h
    have hh := (Complex.arg_eq_pi_iff.mp h).2
    rw [hzim] at hh
    linarith
  have hconj_neg : (starRingEnd ℂ z).im < 0 := by
    simp only [Complex.conj_im, hzim]
    linarith
  have hconj : Complex.arg (starRingEnd ℂ z) = - Complex.arg z := by
    rw [Complex.arg_conj, ite_eq_right_iff.mpr (fun h => absurd h hargne)]
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hconj_neg, hconj]
  ring

private theorem xi_reflection_r8m4 (s : ℂ) :
    ((1 - s) * ((1 - s) - 1) * completedRiemannZeta₀ (1 - s) + 1) / 2 =
      (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  rw [completedRiemannZeta₀_one_sub]
  ring

private theorem xi_conj_r8m4 (s : ℂ) :
    ((starRingEnd ℂ s) * ((starRingEnd ℂ s) - 1) * completedRiemannZeta₀ (starRingEnd ℂ s) + 1) / 2 =
      starRingEnd ℂ ((s * (s - 1) * completedRiemannZeta₀ s + 1) / 2) := by
  have h₀ (z : ℂ) : completedRiemannZeta₀ z =
      completedRiemannZeta z + 1 / z + 1 / (1 - z) := by
    rw [completedRiemannZeta_eq]
    ring
  simp only [h₀, completedRiemannZeta_conj, map_add, map_mul, map_sub, map_div₀, map_one,
    map_ofNat, map_zero, map_neg, map_inv₀]

private theorem xi_eq_inline_gen_r8m4 {s : ℂ} (hre : -2 < s.re) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 =
      s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) * riemannZeta s := by
  have hΓ : Complex.Gamma (s / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun n hn => ?_
    cases n with
    | zero =>
      have hh : s / 2 = 0 := by simpa using hn
      exact h0 ((div_eq_zero_iff.mp hh).resolve_right (by norm_num))
    | succ n =>
      have hh := congrArg Complex.re hn
      simp only [div_ofNat_re, neg_re, add_re, natCast_re, Nat.cast_succ, one_re] at hh
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      linarith
  have hπ : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  rw [riemannZeta_eq_completedRiemannZeta₀ h0]
  have h' : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  field_simp
  ring

private theorem analyticOnNhd_digamma_upper_r8m4 :
    AnalyticOnNhd ℂ Complex.digamma {z : ℂ | 0 < z.im} := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.im} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z (fun m h => ?_)).differentiableWithinAt
    have him := congrArg Complex.im h
    have him' : z.im = 0 := by simpa using him
    have hzpos : 0 < z.im := by simpa using hz
    linarith
  have ha : AnalyticOnNhd ℂ Complex.Gamma {z : ℂ | 0 < z.im} := hd.analyticOnNhd hU
  have hfun : Complex.digamma = deriv Complex.Gamma / Complex.Gamma := by
    funext z; rw [Complex.digamma_def, logDeriv_apply, Pi.div_apply]
  rw [hfun]
  refine ha.deriv.div ha ?_
  intro z hz
  apply Complex.Gamma_ne_zero
  intro m h
  have him := congrArg Complex.im h
  have him' : z.im = 0 := by simpa using him
  have hzpos : 0 < z.im := by simpa using hz
  linarith

private theorem continuousOn_digamma_upper_r8m4 :
    ContinuousOn Complex.digamma {z : ℂ | 0 < z.im} :=
  analyticOnNhd_digamma_upper_r8m4.continuousOn

private lemma integral_im_on_s3_r8m4 {F : ℝ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).im = (∫ y in a..b, F y).im := by
  have h := Complex.imCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private lemma integral_re_on_s3_r8m4 {F : ℝ → ℂ} {a b : ℝ}
    (hF : ContinuousOn F (Set.uIcc a b)) :
    ∫ y in a..b, (F y).re = (∫ y in a..b, F y).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (f := F) (μ := volume) (a := a) (b := b)
    hF.intervalIntegrable
  simpa using h

private lemma intervalIntegrable_Icc_s3_r8m4 {F : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (h : ContinuousOn F (Set.Icc a b)) : IntervalIntegrable F volume a b := by
  have h' : ContinuousOn F (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab]
  exact h'.intervalIntegrable

private theorem gamma_phase_second_diff_r8m4 (T δ : ℝ) (hT0 : 0 < T)
    (hδ0 : 0 ≤ δ) (hδmax : δ ≤ 3 / 4) (gG : ℝ → ℂ)
    (hgGcont : ContinuousOn gG (Set.Icc (-1 / 4 : ℝ) (5 / 4)))
    (hgGexp : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (gG σ) = Complex.Gamma (((σ : ℂ) + (T : ℂ) * I) / 2)) :
    (gG (1 / 2 + δ) + gG (1 / 2 - δ) - 2 * gG (1 / 2)).im =
      ∫ t in (0 : ℝ)..(δ / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
          Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im := by
  classical
  let sFun : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * I
  let F : ℝ → ℂ := fun σ => Complex.Gamma ((sFun σ) / 2)
  let psiH : ℝ → ℂ := fun σ => Complex.digamma ((sFun σ) / 2)
  let Q : ℝ → ℂ := fun x => Complex.digamma (((x : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I)
  have hpsi_cont_I : ContinuousOn psiH (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    have hc : ContinuousOn (fun σ : ℝ => (sFun σ) / 2) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
      dsimp only [sFun]; fun_prop
    refine continuousOn_digamma_upper_r8m4.comp hc ?_
    intro σ hσ
    show 0 < ((sFun σ) / 2).im
    have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
    rw [hre]; positivity
  have hF_cont_I : ContinuousOn F (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hz : ∀ m : ℕ, ((sFun σ) / 2) ≠ -(m : ℂ) := by
      intro m h
      have him := congrArg Complex.im h
      have him' : ((sFun σ) / 2).im = 0 := by simpa using him
      have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
      rw [hre] at him'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hline : ContinuousAt (fun u : ℝ => (sFun u) / 2) σ := by
      dsimp only [sFun]; fun_prop
    have hcomp := ((Complex.differentiableAt_Gamma _ hz).continuousAt).comp
      (f := fun u : ℝ => (sFun u) / 2) (x := σ) hline
    simpa [F, Function.comp_def] using hcomp.continuousWithinAt
  have hF_ne : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), F σ ≠ 0 := by
    intro σ hσ
    have hz : ∀ m : ℕ, ((sFun σ) / 2) ≠ -(m : ℂ) := by
      intro m h
      have him := congrArg Complex.im h
      have him' : ((sFun σ) / 2).im = 0 := by simpa using him
      have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
      rw [hre] at him'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact Complex.Gamma_ne_zero hz
  have hderivF : ∀ σ ∈ Set.Ioo (-1 / 4 : ℝ) (5 / 4),
      HasDerivAt F (((1 / 2 : ℂ) * psiH σ) * F σ) σ := by
    intro σ hσ
    have hz : ∀ m : ℕ, ((sFun σ) / 2) ≠ -(m : ℂ) := by
      intro m h
      have him := congrArg Complex.im h
      have him' : ((sFun σ) / 2).im = 0 := by simpa using him
      have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
      rw [hre] at him'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hline : HasDerivAt (fun u : ℝ => (sFun u) / 2) (1 / 2 : ℂ) σ := by
      have hC : HasDerivAt (fun u : ℂ => (u + (T : ℂ) * I) / 2) (1 / 2 : ℂ) (σ : ℂ) := by
        have := ((hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)).div_const (2 : ℂ)
        convert this using 1
        funext u
        simp only [id_eq]
      simpa [sFun] using hC.comp_ofReal
    have hcomp := ((Complex.differentiableAt_Gamma _ hz).hasDerivAt).comp
      (h := fun u : ℝ => (sFun u) / 2) (x := σ) hline
    have hGne : Complex.Gamma ((sFun σ) / 2) ≠ 0 := Complex.Gamma_ne_zero hz
    convert hcomp using 1
    · rfl
    · dsimp only [psiH]
      rw [show Complex.digamma ((sFun σ) / 2) =
        deriv Complex.Gamma ((sFun σ) / 2) / Complex.Gamma ((sFun σ) / 2) from by
          rw [Complex.digamma_def, logDeriv_apply] ]
      field_simp [hGne]
      ring
  have hInterval : ∀ a b : ℝ, (-1 / 4 : ℝ) ≤ a → a ≤ b → b ≤ 5 / 4 →
      (∫ σ in a..b, (1 / 2 : ℂ) * psiH σ) = gG b - gG a := by
    intro a b ha hab hb
    have hcontLog : ContinuousOn gG (Set.Icc a b) :=
      hgGcont.mono (Set.Icc_subset_Icc ha hb)
    have hfder : ∀ σ ∈ Set.Ioo a b,
        HasDerivAt F (((1 / 2 : ℂ) * psiH σ) * F σ) σ := by
      intro σ hσ
      exact hderivF σ ⟨lt_of_le_of_lt ha hσ.1, lt_of_lt_of_le hσ.2 hb⟩
    have hexp_ab : ∀ σ ∈ Set.Icc a b, Complex.exp (gG σ) = F σ := by
      intro σ hσ
      exact hgGexp σ ⟨le_trans ha hσ.1, le_trans hσ.2 hb⟩
    have hcont_num : ContinuousOn (fun σ : ℝ => ((1 / 2 : ℂ) * psiH σ) * F σ) (Set.Icc a b) :=
      ((continuousOn_const.mul (hpsi_cont_I.mono (Set.Icc_subset_Icc ha hb))).mul
        (hF_cont_I.mono (Set.Icc_subset_Icc ha hb)))
    have hFne_ab : ∀ σ ∈ Set.Icc a b, F σ ≠ 0 := by
      intro σ hσ
      exact hF_ne σ ⟨le_trans ha hσ.1, le_trans hσ.2 hb⟩
    have hint : IntervalIntegrable
        (fun σ : ℝ => (((1 / 2 : ℂ) * psiH σ) * F σ) / F σ) volume a b := by
      have hcont : ContinuousOn
          (fun σ : ℝ => (((1 / 2 : ℂ) * psiH σ) * F σ) / F σ) (Set.Icc a b) :=
        hcont_num.div (hF_cont_I.mono (Set.Icc_subset_Icc ha hb)) hFne_ab
      exact intervalIntegrable_Icc_s3_r8m4 hab hcont
    have hlift := Backlund585.integral_log_lift585 (a := a) (b := b) hab hcontLog hfder hexp_ab hint
    have hcongr : (∫ σ in a..b, ((((1 / 2 : ℂ) * psiH σ) * F σ) / F σ)) =
        ∫ σ in a..b, (1 / 2 : ℂ) * psiH σ := by
      apply intervalIntegral.integral_congr
      intro σ hσ
      have hσI := Set.mem_Icc.mp (by
        have h' : σ ∈ Set.Icc a b := by simpa [Set.uIcc_of_le hab] using hσ
        exact h')
      field_simp [hFne_ab σ hσI]
    rw [hcongr] at hlift
    exact hlift
  have hpsi_interval : ∀ a b : ℝ, (-1 / 4 : ℝ) ≤ a → a ≤ b → b ≤ 5 / 4 →
      ((∫ σ in a..b, (1 / 2 : ℂ) * psiH σ).im) =
        ∫ σ in a..b, ((1 / 2 : ℂ) * psiH σ).im := by
    intro a b ha hab hb
    have hcont : ContinuousOn (fun σ : ℝ => (1 / 2 : ℂ) * psiH σ) (Set.uIcc a b) := by
      have hc : ContinuousOn (fun σ : ℝ => (1 / 2 : ℂ) * psiH σ) (Set.Icc a b) :=
        continuousOn_const.mul (hpsi_cont_I.mono (Set.Icc_subset_Icc ha hb))
      rwa [Set.uIcc_of_le hab]
    exact (integral_im_on_s3_r8m4 hcont).symm
  have hplus_im : (gG (1 / 2 + δ) - gG (1 / 2)).im =
      ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), ((1 / 2 : ℂ) * psiH σ).im := by
    have h1 := hInterval (1 / 2) (1 / 2 + δ) (by norm_num) (by linarith) (by linarith)
    have h2 := hpsi_interval (1 / 2) (1 / 2 + δ) (by norm_num) (by linarith) (by linarith)
    calc (gG (1 / 2 + δ) - gG (1 / 2)).im
        = (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), (1 / 2 : ℂ) * psiH σ).im := by
          rw [← h1]
      _ = _ := h2
  have hminus_im : (gG (1 / 2) - gG (1 / 2 - δ)).im =
      ∫ σ in (1 / 2 - δ)..(1 / 2), ((1 / 2 : ℂ) * psiH σ).im := by
    have h1 := hInterval (1 / 2 - δ) (1 / 2)
      (by linarith [hδmax]) (by linarith) (by norm_num)
    have h2 := hpsi_interval (1 / 2 - δ) (1 / 2)
      (by linarith [hδmax]) (by linarith) (by norm_num)
    calc (gG (1 / 2) - gG (1 / 2 - δ)).im
        = (∫ σ in (1 / 2 - δ)..(1 / 2), (1 / 2 : ℂ) * psiH σ).im := by
          rw [← h1]
      _ = _ := h2
  have htrans : ∀ a b : ℝ,
      ∫ σ in a..b, ((1 / 2 : ℂ) * psiH σ).im = ∫ x in a / 2..b / 2, (Q x).im := by
    intro a b
    have hpt : ∀ σ : ℝ, ((1 / 2 : ℂ) * psiH σ).im = (1 / 2) * (Q (σ / 2)).im := by
      intro σ
      have harg : (sFun σ) / 2 = (((σ / 2 : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I := by
        dsimp only [sFun]; push_cast; ring
      dsimp only [psiH, Q]
      rw [harg]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        Complex.one_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_div,
        Complex.ofReal_ofNat, zero_mul, mul_zero, sub_zero, zero_add, add_zero, one_mul]
      ring
    have h1 : ∫ σ in a..b, ((1 / 2 : ℂ) * psiH σ).im =
        ∫ σ in a..b, (1 / 2) * (Q (σ / 2)).im := by
      apply intervalIntegral.integral_congr; intro σ _; exact hpt σ
    rw [h1, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_div (f := fun x : ℝ => (Q x).im) (a := a) (b := b)
      (c := (2 : ℝ)) (by norm_num)]
    simp only [smul_eq_mul]
    ring
  have hsplit_target :
      (∫ t in (0 : ℝ)..(δ / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
          Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im) =
      (∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 + t)).im) -
        ∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 - t)).im := by
    have hpt : ∀ t : ℝ,
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
          Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im =
        (Q (1 / 4 + t)).im - (Q (1 / 4 - t)).im := by
      intro t
      have h1 : (((1 / 4 + t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I =
          ((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ) := by push_cast; ring
      have h2 : (((1 / 4 - t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I =
          ((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ) := by push_cast; ring
      dsimp only [Q]
      rw [h1, h2, Complex.sub_im]
    have hint1 : IntervalIntegrable (fun t : ℝ => (Q (1 / 4 + t)).im) volume 0 (δ / 2) := by
      have hcont : ContinuousOn (fun t : ℝ => (Q (1 / 4 + t)).im) (Set.uIcc 0 (δ / 2)) := by
        have hc : ContinuousOn (fun t : ℝ => Q (1 / 4 + t)) (Set.uIcc 0 (δ / 2)) := by
          refine continuousOn_digamma_upper_r8m4.comp ?_ ?_
          · have : Continuous (fun t : ℝ => (((1 / 4 + t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := by
              fun_prop
            exact this.continuousOn
          · intro t ht
            show 0 < ((((1 / 4 + t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I).im
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add]
            positivity
        exact Complex.continuous_im.comp_continuousOn hc
      exact hcont.intervalIntegrable
    have hint2 : IntervalIntegrable (fun t : ℝ => (Q (1 / 4 - t)).im) volume 0 (δ / 2) := by
      have hcont : ContinuousOn (fun t : ℝ => (Q (1 / 4 - t)).im) (Set.uIcc 0 (δ / 2)) := by
        have hc : ContinuousOn (fun t : ℝ => Q (1 / 4 - t)) (Set.uIcc 0 (δ / 2)) := by
          refine continuousOn_digamma_upper_r8m4.comp ?_ ?_
          · have : Continuous (fun t : ℝ => (((1 / 4 - t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I) := by
              fun_prop
            exact this.continuousOn
          · intro t ht
            show 0 < ((((1 / 4 - t : ℝ)) : ℂ) + ((T / 2 : ℝ) : ℂ) * I).im
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
              Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add]
            positivity
        exact Complex.continuous_im.comp_continuousOn hc
      exact hcont.intervalIntegrable
    rw [intervalIntegral.integral_congr (fun t _ => hpt t), intervalIntegral.integral_sub hint1 hint2]
  have hplus_Q : ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), ((1 / 2 : ℂ) * psiH σ).im =
      ∫ x in (1 / 4 : ℝ)..(1 / 4 + δ / 2), (Q x).im := by
    rw [htrans (1 / 2) (1 / 2 + δ)]
    congr 1
    · norm_num
    · ring
  have hminus_Q : ∫ σ in (1 / 2 - δ)..(1 / 2), ((1 / 2 : ℂ) * psiH σ).im =
      ∫ x in (1 / 4 - δ / 2)..(1 / 4), (Q x).im := by
    rw [htrans (1 / 2 - δ) (1 / 2)]
    congr 1
    · ring
    · norm_num
  have hfirst_shift : (∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 + t)).im) =
      ∫ x in (1 / 4 : ℝ)..(1 / 4 + δ / 2), (Q x).im := by
    have h := intervalIntegral.integral_comp_add_right (f := fun x : ℝ => (Q x).im)
      (a := (0 : ℝ)) (b := δ / 2) (d := 1 / 4)
    simpa only [zero_add, add_comm] using h
  have hsecond_shift : (∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 - t)).im) =
      ∫ x in (1 / 4 - δ / 2)..(1 / 4), (Q x).im := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => (Q x).im)
      (a := (0 : ℝ)) (b := δ / 2) (d := 1 / 4)
    simpa only [zero_sub, sub_zero] using h
  calc (gG (1 / 2 + δ) + gG (1 / 2 - δ) - 2 * gG (1 / 2)).im
      = (gG (1 / 2 + δ) - gG (1 / 2)).im - (gG (1 / 2) - gG (1 / 2 - δ)).im := by
        simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
        norm_num
        ring
    _ = (∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), ((1 / 2 : ℂ) * psiH σ).im) -
          ∫ σ in (1 / 2 - δ)..(1 / 2), ((1 / 2 : ℂ) * psiH σ).im := by
        rw [hplus_im, hminus_im]
    _ = (∫ x in (1 / 4 : ℝ)..(1 / 4 + δ / 2), (Q x).im) -
          ∫ x in (1 / 4 - δ / 2)..(1 / 4), (Q x).im := by
        rw [hplus_Q, hminus_Q]
    _ = (∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 + t)).im) -
          ∫ t in (0 : ℝ)..(δ / 2), (Q (1 / 4 - t)).im := by
        rw [hfirst_shift, hsecond_shift]
    _ = _ := hsplit_target.symm

private lemma im_eq_int_mul_two_pi_of_exp_eq_pos_r8m4 {w : ℂ} {r : ℝ} (hr : 0 < r)
    (h : Complex.exp w = (r : ℂ)) : ∃ n : ℤ, w.im = (n : ℝ) * (2 * Real.pi) := by
  have hlog : Complex.exp ((Real.log r : ℝ) : ℂ) = (r : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hr]
  have heq := Complex.exp_eq_exp_iff_exists_int.mp (h.trans hlog.symm)
  obtain ⟨n, hn⟩ := heq
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
    Complex.intCast_re, Complex.intCast_im] at him
  norm_num at him
  rw [him]

private lemma im_eq_zero_of_continuous_int_r8m4 {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, ∃ n : ℤ, F t = (n : ℝ) * (2 * Real.pi))
    (ha : F a = 0) : ∀ t ∈ Set.Icc a b, F t = 0 := by
  intro t ht
  by_contra hne
  let H : ℝ → ℝ := fun u => F u / (2 * Real.pi)
  have hHcont : ContinuousOn H (Set.Icc a b) := hF.div_const _
  have hHint : ∀ u ∈ Set.Icc a b, ∃ n : ℤ, H u = (n : ℝ) := by
    intro u hu
    obtain ⟨n, hn⟩ := hint u hu
    refine ⟨n, ?_⟩
    dsimp only [H]
    rw [hn]
    field_simp [Real.pi_ne_zero]
  have haH : H a = 0 := by dsimp only [H]; rw [ha]; simp
  have hneH : H t ≠ 0 := by
    intro h0
    apply hne
    have : F t = H t * (2 * Real.pi) := by
      dsimp only [H]
      field_simp [Real.pi_ne_zero]
    rw [h0, zero_mul] at this
    exact this
  have hsub : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl ht.2
  have hcont_sub : ContinuousOn H (Set.Icc a t) := hHcont.mono hsub
  have ht_sub : t ∈ Set.Icc a t := ⟨ht.1, le_rfl⟩
  obtain ⟨nt, hnt⟩ := hHint t ht
  have hnt_int : H t = (nt : ℝ) := hnt
  rcases lt_or_gt_of_ne hneH with hneg | hpos
  · have hnt_le : (nt : ℝ) ≤ -1 := by
      have : nt < 0 := by
        by_contra hge
        have : (0 : ℝ) ≤ (nt : ℝ) := by exact_mod_cast le_of_not_gt hge
        linarith
      have : nt ≤ -1 := by omega
      exact_mod_cast this
    have hHt_le : H t ≤ -(1 / 2 : ℝ) := by linarith [hnt_int]
    have hbetween : (-(1 / 2 : ℝ)) ∈ Set.Icc (H t) (H a) := by
      constructor
      · linarith
      · rw [haH]; linarith
    obtain ⟨u, hu_mem, hu_val⟩ :=
      (intermediate_value_Icc' ht.1 hcont_sub) hbetween
    have hu_ab : u ∈ Set.Icc a b := hsub hu_mem
    obtain ⟨n, hn⟩ := hHint u hu_ab
    have : (n : ℝ) = -(1 / 2) := by
      rw [← hu_val, hn]
    have h2 : (n : ℤ) * 2 = -1 := by
      have hh := congrArg (fun x : ℝ => x * 2) this
      norm_num at hh
      exact_mod_cast hh
    omega
  · have hnt_ge : (1 : ℝ) ≤ (nt : ℝ) := by
      have : 0 < nt := by
        by_contra hle
        have : (nt : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hle
        linarith
      have : 1 ≤ nt := by omega
      exact_mod_cast this
    have hHt_ge : (1 / 2 : ℝ) ≤ H t := by linarith [hnt_int]
    have hbetween : (1 / 2 : ℝ) ∈ Set.Icc (H a) (H t) := by
      constructor
      · rw [haH]; linarith
      · linarith
    obtain ⟨u, hu_mem, hu_val⟩ :=
      (intermediate_value_Icc ht.1 hcont_sub) hbetween
    have hu_ab : u ∈ Set.Icc a b := hsub hu_mem
    obtain ⟨n, hn⟩ := hHint u hu_ab
    have : (n : ℝ) = 1 / 2 := by
      rw [← hu_val, hn]
    have h2 : (n : ℤ) * 2 = 1 := by
      have hh := congrArg (fun x : ℝ => x * 2) this
      norm_num at hh
      exact_mod_cast hh
    omega

theorem phase_reflection_bound_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (g : ℝ → ℂ) (hgcont : ContinuousOn g (Set.Icc (-1 / 4 : ℝ) (5 / 4)))
    (hgexp : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (g σ) = riemannZeta (((σ : ℂ) + (T : ℂ) * I))) :
    ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      |(g (1 / 2 + δ) + g (1 / 2 - δ) - 2 * g (1 / 2)).im| ≤ 1 / T := by
  classical
  have hT0 : 0 < T := by linarith
  let sFun : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * I
  let X : ℂ → ℂ := fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2
  have hs_im : ∀ σ : ℝ, (sFun σ).im = T := by intro σ; simp [sFun]
  have hs_re : ∀ σ : ℝ, (sFun σ).re = σ := by intro σ; simp [sFun]
  have hs0_ne : ∀ σ : ℝ, sFun σ ≠ 0 := by
    intro σ h
    have him := congrArg Complex.im h
    have him' : (sFun σ).im = 0 := by simpa using him
    rw [hs_im] at him'
    linarith
  have hs1_ne : ∀ σ : ℝ, sFun σ - 1 ≠ 0 := by
    intro σ h
    have him := congrArg Complex.im h
    have him' : (sFun σ - 1).im = 0 := by simpa using him
    rw [Complex.sub_im, hs_im] at him'
    simp at him'
    linarith
  have hs1_ne' : ∀ σ : ℝ, sFun σ ≠ 1 := by
    intro σ h
    have him := congrArg Complex.im h
    have him' : (sFun σ).im = 0 := by simpa using him
    rw [hs_im] at him'
    linarith
  have hs_ne_neg : ∀ σ m : ℕ, sFun σ ≠ -(m : ℂ) := by
    intro σ m h
    have him := congrArg Complex.im h
    have him' : (sFun σ).im = 0 := by simpa using him
    rw [hs_im] at him'
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hGamma_half_ne : ∀ σ : ℝ, Complex.Gamma ((sFun σ) / 2) ≠ 0 := by
    intro σ
    apply Complex.Gamma_ne_zero
    intro m h
    have him := congrArg Complex.im h
    have him' : ((sFun σ) / 2).im = 0 := by simpa using him
    have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
    rw [hre] at him'
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  have hpref_ne : ∀ σ : ℝ,
      sFun σ * (sFun σ - 1) / 2 * (Real.pi : ℂ) ^ (-(sFun σ) / 2) *
        Complex.Gamma ((sFun σ) / 2) ≠ 0 := by
    intro σ
    have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hbase : sFun σ * (sFun σ - 1) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero (hs0_ne σ) (sub_ne_zero.mpr (hs1_ne' σ))) (by norm_num)
    exact mul_ne_zero (mul_ne_zero hbase (cpow_ne_zero_iff.mpr (Or.inl hpio)))
      (hGamma_half_ne σ)
  have hX_ne_pos : ∀ σ : ℝ, 0 < σ → σ ≤ 5 / 4 → X (sFun σ) ≠ 0 := by
    intro σ hσ0 hσle
    have hre_gt : -2 < (sFun σ).re := by rw [hs_re]; linarith
    have hprod := xi_eq_inline_gen_r8m4 hre_gt (hs0_ne σ) (hs1_ne' σ)
    have hzne : riemannZeta (sFun σ) ≠ 0 := by
      by_cases h1 : (1 : ℝ) ≤ σ
      · apply riemannZeta_ne_zero_of_one_le_re
        simpa [sFun] using h1
      · have hσlt : σ < 1 := lt_of_not_ge h1
        intro hzero
        exact hord (sFun σ) hzero (by rw [hs_re]; exact hσ0)
          (by rw [hs_re]; exact hσlt) (by rw [hs_im])
    have hpref := hpref_ne σ
    change (sFun σ * (sFun σ - 1) * completedRiemannZeta₀ (sFun σ) + 1) / 2 ≠ 0
    rw [hprod]
    exact mul_ne_zero hpref hzne
  have hX_ne : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), X (sFun σ) ≠ 0 := by
    intro σ hσ
    by_cases hpos : 0 < σ
    · exact hX_ne_pos σ hpos (by linarith [hσ.2])
    · have hσnonpos : σ ≤ 0 := le_of_not_gt hpos
      have hre_rev : -2 < (1 - sFun σ).re := by
        rw [Complex.sub_re, Complex.one_re, hs_re]; linarith [hσ.2]
      have h0_rev : 1 - sFun σ ≠ 0 := by
        intro h
        have him := congrArg Complex.im h
        have him' : (1 - sFun σ).im = 0 := by simpa using him
        rw [Complex.sub_im, Complex.one_im, hs_im] at him'
        linarith
      have h1_rev : 1 - sFun σ ≠ 1 := by
        intro h
        have him := congrArg Complex.im h
        have him' : (1 - sFun σ).im = 0 := by simpa using him
        rw [Complex.sub_im, Complex.one_im, hs_im] at him'
        simp at him'
        linarith
      have hprod := xi_eq_inline_gen_r8m4 hre_rev h0_rev h1_rev
      have hzne : riemannZeta (1 - sFun σ) ≠ 0 := by
        apply riemannZeta_ne_zero_of_one_le_re
        have hre : (1 - sFun σ).re = 1 - σ := by
          rw [Complex.sub_re, Complex.one_re, hs_re]
        rw [hre]; linarith
      have hG_ne : Complex.Gamma ((1 - sFun σ) / 2) ≠ 0 := by
        apply Complex.Gamma_ne_zero
        intro m h
        have him := congrArg Complex.im h
        have him' : ((1 - sFun σ) / 2).im = 0 := by simpa using him
        have hre2 : ((1 - sFun σ) / 2).im = -T / 2 := by simp [sFun]
        rw [hre2] at him'
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hpref : (1 - sFun σ) * (1 - sFun σ - 1) / 2 *
          (Real.pi : ℂ) ^ (-(1 - sFun σ) / 2) * Complex.Gamma ((1 - sFun σ) / 2) ≠ 0 := by
        have hbase : (1 - sFun σ) * (1 - sFun σ - 1) / 2 ≠ 0 :=
          div_ne_zero (mul_ne_zero h0_rev (sub_ne_zero.mpr h1_rev)) (by norm_num)
        exact mul_ne_zero (mul_ne_zero hbase (cpow_ne_zero_iff.mpr (Or.inl hpio))) hG_ne
      have hXrev : ((1 - sFun σ) * (1 - sFun σ - 1) * completedRiemannZeta₀ (1 - sFun σ) + 1) / 2 ≠ 0 := by
        rw [hprod]
        exact mul_ne_zero hpref hzne
      change (sFun σ * (sFun σ - 1) * completedRiemannZeta₀ (sFun σ) + 1) / 2 ≠ 0
      rw [← xi_reflection_r8m4 (sFun σ)]
      exact hXrev
  -- continuous logarithm of Gamma along the horizontal line
  let GammaH : ℝ → ℂ := fun σ => Complex.Gamma ((sFun σ) / 2)
  have hGammaH_cont : ContinuousOn GammaH (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hz : ∀ m : ℕ, (sFun σ) / 2 ≠ -(m : ℂ) := by
      intro m h
      have him := congrArg Complex.im h
      have him' : ((sFun σ) / 2).im = 0 := by simpa using him
      have hre : ((sFun σ) / 2).im = T / 2 := by simp [sFun]
      rw [hre] at him'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hline : ContinuousAt (fun u : ℝ => (sFun u) / 2) σ := by
      dsimp only [sFun]; fun_prop
    have hcomp := ((Complex.differentiableAt_Gamma _ hz).continuousAt).comp
      (f := fun u : ℝ => (sFun u) / 2) (x := σ) hline
    exact hcomp.continuousWithinAt
  have hGammaH_ne : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), GammaH σ ≠ 0 := by
    intro σ hσ
    exact hGamma_half_ne σ
  obtain ⟨gGamma, hgGcont, hgG0, hgGexp⟩ :=
    Backlund585.continuous_log585 (a := (-1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) (by norm_num)
      hGammaH_cont hGammaH_ne 0 (by norm_num)
  -- the explicit continuous logarithm of the prefactor and of xi
  let sLog : ℝ → ℂ := fun σ => Complex.log (sFun σ)
  let smLog : ℝ → ℂ := fun σ => Complex.log (sFun σ - 1)
  let cPowLog : ℝ → ℂ := fun σ => (-(sFun σ) / 2) * Complex.log (Real.pi : ℂ)
  let gConst : ℂ := Complex.log ((1 / 2 : ℝ) : ℂ)
  let gP : ℝ → ℂ := fun σ => sLog σ + smLog σ + gConst + cPowLog σ + gGamma σ
  let gXi : ℝ → ℂ := fun σ => gP σ + g σ
  have hs_slit : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), sFun σ ∈ Complex.slitPlane := by
    intro σ hσ
    rw [Complex.mem_slitPlane_iff]
    exact Or.inr (by rw [hs_im]; linarith)
  have hsm_slit : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4), sFun σ - 1 ∈ Complex.slitPlane := by
    intro σ hσ
    rw [Complex.mem_slitPlane_iff]
    right
    rw [Complex.sub_im, hs_im]
    norm_num
    linarith
  have hs_cont : ContinuousOn sFun (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    dsimp only [sFun]; fun_prop
  have hcont_sLog : ContinuousOn sLog (Set.Icc (-1 / 4 : ℝ) (5 / 4)) :=
    hs_cont.clog hs_slit
  have hcont_smLog : ContinuousOn smLog (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    have hcont_sub : ContinuousOn (fun σ : ℝ => sFun σ - 1) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) :=
      hs_cont.sub continuousOn_const
    exact hcont_sub.clog hsm_slit
  have hcont_cPowLog : ContinuousOn cPowLog (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    dsimp only [cPowLog]
    have h1 : ContinuousOn (fun σ : ℝ => -(sFun σ) / 2) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
      dsimp only [sFun]; fun_prop
    exact h1.mul continuousOn_const
  have hgPcont : ContinuousOn gP (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    dsimp only [gP]
    exact (((hcont_sLog.add hcont_smLog).add continuousOn_const).add hcont_cPowLog).add hgGcont
  have hgXi_cont : ContinuousOn gXi (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    dsimp only [gXi]
    exact hgPcont.add hgcont
  have h_exp_sLog : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (sLog σ) = sFun σ := by
    intro σ hσ
    dsimp only [sLog]
    rw [Complex.exp_log]
    exact hs0_ne σ
  have h_exp_smLog : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (smLog σ) = sFun σ - 1 := by
    intro σ hσ
    dsimp only [smLog]
    rw [Complex.exp_log]
    exact sub_ne_zero.mpr (hs1_ne' σ)
  have h_exp_gConst : Complex.exp gConst = ((1 / 2 : ℝ) : ℂ) := by
    dsimp only [gConst]
    rw [Complex.exp_log]
    norm_num
  have h_exp_cPowLog : ∀ σ : ℝ, Complex.exp (cPowLog σ) = (Real.pi : ℂ) ^ (-(sFun σ) / 2) := by
    intro σ
    have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp only [cPowLog]
    rw [show (-(sFun σ) / 2) * Complex.log (Real.pi : ℂ) =
      Complex.log (Real.pi : ℂ) * (-(sFun σ) / 2) by ring]
    rw [← Complex.cpow_def_of_ne_zero hpio]
  have hgi_exp : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (gXi σ) = X (sFun σ) := by
    intro σ hσ
    have hre_gt : -2 < (sFun σ).re := by rw [hs_re]; linarith [hσ.1]
    have hprod := xi_eq_inline_gen_r8m4 hre_gt (hs0_ne σ) (hs1_ne' σ)
    calc Complex.exp (gXi σ)
        = Complex.exp (gP σ) * Complex.exp (g σ) := by
          dsimp only [gXi]; rw [Complex.exp_add]
      _ = (sFun σ * (sFun σ - 1) / 2 * (Real.pi : ℂ) ^ (-(sFun σ) / 2) *
            Complex.Gamma ((sFun σ) / 2)) * riemannZeta (sFun σ) := by
          have hgPexp : Complex.exp (gP σ) =
              sFun σ * (sFun σ - 1) / 2 * (Real.pi : ℂ) ^ (-(sFun σ) / 2) *
                Complex.Gamma ((sFun σ) / 2) := by
            dsimp only [gP]
            rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
              h_exp_sLog σ hσ, h_exp_smLog σ hσ, h_exp_gConst, h_exp_cPowLog σ]
            have hggexp := hgGexp σ hσ
            dsimp only [GammaH] at hggexp
            rw [hggexp]
            have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
            simp only [hhalf]
            ring
          rw [hgPexp, hgexp σ hσ]
      _ = X (sFun σ) := by dsimp only [X]; exact hprod.symm
  -- symmetry and positivity: the xi phase has zero second difference
  have hX0_real : (X (sFun (1 / 2))).im = 0 := by
    have hrefl := xi_reflection_r8m4 (sFun (1 / 2))
    have hconj_eq : 1 - sFun (1 / 2) = starRingEnd ℂ (sFun (1 / 2)) := by
      apply Complex.ext <;> simp [sFun] <;> norm_num
    have hconj := xi_conj_r8m4 (sFun (1 / 2))
    have h3 : X (sFun (1 / 2)) = starRingEnd ℂ (X (sFun (1 / 2))) := by
      change (sFun (1 / 2) * (sFun (1 / 2) - 1) * completedRiemannZeta₀ (sFun (1 / 2)) + 1) / 2 =
        starRingEnd ℂ ((sFun (1 / 2) * (sFun (1 / 2) - 1) *
          completedRiemannZeta₀ (sFun (1 / 2)) + 1) / 2)
      rw [← hconj, ← hconj_eq]
      exact hrefl.symm
    exact Complex.conj_eq_iff_im.mp h3.symm
  have hXi_im_zero : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      (gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2)).im = 0 := by
    -- continuity of the second difference function
    have hcont_w : ContinuousOn
        (fun δ : ℝ => (gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2)).im)
        (Set.Icc (0 : ℝ) (3 / 4)) := by
      have hmap1 : Set.MapsTo (fun δ : ℝ => (1 / 2 + δ : ℝ))
          (Set.Icc (0 : ℝ) (3 / 4)) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
        intro δ hδ
        rw [Set.mem_Icc] at hδ ⊢
        constructor <;> linarith [hδ.1, hδ.2]
      have hmap2 : Set.MapsTo (fun δ : ℝ => (1 / 2 - δ : ℝ))
          (Set.Icc (0 : ℝ) (3 / 4)) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
        intro δ hδ
        rw [Set.mem_Icc] at hδ ⊢
        constructor <;> linarith [hδ.1, hδ.2]
      have h1c : ContinuousOn (fun δ : ℝ => gXi (1 / 2 + δ)) (Set.Icc (0 : ℝ) (3 / 4)) :=
        hgXi_cont.comp (by fun_prop : ContinuousOn (fun δ : ℝ => 1 / 2 + δ) _) hmap1
      have h2c : ContinuousOn (fun δ : ℝ => gXi (1 / 2 - δ)) (Set.Icc (0 : ℝ) (3 / 4)) :=
        hgXi_cont.comp (by fun_prop : ContinuousOn (fun δ : ℝ => 1 / 2 - δ) _) hmap2
      have h3c : ContinuousOn (fun _ : ℝ => gXi (1 / 2)) (Set.Icc (0 : ℝ) (3 / 4)) :=
        continuousOn_const
      have hcomb : ContinuousOn
          (fun δ : ℝ => gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2))
          (Set.Icc (0 : ℝ) (3 / 4)) := by
        have h := (h1c.add h2c).sub (h3c.const_mul (2 : ℂ))
        convert h using 1
      exact Complex.continuous_im.comp_continuousOn hcomb
    have hw_int : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
        ∃ n : ℤ, (gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2)).im =
          (n : ℝ) * (2 * Real.pi) := by
      intro δ hδ
      have hδ0 : 0 ≤ δ := hδ.1
      have hδmax : δ ≤ 3 / 4 := hδ.2
      have hsp : (1 / 2 + δ) ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        rw [Set.mem_Icc]; constructor <;> linarith
      have hsm : (1 / 2 - δ) ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        rw [Set.mem_Icc]; constructor <;> linarith
      have hs0 : (1 / 2 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        rw [Set.mem_Icc]; constructor <;> norm_num
      let sp : ℂ := sFun (1 / 2 + δ)
      let sm : ℂ := sFun (1 / 2 - δ)
      let s0 : ℂ := sFun (1 / 2)
      have hspX : X sp ≠ 0 := hX_ne (1 / 2 + δ) hsp
      have hsmX : X sm ≠ 0 := hX_ne (1 / 2 - δ) hsm
      have hs0X : X s0 ≠ 0 := hX_ne (1 / 2) hs0
      have hconj_rel : X sm = starRingEnd ℂ (X sp) := by
        have hsrel : sm = 1 - starRingEnd ℂ sp := by
          apply Complex.ext <;> simp [sp, sm, sFun] <;> ring
        calc X sm = X (1 - starRingEnd ℂ sp) := by rw [hsrel]
          _ = X (starRingEnd ℂ sp) := xi_reflection_r8m4 (starRingEnd ℂ sp)
          _ = starRingEnd ℂ (X sp) := xi_conj_r8m4 sp
      have hExp : Complex.exp (gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2)) =
          (X sp * X sm) / (X s0) ^ 2 := by
        have h1 := hgi_exp (1 / 2 + δ) hsp
        have h2 := hgi_exp (1 / 2 - δ) hsm
        have h3 := hgi_exp (1 / 2) hs0
        have hrew : gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2) =
            (gXi (1 / 2 + δ) + gXi (1 / 2 - δ)) - (gXi (1 / 2) + gXi (1 / 2)) := by ring
        rw [hrew]
        simp only [Complex.exp_sub, Complex.exp_add, h1, h2, h3]
        ring
      have hnum : X sp * X sm = ((‖X sp‖ ^ 2 : ℝ) : ℂ) := by
        rw [hconj_rel]
        simpa using Complex.mul_conj' (X sp)
      have hs0eq : X s0 = (((X s0).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simpa [s0] using hX0_real
      have hden : (X s0) ^ 2 = ((((X s0).re) ^ 2 : ℝ) : ℂ) := by
        have h := congrArg (fun z : ℂ => z ^ 2) hs0eq
        simpa only [Complex.ofReal_pow] using h
      have hs0_re_ne : (X s0).re ≠ 0 := by
        intro h
        apply hs0X
        apply Complex.ext
        · simp [h]
        · simpa [s0] using hX0_real
      have hrpos : 0 < ‖X sp‖ ^ 2 / (X s0).re ^ 2 := by
        apply div_pos
        · exact pow_pos (norm_pos_iff.mpr hspX) _
        · exact sq_pos_of_ne_zero hs0_re_ne
      have hExp_pos : Complex.exp (gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2)) =
          ((‖X sp‖ ^ 2 / (X s0).re ^ 2 : ℝ) : ℂ) := by
        rw [hExp, hnum, hden, ← Complex.ofReal_div]
      obtain ⟨n, hn⟩ := im_eq_int_mul_two_pi_of_exp_eq_pos_r8m4 hrpos hExp_pos
      exact ⟨n, by simpa [sp, sm, s0] using hn⟩
    -- apply the integer-valued continuity principle
    have hF0 : (gXi (1 / 2 + (0 : ℝ)) + gXi (1 / 2 - (0 : ℝ)) - 2 * gXi (1 / 2)).im = 0 := by
      norm_num
      ring
    exact im_eq_zero_of_continuous_int_r8m4 (a := (0 : ℝ)) (b := (3 / 4)) (by norm_num)
      hcont_w hw_int hF0
  -- strip the prefactor phases off the xi second difference
  let Plog : ℝ → ℂ := fun σ => sLog σ + smLog σ + gConst + cPowLog σ
  have hlogpiC : Complex.log (Real.pi : ℂ) = ((Real.log Real.pi : ℝ) : ℂ) :=
    (Complex.ofReal_log Real.pi_pos.le).symm
  have hgConst_im : gConst.im = 0 := by
    dsimp only [gConst]
    rw [Complex.log_im]
    simpa using Complex.arg_ofReal_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hcPow_im : ∀ σ : ℝ, (cPowLog σ).im = -(T / 2 * Real.log Real.pi) := by
    intro σ
    dsimp only [cPowLog]
    rw [hlogpiC]
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, zero_mul]
    rw [hs_im σ]
    ring
  have hlog_second_zero : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      (sLog (1 / 2 + δ) + smLog (1 / 2 + δ) + sLog (1 / 2 - δ) +
        smLog (1 / 2 - δ) - 2 * (sLog (1 / 2) + smLog (1 / 2))).im = 0 := by
    intro δ hδ
    have harg1 : Complex.arg (sFun (1 / 2 + δ)) + Complex.arg (sFun (1 / 2 - δ) - 1) =
        Real.pi := by
      have h := arg_pair_line_r8m4 (1 / 2 + δ) T hT0
      have h2eq : sFun (1 / 2 - δ) - 1 =
          (((-(1 / 2 + δ) : ℝ)) : ℂ) + (T : ℂ) * I := by
        apply Complex.ext <;> simp [sFun] <;> ring
      rw [h2eq]
      exact h
    have harg2 : Complex.arg (sFun (1 / 2 - δ)) + Complex.arg (sFun (1 / 2 + δ) - 1) =
        Real.pi := by
      have h := arg_pair_line_r8m4 (1 / 2 - δ) T hT0
      have h2eq : sFun (1 / 2 + δ) - 1 =
          (((-(1 / 2 - δ) : ℝ)) : ℂ) + (T : ℂ) * I := by
        apply Complex.ext <;> simp [sFun] <;> ring
      rw [h2eq]
      exact h
    have harg0 : Complex.arg (sFun (1 / 2)) + Complex.arg (sFun (1 / 2) - 1) =
        Real.pi := by
      have h := arg_pair_line_r8m4 (1 / 2) T hT0
      have h2eq : sFun (1 / 2) - 1 =
          (((-(1 / 2) : ℝ)) : ℂ) + (T : ℂ) * I := by
        apply Complex.ext <;> simp [sFun] <;> norm_num
      rw [h2eq]
      exact h
    have h1 : (sLog (1 / 2 + δ)).im = Complex.arg (sFun (1 / 2 + δ)) := Complex.log_im _
    have h2 : (smLog (1 / 2 + δ)).im = Complex.arg (sFun (1 / 2 + δ) - 1) := Complex.log_im _
    have h3 : (sLog (1 / 2 - δ)).im = Complex.arg (sFun (1 / 2 - δ)) := Complex.log_im _
    have h4 : (smLog (1 / 2 - δ)).im = Complex.arg (sFun (1 / 2 - δ) - 1) := Complex.log_im _
    have h5 : (sLog (1 / 2)).im = Complex.arg (sFun (1 / 2)) := Complex.log_im _
    have h6 : (smLog (1 / 2)).im = Complex.arg (sFun (1 / 2) - 1) := Complex.log_im _
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
      add_zero, sub_zero]
    norm_num
    rw [h1, h2, h3, h4, h5, h6]
    linarith
  have hP_second_zero : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      (Plog (1 / 2 + δ) + Plog (1 / 2 - δ) - 2 * Plog (1 / 2)).im = 0 := by
    intro δ hδ
    have hlog := hlog_second_zero δ hδ
    have hcp : (cPowLog (1 / 2 + δ) + cPowLog (1 / 2 - δ) - 2 * cPowLog (1 / 2)).im = 0 := by
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
        add_zero, sub_zero]
      norm_num
      rw [hcPow_im (1 / 2 + δ), hcPow_im (1 / 2 - δ), hcPow_im (1 / 2)]
      ring
    have hgc : (gConst + gConst - 2 * gConst).im = 0 := by
      have : gConst + gConst - 2 * gConst = 0 := by ring
      rw [this]; simp
    have hsum : Plog (1 / 2 + δ) + Plog (1 / 2 - δ) - 2 * Plog (1 / 2) =
        (sLog (1 / 2 + δ) + smLog (1 / 2 + δ) + sLog (1 / 2 - δ) +
          smLog (1 / 2 - δ) - 2 * (sLog (1 / 2) + smLog (1 / 2))) +
        (cPowLog (1 / 2 + δ) + cPowLog (1 / 2 - δ) - 2 * cPowLog (1 / 2)) +
        (gConst + gConst - 2 * gConst) := by
      dsimp only [Plog]; ring
    rw [hsum]
    simp only [Complex.add_im, hlog, hcp, hgc, zero_add]
  have hgP_gamma : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      (gP (1 / 2 + δ) + gP (1 / 2 - δ) - 2 * gP (1 / 2)).im =
        (gGamma (1 / 2 + δ) + gGamma (1 / 2 - δ) - 2 * gGamma (1 / 2)).im := by
    intro δ hδ
    have hdec : gP (1 / 2 + δ) + gP (1 / 2 - δ) - 2 * gP (1 / 2) =
        (Plog (1 / 2 + δ) + Plog (1 / 2 - δ) - 2 * Plog (1 / 2)) +
        (gGamma (1 / 2 + δ) + gGamma (1 / 2 - δ) - 2 * gGamma (1 / 2)) := by
      dsimp only [gP]; ring
    rw [hdec, Complex.add_im, hP_second_zero δ hδ, zero_add]
  have hg_second_eq : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      (g (1 / 2 + δ) + g (1 / 2 - δ) - 2 * g (1 / 2)).im =
        -(gGamma (1 / 2 + δ) + gGamma (1 / 2 - δ) - 2 * gGamma (1 / 2)).im := by
    intro δ hδ
    have h1 := hXi_im_zero δ hδ
    have h2 := hgP_gamma δ hδ
    have hdec : gXi (1 / 2 + δ) + gXi (1 / 2 - δ) - 2 * gXi (1 / 2) =
        (gP (1 / 2 + δ) + gP (1 / 2 - δ) - 2 * gP (1 / 2)) +
        (g (1 / 2 + δ) + g (1 / 2 - δ) - 2 * g (1 / 2)) := by
      dsimp only [gXi]; ring
    rw [hdec, Complex.add_im, h2] at h1
    linarith
  intro δ hδ
  have hgamma_eq := gamma_phase_second_diff_r8m4 T δ hT0 hδ.1 hδ.2 gGamma hgGcont
    (fun σ hσ => hgGexp σ hσ)
  have hbound := Gamma_reflection_parameter_bound_linear_r8m4 T δ hT hδ.1 hδ.2
  calc |(g (1 / 2 + δ) + g (1 / 2 - δ) - 2 * g (1 / 2)).im|
      = |(gGamma (1 / 2 + δ) + gGamma (1 / 2 - δ) - 2 * gGamma (1 / 2)).im| := by
        rw [hg_second_eq δ hδ, abs_neg]
    _ = |∫ t in (0 : ℝ)..(δ / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I + (t : ℂ)) -
            Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I - (t : ℂ))).im| := by
        rw [hgamma_eq]
    _ ≤ 1 / T := hbound

private theorem xi_ne_zero_horizontal_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4)) :
    (((σ : ℂ) + (T : ℂ) * I) * (((σ : ℂ) + (T : ℂ) * I) - 1) *
        completedRiemannZeta₀ (((σ : ℂ) + (T : ℂ) * I)) + 1) / 2 ≠ 0 := by
  let s : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hs_im : s.im = T := by simp [s]
  have hs_re : s.re = σ := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have him' : s.im = 0 := by simpa using him
    rw [hs_im] at him'
    linarith [show (0 : ℝ) < T by linarith]
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    have him' : s.im = 0 := by simpa using him
    rw [hs_im] at him'
    linarith [show (0 : ℝ) < T by linarith]
  have hGamma_ne : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m h
    have him := congrArg Complex.im h
    have him' : (s / 2).im = 0 := by simpa using him
    have hre : (s / 2).im = T / 2 := by simp [s]
    rw [hre] at him'
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith [show (0 : ℝ) < T by linarith]
  have hpref_ne : s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
      Complex.Gamma (s / 2) ≠ 0 := by
    have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hbase : s * (s - 1) / 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (by norm_num)
    exact mul_ne_zero (mul_ne_zero hbase (cpow_ne_zero_iff.mpr (Or.inl hpio)))
      (Complex.Gamma_ne_zero hGamma_ne)
  by_cases hpos : 0 < σ
  · have hre_gt : -2 < s.re := by rw [hs_re]; linarith [hσ.2]
    have hprod := xi_eq_inline_gen_r8m4 hre_gt hs0 hs1
    have hzne : riemannZeta s ≠ 0 := by
      by_cases h1 : (1 : ℝ) ≤ σ
      · apply riemannZeta_ne_zero_of_one_le_re
        simpa [s] using h1
      · have hσlt : σ < 1 := lt_of_not_ge h1
        intro hzero
        exact hord s hzero (by rw [hs_re]; exact hpos) (by rw [hs_re]; exact hσlt)
          (by rw [hs_im])
    change (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0
    rw [show (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 =
        s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Complex.Gamma (s / 2) * riemannZeta s from hprod]
    exact mul_ne_zero hpref_ne hzne
  · have hnonpos : σ ≤ 0 := le_of_not_gt hpos
    let sr : ℂ := 1 - s
    have hsr_re : sr.re = 1 - σ := by simp [sr, s]
    have hsr_im : sr.im = -T := by simp [sr, s]
    have hsr0 : sr ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      have him' : sr.im = 0 := by simpa using him
      rw [hsr_im] at him'
      linarith [show (0 : ℝ) < T by linarith]
    have hsr1 : sr ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      have him' : sr.im = 0 := by simpa using him
      rw [hsr_im] at him'
      linarith [show (0 : ℝ) < T by linarith]
    have hsr_re_gt : -2 < sr.re := by rw [hsr_re]; linarith [hσ.2]
    have hprod_rev := xi_eq_inline_gen_r8m4 hsr_re_gt hsr0 hsr1
    have hzne_rev : riemannZeta sr ≠ 0 := by
      apply riemannZeta_ne_zero_of_one_le_re
      rw [hsr_re]; linarith
    have hsr1' : sr - 1 ≠ 0 := sub_ne_zero.mpr hsr1
    have hGamma_rev_ne : Complex.Gamma (sr / 2) ≠ 0 := by
      apply Complex.Gamma_ne_zero
      intro m h
      have him := congrArg Complex.im h
      have him' : (sr / 2).im = 0 := by simpa using him
      have hre : (sr / 2).im = -T / 2 := by simp [sr, s]
      rw [hre] at him'
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [show (0 : ℝ) < T by linarith]
    have hpio : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hpref_rev_ne : sr * (sr - 1) / 2 * (Real.pi : ℂ) ^ (-sr / 2) *
        Complex.Gamma (sr / 2) ≠ 0 := by
      have hbase : sr * (sr - 1) / 2 ≠ 0 :=
        div_ne_zero (mul_ne_zero hsr0 hsr1') (by norm_num)
      exact mul_ne_zero (mul_ne_zero hbase (cpow_ne_zero_iff.mpr (Or.inl hpio)))
        hGamma_rev_ne
    have hXrev : (sr * (sr - 1) * completedRiemannZeta₀ sr + 1) / 2 ≠ 0 := by
      rw [show (sr * (sr - 1) * completedRiemannZeta₀ sr + 1) / 2 =
          sr * (sr - 1) / 2 * (Real.pi : ℂ) ^ (-sr / 2) *
            Complex.Gamma (sr / 2) * riemannZeta sr from hprod_rev]
      exact mul_ne_zero hpref_rev_ne hzne_rev
    have hXeq : (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 =
        (sr * (sr - 1) * completedRiemannZeta₀ sr + 1) / 2 := by
      have := xi_reflection_r8m4 s
      simp only [sr]; exact this.symm
    change (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0
    rw [hXeq]; exact hXrev

theorem zeta_ne_zero_horizontal_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (σ : ℝ) (hσ : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4)) :
    riemannZeta (((σ : ℂ) + (T : ℂ) * I)) ≠ 0 := by
  let s : ℂ := (σ : ℂ) + (T : ℂ) * I
  have hs_im : s.im = T := by simp [s]
  have hs_re : s.re = σ := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    have him' : s.im = 0 := by simpa using him
    rw [hs_im] at him'; linarith [show (0 : ℝ) < T by linarith]
  have hs1 : s ≠ 1 := by
    intro h
    have him := congrArg Complex.im h
    have him' : s.im = 0 := by simpa using him
    rw [hs_im] at him'; linarith [show (0 : ℝ) < T by linarith]
  intro hz
  apply xi_ne_zero_horizontal_r8m4 T hT hord σ hσ
  have hre_gt : -2 < s.re := by rw [hs_re]; linarith [hσ.1]
  have hprod := xi_eq_inline_gen_r8m4 hre_gt hs0 hs1
  change (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = 0
  rw [hprod, hz, mul_zero]

end LeanLab.RamareSaouter2003.HelpersStage3
