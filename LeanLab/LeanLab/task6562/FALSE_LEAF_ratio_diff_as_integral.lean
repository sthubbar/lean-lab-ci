import LeanLab.task6562.DecompF6562

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b
open Complex MeasureTheory Filter Set
open scoped Topology

private lemma hasDerivAt_mainTerm_m4x9r {δ : ℝ} (hδ0 : δ ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => Complex.Gamma z *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-z))
      ((Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)) *
        (Complex.digamma s - Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)))) s := by
  let Wl : ℂ := -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)
  have hWlne : Wl ≠ 0 := by
    dsimp [Wl]
    simp [hδ0, Real.pi_ne_zero]
  have hG0 := Complex.hasDerivAt_Gamma_of_re_pos hs
  have hG : HasDerivAt Complex.Gamma (Complex.Gamma s * Complex.digamma s) s := by
    refine hG0.congr_deriv ?_
    have hpsi : Complex.digamma s = deriv Complex.Gamma s / Complex.Gamma s := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hne := Complex.Gamma_ne_zero_of_re_pos hs
    rw [hpsi, hG0.deriv]
    field_simp
  have hB0 : HasDerivAt (fun y : ℂ => Wl ^ y) (Wl ^ (-s) * Complex.log Wl) (-s) :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hWlne)).hasDerivAt
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := by
    simpa using (hasDerivAt_neg' (x := s))
  have hB1 : HasDerivAt (fun z : ℂ => Wl ^ (-z))
      ((Wl ^ (-s) * Complex.log Wl) * (-1)) s := hB0.comp s hneg
  have hB : HasDerivAt (fun z : ℂ => Wl ^ (-z)) (Wl ^ (-s) * (-Complex.log Wl)) s := by
    refine hB1.congr_deriv ?_
    ring
  have hprod := hG.mul hB
  have hder : (Complex.Gamma s * Complex.digamma s) * Wl ^ (-s) +
      Complex.Gamma s * (Wl ^ (-s) * (-Complex.log Wl)) =
      (Complex.Gamma s * Wl ^ (-s)) * (Complex.digamma s - Complex.log Wl) := by ring
  refine hprod.congr_deriv ?_
  simpa [Wl] using hder

private lemma gauss_ibp_identity_m4x9r (δ : ℝ) :
    gaussianMellin δ (2 : ℂ) -
      (2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) * gaussianMellin δ (1 : ℂ) = 1 := by
  let C : ℂ := 2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I
  let f : ℝ → ℂ := fun t => (Real.exp (-t ^ 2 / 2) : ℂ) * e (δ * t)
  have hI1 : IntegrableOn f (Set.Ioi 0) := by
    have h := LeanLab.HelfgottMajor.Decomp511b.twisted_mellin_integrable δ (1 : ℂ) (by norm_num)
    simpa [f, sub_self, Complex.cpow_zero, one_smul] using h
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) * f t) (Set.Ioi 0) := by
    have h := LeanLab.HelfgottMajor.Decomp511b.twisted_mellin_integrable δ (2 : ℂ) (by norm_num)
    simpa [f, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one] using h
  have hderiv (t : ℝ) (ht : 0 < t) :
      HasDerivAt f ((-(t : ℂ) + C) * f t) t := by
    have hgauss : HasDerivAt (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ))
        (((-t * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ)) t := by
      convert (((((hasDerivAt_id t).pow 2).neg.div_const 2).exp).ofReal_comp) using 1 <;>
        simp <;> ring
    have hphase : HasDerivAt (fun u : ℝ => e (δ * u))
        (C * e (δ * t)) t := by
      have hh := (((hasDerivAt_id t).ofReal_comp.const_mul
        C).cexp)
      convert hh using 1
      · funext u
        simp only [e, id_eq]
        congr 1
        push_cast
        ring
      · simp only [e, C, id_eq]
        push_cast
        ring
    have h := hgauss.mul hphase
    convert h using 1
    simp only [f, C]
    push_cast
    ring
  have hderint : IntegrableOn (fun t : ℝ => (-(t : ℂ) + C) * f t) (Set.Ioi 0) := by
    have h := (hI2.neg).add (hI1.const_mul C)
    convert h using 1
    funext t
    simp [Pi.add_apply, Pi.neg_apply]
    ring
  have hcontf : Continuous f := by
    dsimp [f, e]
    fun_prop
  have hfnorm (t : ℝ) : ‖f t‖ = Real.exp (-t ^ 2 / 2) := by
    have he : ‖e (δ * t)‖ = 1 := by simp [e, Complex.norm_exp, Complex.mul_re]
    simp only [f, norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have htend : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hbound : ∀ᶠ t : ℝ in atTop, ‖f t‖ ≤ Real.exp (-(1 / 2 : ℝ) * t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [hfnorm]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hbound hexp
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto
    hcontf.continuousAt.continuousWithinAt
    (fun t ht => hderiv t ht) hderint htend
  have hf0 : f 0 = 1 := by simp [f, e]
  rw [hf0] at hint
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), (-(t : ℂ) + C) * f t) =
      -(∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * f t) +
        C * (∫ t in Set.Ioi (0 : ℝ), f t) := by
    calc (∫ t in Set.Ioi (0 : ℝ), (-(t : ℂ) + C) * f t)
        = ∫ t in Set.Ioi (0 : ℝ), (-((t : ℂ) * f t) + C * f t) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          ring
      _ = (∫ t in Set.Ioi (0 : ℝ), -((t : ℂ) * f t)) +
            (∫ t in Set.Ioi (0 : ℝ), C * f t) := by
          simpa [Pi.add_apply, Pi.neg_apply] using integral_add hI2.neg (hI1.const_mul C)
      _ = -(∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * f t) +
            C * (∫ t in Set.Ioi (0 : ℝ), f t) := by
          rw [integral_neg, integral_const_mul]
  have hF2eq : gaussianMellin δ (2 : ℂ) = ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) * f t := by
    simp [gaussianMellin, mellin, f, smul_eq_mul, show (2 : ℂ) - 1 = 1 by norm_num,
      Complex.cpow_one]
  have hF1eq : gaussianMellin δ (1 : ℂ) = ∫ t in Set.Ioi (0 : ℝ), f t := by
    simp [gaussianMellin, mellin, f, smul_eq_mul]
  have hneg1 : (∫ t in Set.Ioi (0 : ℝ), (-(t : ℂ) + C) * f t) = -1 := by
    simpa using hint
  rw [hsplit] at hneg1
  rw [← hF2eq, ← hF1eq] at hneg1
  dsimp [C] at hneg1 ⊢
  linear_combination -hneg1

theorem not_LEAF_ratio_diff_as_integral :
    ¬ (type_of% @LEAF_ratio_diff_as_integral) := by
  intro h
  let δ : ℝ := 100
  let t0 : ℝ := -(11 / 8)
  let W : ℂ := -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)
  let Mfun : ℂ → ℂ := fun z => Complex.Gamma z * W ^ (-z)
  let sOf : ℝ → ℂ := fun t => (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let c : ℂ := gaussianMellin δ (sOf t0) / Mfun (sOf t0)
  let G : ℂ → ℂ := fun z => gaussianMellin δ z - c * Mfun z
  have hδ : 100 ≤ |δ| := by dsimp [δ]; norm_num
  have hδ0 : δ ≠ 0 := by dsimp [δ]; norm_num
  have hWne : W ≠ 0 := by
    dsimp [W]
    simp [hδ0, Real.pi_ne_zero]
  have hMne : ∀ z : ℂ, 0 < z.re → Mfun z ≠ 0 := by
    intro z hz
    exact mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hz)
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hWne))
  have ht0lo : -(67 / 48) ≤ t0 := by dsimp [t0]; norm_num
  have ht0hi : t0 ≤ -(11 / 8) := by dsimp [t0]; norm_num
  have hrel (t : ℝ) (htlo : -(67 / 48) ≤ t) (hthi : t ≤ -(11 / 8)) :
      gaussianMellin δ (sOf t) / Mfun (sOf t) = c := by
    have hsub := h δ hδ (t₁ := t) (t₂ := t0) htlo hthi ht0lo ht0hi
    have hsub' : gaussianMellin δ (sOf t) / Mfun (sOf t) - c = 0 := by
      simpa [sOf, Mfun, W, c, t0] using hsub
    exact sub_eq_zero.mp hsub'
  have hUopen : IsOpen {z : ℂ | 0 < z.re} := Complex.isOpen_re_gt 0
  have hUconn : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have hGdiff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
    intro z hz
    have hF : HasDerivAt (gaussianMellin δ)
        (mellin (fun x : ℝ => Real.log x • ((Real.exp (-x ^ 2 / 2) : ℂ) * e (δ * x))) z) z :=
      gaussianMellin_hasDerivAt_log δ hz
    have hM : HasDerivAt Mfun
        ((Complex.Gamma z * W ^ (-z)) *
          (Complex.digamma z - Complex.log W)) z := by
      dsimp [Mfun, W]
      exact hasDerivAt_mainTerm_m4x9r hδ0 hz
    dsimp [G]
    exact (hF.sub (hM.const_mul c)).differentiableAt.differentiableWithinAt
  have hGan : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hGdiff.analyticOnNhd hUopen
  -- sequence inside the window converging to sOf t0
  let tSeq : ℕ → ℝ := fun n => t0 - (1 / ((n : ℝ) + 1)) / 48
  have htSeq_mem : ∀ n : ℕ, -(67 / 48) ≤ tSeq n ∧ tSeq n ≤ -(11 / 8) := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_iff₀ hden]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hdiv : (1 / ((n : ℝ) + 1)) / 48 ≤ 1 / 48 := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 48)]
      linarith
    have hnonneg : 0 ≤ (1 / ((n : ℝ) + 1)) / 48 := by positivity
    constructor
    · dsimp [tSeq, t0]
      linarith
    · dsimp [tSeq, t0]
      linarith
  have htSeq_ne : ∀ n : ℕ, tSeq n ≠ t0 := by
    intro n hEq
    have hpos : 0 < (1 / ((n : ℝ) + 1)) / 48 := by positivity
    dsimp [tSeq] at hEq
    linarith
  have hlim_t : Tendsto tSeq atTop (𝓝 t0) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) / 48) atTop (𝓝 0) := by
      simpa using h0.div_const (48 : ℝ)
    have h2 : Tendsto (fun n : ℕ => t0 - (1 / ((n : ℝ) + 1)) / 48) atTop (𝓝 (t0 - 0)) :=
      tendsto_const_nhds.sub h1
    simpa [tSeq, t0] using h2
  let sSeq : ℕ → ℂ := fun n => sOf (tSeq n)
  have hlim_s : Tendsto sSeq atTop (𝓝 (sOf t0)) := by
    have hcast : Tendsto (fun n : ℕ => ((tSeq n : ℝ) : ℂ)) atTop (𝓝 ((t0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto t0).comp hlim_t
    have h' : Tendsto (fun n : ℕ => (1 / 2 : ℂ) + ((tSeq n : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 ((1 / 2 : ℂ) + ((t0 : ℝ) : ℂ) * Complex.I)) :=
      tendsto_const_nhds.add (hcast.mul_const Complex.I)
    simpa [sSeq, sOf] using h'
  have hsSeq_ne : ∀ n : ℕ, sSeq n ≠ sOf t0 := by
    intro n hEq
    have him := congrArg Complex.im hEq
    simp [sSeq, sOf] at him
    exact htSeq_ne n him
  have htend_nhds : Tendsto sSeq atTop (𝓝[≠] (sOf t0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hlim_s, Eventually.of_forall hsSeq_ne⟩
  have hGseq : ∀ n : ℕ, G (sSeq n) = 0 := by
    intro n
    have hmem := htSeq_mem n
    have hq := hrel (tSeq n) hmem.1 hmem.2
    have hMne_t : Mfun (sOf (tSeq n)) ≠ 0 := by
      apply hMne
      simp [sOf]
    have hmul : gaussianMellin δ (sSeq n) = c * Mfun (sSeq n) := by
      have hq' : gaussianMellin δ (sOf (tSeq n)) = c * Mfun (sOf (tSeq n)) := by
        rw [div_eq_iff hMne_t] at hq
        exact hq
      simpa [sSeq] using hq'
    dsimp [G]
    rw [hmul, sub_self]
  have hfreq : ∃ᶠ z in 𝓝[≠] (sOf t0), G z = 0 :=
    htend_nhds.frequently (Eventually.of_forall hGseq).frequently
  have hs0U : sOf t0 ∈ {z : ℂ | 0 < z.re} := by
    dsimp [sOf]
    simp
  have hGzero : EqOn G 0 {z : ℂ | 0 < z.re} :=
    hGan.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn hs0U hfreq
  have hF1 : gaussianMellin δ (1 : ℂ) = c * Mfun (1 : ℂ) := by
    have hh := hGzero (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})
    change gaussianMellin δ (1 : ℂ) - c * Mfun (1 : ℂ) = 0 at hh
    exact sub_eq_zero.mp hh
  have hF2 : gaussianMellin δ (2 : ℂ) = c * Mfun (2 : ℂ) := by
    have hh := hGzero (by simp : (2 : ℂ) ∈ {z : ℂ | 0 < z.re})
    change gaussianMellin δ (2 : ℂ) - c * Mfun (2 : ℂ) = 0 at hh
    exact sub_eq_zero.mp hh
  have hF3 : gaussianMellin δ (3 : ℂ) = c * Mfun (3 : ℂ) := by
    have hh := hGzero (by simp : (3 : ℂ) ∈ {z : ℂ | 0 < z.re})
    change gaussianMellin δ (3 : ℂ) - c * Mfun (3 : ℂ) = 0 at hh
    exact sub_eq_zero.mp hh
  -- recurrence at 1
  have hrec := LeanLab.HelfgottMajor.Decomp511b.twisted_mellin_recurrence δ (1 : ℂ) (by norm_num)
  have hrec' : gaussianMellin δ (1 : ℂ) =
      gaussianMellin δ (3 : ℂ) -
        (2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) * gaussianMellin δ (2 : ℂ) := by
    simpa [gaussianMellin, LeanLab.HelfgottMajor.SplitGaussian123.gaussianMellin,
      show (1 : ℂ) + 2 = 3 by norm_num, show (1 : ℂ) + 1 = 2 by norm_num] using hrec
  have hCeq : (2 * (Real.pi : ℂ) * Complex.I * (δ : ℂ)) = -W := by
    dsimp [W]
    ring
  have hsubs : c * Mfun (1 : ℂ) =
      c * Mfun (3 : ℂ) - (-W) * (c * Mfun (2 : ℂ)) := by
    rw [hF1, hF2, hF3] at hrec'
    rw [hrec', hCeq]
  have hG2val : Complex.Gamma (2 : ℂ) = 1 := by
    simpa using (Complex.Gamma_nat_eq_factorial 1)
  have hG3val : Complex.Gamma (3 : ℂ) = 2 := by
    simpa using (Complex.Gamma_nat_eq_factorial 2)
  have hM1 : Mfun (1 : ℂ) = W⁻¹ := by
    dsimp [Mfun]
    rw [Complex.Gamma_one, one_mul]
    exact Complex.cpow_neg_one W
  have hM2 : Mfun (2 : ℂ) = (W ^ 2)⁻¹ := by
    dsimp [Mfun]
    rw [hG2val, one_mul]
    rw [show -(2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  have hM3 : Mfun (3 : ℂ) = 2 * (W ^ 3)⁻¹ := by
    dsimp [Mfun]
    rw [hG3val]
    rw [show -(3 : ℂ) = -((3 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hM1, hM2, hM3] at hsubs
  have hc0 : c = 0 := by
    have hmul := congrArg (fun z : ℂ => z * W ^ 3) hsubs
    field_simp [hWne] at hmul
    ring_nf at hmul
    have h2c : c * 2 = 0 := by
      linear_combination -hmul
    exact (mul_eq_zero.mp h2c).resolve_right (by norm_num)
  have hF1zero : gaussianMellin δ (1 : ℂ) = 0 := by rw [hF1, hc0, zero_mul]
  have hF2zero : gaussianMellin δ (2 : ℂ) = 0 := by rw [hF2, hc0, zero_mul]
  have hibp := gauss_ibp_identity_m4x9r δ
  rw [hF1zero, hF2zero] at hibp
  norm_num at hibp

end LeanLab.HelfgottMajor.Decomp431a
