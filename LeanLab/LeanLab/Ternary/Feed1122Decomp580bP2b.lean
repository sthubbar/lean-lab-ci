/-
Split of the LEAFs abel_deriv_sup, abel_deriv_moment, abel_mass_integrable and
abel_mass_identity and abel_sum_identity in Feed1122Decomp580bP2 into two LEAFs: an exponential
envelope for the eta star derivative and differentiability of eta star on the closed positive
axis. Boundary limits and integrability are proved from the Gaussian bound etaStar_gaussian_bound.
Helfgott https://arxiv.org/abs/1312.7748v2 page 59 equation 7.16 and page 60 equation 7.20.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp580b

namespace LeanLab.Ternary.Feed1122Decomp580bP2b

open MeasureTheory Filter Topology


/-! ### Helper lemmas for the eta star derivative envelope -/

private theorem exp_neg_bound (N : ℕ) {y : ℝ} (hy : 0 ≤ y) (hN : y / (N.succ : ℝ) ≤ 1 / 2) :
    |Real.exp (-y) - ∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ)|
      ≤ y^N / (N.factorial : ℝ) * 2 := by
  have h := Complex.exp_bound' (x := ((-y : ℝ) : ℂ)) (n := N) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hy]
    simpa using hN)
  have hsum : (∑ m ∈ Finset.range N, ((-y : ℝ) : ℂ)^m / (m.factorial : ℂ))
      = ((∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hexp : Complex.exp ((-y : ℝ) : ℂ) = (Real.exp (-y) : ℂ) := by
    rw [Complex.ofReal_exp]
  have hcast : ((Real.exp (-y) : ℝ) : ℂ) -
      ((∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ) : ℝ) : ℂ)
      = ((Real.exp (-y) - ∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsum, hexp, hcast, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy] using h

/-- Eta star vanishes at nonpositive arguments (pre-copy). -/
private theorem starWeight_eq_zero_of_nonpos_pre {s : ℝ} (hs : s ≤ 0) :
    Task580.starWeight s = 0 := by
  have hdef : Task580.starWeight s = ∫ y in Set.Ioi (0 : ℝ),
      LeanLab.HelfgottArcs.eta2 y * LeanLab.HelfgottArcs.etaT2 (49 * s / y) / y := rfl
  rw [hdef]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun y hy => ?_)
  have hy0 : 0 < y := hy
  have hz : 49 * s / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hy0.le
  rw [LeanLab.HelfgottArcs.etaT2, if_neg (not_lt.mpr hz)]
  ring

/-- Eta star is quadratic near zero (pre-copy). -/
private theorem starWeight_abs_le_sq_aux_pre {s : ℝ} (hs : 0 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (49 * s) ^ 2 := sq_nonneg _
    linarith)
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * 1 := by gcongr
    _ = _ := by ring

/-- Eta star has derivative zero at the origin, where it vanishes on the left and is
quadratic on the right. -/
private theorem starWeight_hasDerivAt_zero : HasDerivAt Task580.starWeight 0 0 := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hzero : Task580.starWeight 0 = 0 := starWeight_eq_zero_of_nonpos_pre le_rfl
  have hslope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖slope Task580.starWeight 0 s‖ ≤ K * ‖s‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    rcases lt_or_ge 0 s with hspos | hsnonpos
    · have hb := starWeight_abs_le_sq_aux_pre hspos.le
      rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
        abs_of_pos hspos, div_le_iff₀ hspos]
      rw [hK]
      calc |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := hb
        _ = 64 * Real.log 2 ^ 2 * 49 ^ 2 * s * s := by ring
    · have hz : Task580.starWeight s = 0 := starWeight_eq_zero_of_nonpos_pre hsnonpos
      rw [hz, hzero, sub_self, zero_div, norm_zero]
      exact mul_nonneg hK0 (norm_nonneg s)
  have hlim : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝 (0 : ℝ)) (𝓝 (K * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  exact hasDerivAt_iff_tendsto_slope.mpr (squeeze_zero_norm' hslope hlim)


/-- The derivative of eta star at nonpositive arguments vanishes. -/
private theorem starWeight_deriv_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv Task580.starWeight s = 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · have hev : Task580.starWeight =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact starWeight_eq_zero_of_nonpos_pre hu.le
    rw [hev.deriv_eq]; simp
  · rw [h]; exact starWeight_hasDerivAt_zero.deriv


/-! ### Closed form of the eta star derivative at positive arguments -/
private theorem etaTwo_abs_le_aux (t : ℝ) :
    |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold LeanLab.Helfgott2013.EtaTwo.etaTwo
  split_ifs with h
  · have hmax : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (by positivity)]
    have hle : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) h2.le
    linarith
  · rw [abs_zero]; positivity

/-- The Gaussian smoothing profile is differentiable. -/
private theorem differentiable_phi_aux :
    Differentiable ℝ LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

/-- The derivative of the Gaussian weight `t^2 e^{-t^2/2}`. -/
private theorem deriv_phi_eq_aux (u : ℝ) : deriv LeanLab.Helfgott2013.GaussianL2.phi u =
    (2*u - u^3) * Real.exp (-(u^2)/2) := by
  have hsq : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  have harg : HasDerivAt (fun x : ℝ => -(x^2)/2) (-(2*u)/2) u := by
    have h := hsq.neg.div_const 2
    simpa using h
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(x^2)/2)) (Real.exp (-(u^2)/2) * (-(2*u)/2)) u :=
    harg.exp
  have hprod : HasDerivAt (fun x : ℝ => x^2 * Real.exp (-(x^2)/2))
      (2*u * Real.exp (-(u^2)/2) + u^2 * (Real.exp (-(u^2)/2) * (-(2*u)/2))) u :=
    hsq.mul hE
  have hval : 2*u * Real.exp (-(u^2)/2) + u^2 * (Real.exp (-(u^2)/2) * (-(2*u)/2))
      = (2*u - u^3) * Real.exp (-(u^2)/2) := by ring
  rw [hval] at hprod
  exact hprod.deriv

/-- Antiderivative of the right half integrand on `[1/2, 1]`. -/
private theorem hasDerivAt_etaStar_right {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t)))
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) t := by
  have hU : HasDerivAt (fun t : ℝ => (49*s) * t⁻¹) ((49*s) * (-(t^2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul (49*s)
  have hS := hU.mul hU
  have harg := hS.neg.div_const 2
  have hE := harg.exp
  have hB := hS.mul (Real.hasDerivAt_log ht.ne')
  have hInn := (hasDerivAt_const (x := t) (1:ℝ)).sub hB
  have hprod := hE.mul hInn
  have hfin := hprod.const_mul (-(4/s))
  have hexpE : Real.exp ((-((fun t : ℝ => (49*s) * t⁻¹) * fun t : ℝ => (49*s) * t⁻¹)) t / 2)
      = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
    congr 1
  rw [hexpE] at hfin
  convert hfin using 1
  all_goals (try funext x)
  all_goals (simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply,
    div_eq_mul_inv, mul_comm (4:ℝ)])
  all_goals (try field_simp)
  all_goals (simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, pow_two])
  all_goals (try ring)

/-- Antiderivative of the left half integrand on `[1/4, 1/2]`. -/
private theorem hasDerivAt_etaStar_left {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1)))
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) t := by
  have hU : HasDerivAt (fun t : ℝ => (49*s) * t⁻¹) ((49*s) * (-(t^2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul (49*s)
  have hS := hU.mul hU
  have harg := hS.neg.div_const 2
  have hE := harg.exp
  have h4t : HasDerivAt (fun t : ℝ => (4:ℝ) * t) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4:ℝ)
  have hlog4 : HasDerivAt (Real.log ∘ fun t : ℝ => (4:ℝ) * t) ((4*t)⁻¹ * 4) t :=
    (Real.hasDerivAt_log (x := 4*t) (by positivity)).comp t h4t
  have hB := hS.mul hlog4
  have hInn := hB.sub (hasDerivAt_const (x := t) (1:ℝ))
  have hprod := hE.mul hInn
  have hfin := hprod.const_mul (-(4/s))
  have hexpE : Real.exp ((-((fun t : ℝ => (49*s) * t⁻¹) * fun t : ℝ => (49*s) * t⁻¹)) t / 2)
      = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
    congr 1
  rw [hexpE] at hfin
  convert hfin using 1
  all_goals (try funext x)
  all_goals (simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply,
    div_eq_mul_inv, mul_comm (4:ℝ)])
  all_goals (try field_simp)
  all_goals (simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, pow_two])
  all_goals (try ring)

/-- Continuity of the shared eta star kernel on a positive interval. -/
private theorem continuousOn_etaStar_kernel {s : ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ =>
      ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le ha ht.1).ne'
  have hu : ContinuousOn (fun t : ℝ => (49*s)/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id hne
  have hu2 : ContinuousOn (fun t : ℝ => ((49*s)/t)*((49*s)/t)) (Set.Icc a b) := hu.mul hu
  have hu3 : ContinuousOn (fun t : ℝ => ((49*s)/t)*((49*s)/t)*((49*s)/t)) (Set.Icc a b) :=
    hu2.mul hu
  have hexp : ContinuousOn (fun t : ℝ => Real.exp (-(((49*s)/t)*((49*s)/t))/2)) (Set.Icc a b) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    exact (hu2.neg).div_const 2
  have h49 : ContinuousOn (fun t : ℝ => (49:ℝ)/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id hne
  exact (((continuousOn_const (c := (2:ℝ))).mul hu).sub hu3).mul hexp |>.mul h49

/-- Continuity of the right half integrand on `[1/2, 1]`. -/
private theorem continuousOn_etaStar_right {s : ℝ} :
    ContinuousOn (fun t : ℝ =>
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) / t) (Set.uIcc (1/2:ℝ) 1) := by
  rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  have hne : ∀ t ∈ Set.Icc (1/2:ℝ) 1, t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ht.1).ne'
  have hlog : ContinuousOn (fun t : ℝ => -4 * Real.log t) (Set.Icc (1/2:ℝ) 1) := by
    refine continuousOn_const.mul ?_
    refine Real.continuousOn_log.mono ?_
    intro t ht
    exact hne t ht
  have hk := continuousOn_etaStar_kernel (s := s) (a := (1/2:ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hk
  exact (hlog.mul hk).div continuousOn_id hne

/-- Continuity of the left half integrand on `[1/4, 1/2]`. -/
private theorem continuousOn_etaStar_left {s : ℝ} :
    ContinuousOn (fun t : ℝ =>
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) / t) (Set.uIcc (1/4:ℝ) (1/2)) := by
  rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)]
  have hne : ∀ t ∈ Set.Icc (1/4:ℝ) (1/2), t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1).ne'
  have hlog : ContinuousOn (fun t : ℝ => 4 * Real.log (4*t)) (Set.Icc (1/4:ℝ) (1/2)) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.log (4*t)) (Set.Icc (1/4:ℝ) (1/2)) := by
      refine Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id) ?_
      intro t ht
      have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1
      exact (by positivity : (0:ℝ) < 4*t).ne'
    exact continuousOn_const.mul h1
  have hk := continuousOn_etaStar_kernel (s := s) (a := (1/4:ℝ)) (b := (1/2:ℝ))
    (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at hk
  exact (hlog.mul hk).div continuousOn_id hne

/-- The derivative value of the right half antiderivative. -/
private theorem deriv_etaStar_right_val {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t))) t =
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) :=
  (hasDerivAt_etaStar_right (s := s) (t := t) hs ht).deriv

/-- The derivative value of the left half antiderivative. -/
private theorem deriv_etaStar_left_val {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1))) t =
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) :=
  (hasDerivAt_etaStar_left (s := s) (t := t) hs ht).deriv

/-- The exact derivative of the eta star weight at positive arguments, from the Mellin
convolution formula: `deriv etaStar s = 4/s * (2 e^{-2A^2} - e^{-A^2/2} - e^{-8A^2})` with
`A = 49 s`. This turns the derivative leaf below into a one variable inequality. -/
private theorem starWeight_deriv_of_pos {s : ℝ} (hs : 0 < s) :
    deriv Task580.starWeight s =
      4 / s * (2 * Real.exp (-(2 * ((49*s)*(49*s)))) - Real.exp (-(((49*s)*(49*s)))/2)
        - Real.exp (-(8 * ((49*s)*(49*s))))) := by
  set W : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) / t with hW
  set W' : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) * (49 / t)) / t with hW'
  have hphi_cont : Continuous LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hphi_meas : Measurable LeanLab.Helfgott2013.GaussianL2.phi := hphi_cont.measurable
  have heta_meas : Measurable LeanLab.Helfgott2013.EtaTwo.etaTwo := by
    have h : Measurable (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0) := by
      fun_prop
    exact Measurable.ite measurableSet_Ioi h measurable_const
  have hcd : ContDiff ℝ 2 LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hderiv_cont : Continuous (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hcd.continuous_deriv (by norm_num)
  have hderiv_meas : Measurable (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hderiv_cont.measurable
  -- eta star as a parameter integral on the support of eta two
  have hstar : ∀ x : ℝ, 0 ≤ x → Task580.starWeight x = ∫ t in (1 / 4 : ℝ)..1, W x t := by
    intro x hx
    rw [show Task580.starWeight x = LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * x) from rfl,
      Task420.etaStar_eq_mellin (mul_nonneg (by norm_num) hx)]
    simp only [LeanLab.Helfgott2013.MellinL2.mellin, hW]
  -- a uniform bound for the derivative of phi on the range of `49 * s / t`
  set M : ℝ := 392 * s with hM
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont.continuousOn.abs).bddAbove
  have hCbound : ∀ z ∈ Set.Icc (0 : ℝ) M,
      |deriv LeanLab.Helfgott2013.GaussianL2.phi z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hCbound 0 ⟨le_rfl, by rw [hM]; linarith⟩)
  have hnbhd : Set.Ioo (0 : ℝ) (2 * s) ∈ 𝓝 s :=
    isOpen_Ioo.mem_nhds ⟨hs, by linarith⟩
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (1 / 4 : ℝ)) (b := 1) (μ := volume) (F := W) (F' := W') (x₀ := s)
    (s := Set.Ioo (0 : ℝ) (2 * s)) (bound := fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
    hnbhd
    (Eventually.of_forall fun x => by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW]
      exact (heta_meas.mul (hphi_meas.comp (measurable_const.div measurable_id))).div
        measurable_id)
    (by
      have hI : ContinuousOn (W s) (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          exact ht0.ne'
        have hq : ContinuousOn (fun t : ℝ => 49 * s / t) (Set.Icc (1 / 4 : ℝ) 1) :=
          (continuousOn_const (c := 49 * s)).div continuousOn_id hne
        have hPhi : ContinuousOn (fun t : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t))
            (Set.Icc (1 / 4 : ℝ) 1) := hphi_cont.comp_continuousOn hq
        have h := (LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mul hPhi).div
          continuousOn_id hne
        refine ContinuousOn.congr h ?_
        intro t ht
        simp only [hW, Pi.mul_apply, Pi.div_apply, id_eq]
      exact hI.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW']
      exact (heta_meas.mul ((hderiv_meas.comp (measurable_const.div measurable_id)).mul
        (measurable_const.div measurable_id))).div measurable_id)
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hx0 : 0 < x := hx.1
      have hz0 : 0 ≤ 49 * x / t := div_nonneg (by positivity) ht0.le
      have hzM : 49 * x / t ≤ M := by
        rw [hM, div_le_iff₀ ht0]
        nlinarith [hx.2, htI.1]
      have hE : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := etaTwo_abs_le_aux t
      have hP : |deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| ≤ C :=
        hCbound _ ⟨hz0, hzM⟩
      have h49 : 0 < 49 / t := by positivity
      rw [Real.norm_eq_abs, hW']
      have hsplit : |LeanLab.Helfgott2013.EtaTwo.etaTwo t *
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t) * (49 / t)) / t| =
          |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
            (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) / t := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos h49, abs_of_pos ht0]
      rw [hsplit, div_le_iff₀ ht0]
      have hstep : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
          (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) ≤
          (4 * Real.log 2) * (C * (49 / t)) :=
        mul_le_mul hE (mul_le_mul hP le_rfl h49.le hCnn) (by positivity)
          (by have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith)
      have hrhs : (4 * Real.log 2 * C * 49 / t ^ 2) * t =
          (4 * Real.log 2) * (C * (49 / t)) := by
        field_simp
      rw [hrhs]
      exact hstep)
    (by
      have hcont : ContinuousOn (fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
          (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ^ 2 ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          positivity
        exact continuousOn_const.div (continuousOn_id.pow 2) hne
      exact hcont.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hinner : HasDerivAt (fun s : ℝ => 49 * s / t) (49 / t) x := by
        simpa using ((hasDerivAt_id x).const_mul (49 : ℝ)).div_const t
      have hphi : HasDerivAt LeanLab.Helfgott2013.GaussianL2.phi
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)) (49 * x / t) :=
        (differentiable_phi_aux (49 * x / t)).hasDerivAt
      have hcomp := hphi.comp x hinner
      have hfin := (hcomp.const_mul (LeanLab.Helfgott2013.EtaTwo.etaTwo t)).div_const t
      simpa only [hW, hW', Function.comp_apply] using hfin)
  obtain ⟨-, hderiv⟩ := hmain
  have hstar' : Task580.starWeight =ᶠ[𝓝 s] (fun x : ℝ => ∫ t in (1 / 4 : ℝ)..1, W x t) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hstar x hx.le
  have h2 : HasDerivAt Task580.starWeight (∫ t in (1 / 4 : ℝ)..1, W' s t) s :=
    hderiv.congr_of_eventuallyEq hstar'
  rw [h2.deriv]
  set IL : ℝ → ℝ := fun t => ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
    Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) with hIL
  set IR : ℝ → ℝ := fun t => ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
    Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) with hIR
  set GLf : ℝ → ℝ := fun t => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
    (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t)) with hGLf
  set GRf : ℝ → ℝ := fun t => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
    ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1)) with hGRf
  have hptL : ∀ t ∈ Set.uIcc (1/4:ℝ) (1/2), W' s t = IL t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsup := LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support (t := t)
      (Set.mem_Icc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [if_pos ht.2] at hsup
    have hlog4 : 4 * (Real.log t + 2 * Real.log 2) = 4 * Real.log (4*t) := by
      have h1 : Real.log (4*t) = Real.log t + 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_mul (by norm_num) ht0.ne', Real.log_pow]
        push_cast
        ring
      rw [h1]
    have hcube : ((49*s)/t)^3 = ((49*s)/t)*((49*s)/t)*((49*s)/t) := by ring
    have hexp : Real.exp (-(((49*s)/t)^2)/2) = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
      congr 1
      ring
    simp only [hW', hIL, hsup, hlog4, deriv_phi_eq_aux, hcube, hexp]
  have hptR : ∀ t ∈ Set.uIcc (1/2:ℝ) 1, W' s t = IR t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsup := LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support (t := t)
      (Set.mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩)
    have heta : LeanLab.Helfgott2013.EtaTwo.etaTwo t = -4 * Real.log t := by
      by_cases h : t ≤ 1/2
      · have h12 : t = 1/2 := le_antisymm h ht.1
        subst h12
        rw [if_pos le_rfl] at hsup
        rw [hsup, show Real.log ((1:ℝ)/2) = -Real.log 2 by
          rw [show ((1:ℝ)/2) = 2⁻¹ by norm_num, Real.log_inv]]
        ring
      · rwa [if_neg h] at hsup
    have hcube : ((49*s)/t)^3 = ((49*s)/t)*((49*s)/t)*((49*s)/t) := by ring
    have hexp : Real.exp (-(((49*s)/t)^2)/2) = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
      congr 1
      ring
    simp only [hW', hIR, heta, deriv_phi_eq_aux, hcube, hexp]
  have hILc : ContinuousOn IL (Set.uIcc (1/4:ℝ) (1/2)) := by
    rw [hIL]
    exact continuousOn_etaStar_left (s := s)
  have hIRc : ContinuousOn IR (Set.uIcc (1/2:ℝ) 1) := by
    rw [hIR]
    exact continuousOn_etaStar_right (s := s)
  have hILi : IntervalIntegrable (W' s) volume (1/4) (1/2) :=
    IntervalIntegrable.congr (f := IL) (g := W' s)
      (fun t ht => (hptL t (Set.uIoc_subset_uIcc ht)).symm) hILc.intervalIntegrable
  have hIRi : IntervalIntegrable (W' s) volume (1/2) 1 :=
    IntervalIntegrable.congr (f := IR) (g := W' s)
      (fun t ht => (hptR t (Set.uIoc_subset_uIcc ht)).symm) hIRc.intervalIntegrable
  have hsplit : (∫ t in (1/4:ℝ)..1, W' s t) =
      (∫ t in (1/4:ℝ)..(1/2), W' s t) + (∫ t in (1/2:ℝ)..1, W' s t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hILi hIRi]
  rw [hsplit]
  have hLval : (∫ t in (1/4:ℝ)..(1/2), W' s t) = GRf (1/2) - GRf (1/4) := by
    rw [intervalIntegral.integral_congr hptL, hIL]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := GRf) ?_ hILc.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at ht
    have hd : DifferentiableAt ℝ (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1))) t := by
      have htne : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
      have htne4 : (4:ℝ) * t ≠ 0 := by positivity
      fun_prop (disch := first | exact htne | exact htne4)
    have hv := deriv_etaStar_left_val (s := s) (t := t) hs (by linarith [ht.1])
    rw [hGRf, ← hv]
    exact hd.hasDerivAt
  have hRval : (∫ t in (1/2:ℝ)..1, W' s t) = GLf 1 - GLf (1/2) := by
    rw [intervalIntegral.integral_congr hptR, hIR]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := GLf) ?_ hIRc.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    have hd : DifferentiableAt ℝ (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t))) t := by
      have htne : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
      have htne4 : (4:ℝ) * t ≠ 0 := by positivity
      fun_prop (disch := first | exact htne | exact htne4)
    have hv := deriv_etaStar_right_val (s := s) (t := t) hs (by linarith [ht.1])
    rw [hGLf, ← hv]
    exact hd.hasDerivAt
  rw [hLval, hRval]
  simp only [hGLf, hGRf]
  have e1 : Real.exp (-(49 * s * (1 / 2)⁻¹ * (49 * s * (1 / 2)⁻¹)) / 2)
      = Real.exp (-(2 * ((49*s)*(49*s)))) := by
    congr 1
    ring_nf
  have e2 : Real.exp (-(49 * s * 1⁻¹ * (49 * s * 1⁻¹)) / 2)
      = Real.exp (-(((49*s)*(49*s)))/2) := by
    congr 1
    ring_nf
  have e3 : Real.exp (-(49 * s * (1 / 4)⁻¹ * (49 * s * (1 / 4)⁻¹)) / 2)
      = Real.exp (-(8 * ((49*s)*(49*s)))) := by
    congr 1
    ring_nf
  have l1 : Real.log (4 * ((1:ℝ) / 2)) = Real.log 2 := by norm_num
  have l2 : Real.log (4 * ((1:ℝ) / 4)) = 0 := by
    have : (4:ℝ) * (1/4) = 1 := by norm_num
    rw [this, Real.log_one]
  have l3 : Real.log ((1:ℝ) / 2) = -Real.log 2 := by
    rw [show ((1:ℝ) / 2) = 2⁻¹ by norm_num, Real.log_inv]
  have l4 : Real.log (1:ℝ) = 0 := Real.log_one
  rw [e1, e2, e3, l1, l2, l3, l4]
  norm_num
  field_simp
  ring



-- conversion lemmas
private theorem taylor_sq_2_10 (A : ℝ) :
    (∑ k ∈ Finset.range 11, (-((2 : ℝ) * A ^ 2))^k / (k.factorial : ℝ))
      = 1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_sq_1_2_10 (A : ℝ) :
    (∑ k ∈ Finset.range 11, (-(A ^ 2 / 2))^k / (k.factorial : ℝ))
      = 1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_sq_8_10 (A : ℝ) :
    (∑ k ∈ Finset.range 11, (-((8 : ℝ) * A ^ 2))^k / (k.factorial : ℝ))
      = 1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_sq_2_8 (A : ℝ) :
    (∑ k ∈ Finset.range 9, (-((2 : ℝ) * A ^ 2))^k / (k.factorial : ℝ))
      = 1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_sq_1_2_8 (A : ℝ) :
    (∑ k ∈ Finset.range 9, (-(A ^ 2 / 2))^k / (k.factorial : ℝ))
      = 1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_sq_2_14 (A : ℝ) :
    (∑ k ∈ Finset.range 15, (-((2 : ℝ) * A ^ 2))^k / (k.factorial : ℝ))
      = 1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (-8/155925) * A^22 + (4/467775) * A^24 + (-8/6081075) * A^26 + (8/42567525) * A^28 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_lin_10 (A : ℝ) :
    (∑ k ∈ Finset.range 11, (-(((46/49) : ℝ) * A))^k / (k.factorial : ℝ))
      = 1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring
private theorem taylor_lin_8 (A : ℝ) :
    (∑ k ∈ Finset.range 9, (-(((46/49) : ℝ) * A))^k / (k.factorial : ℝ))
      = 1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- Certificate: `env_cert_F1_a` nonnegative on `[0,3/10]`. -/
private theorem env_cert_F1_a (A : ℝ) (h0 : (0) ≤ A) (h1 : A ≤ (((3 : ℝ) / 10))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 - ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 - (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 - ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 - (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) = ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (40451064658026085580065178146054078464 : ℝ) := by norm_num
  have hId : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) =
      (3946004096494994453600665600000000000000000000000 : ℝ) * (A - (0))^1 * ((((3 : ℝ) / 10)) - A)^21 + (76534199004045660486771946291200000000000000000000 : ℝ) * (A - (0))^2 * ((((3 : ℝ) / 10)) - A)^20 + (702179612324281431277246611456000000000000000000000 : ℝ) * (A - (0))^3 * ((((3 : ℝ) / 10)) - A)^19 + (4051022147521234725157481682534400000000000000000000 : ℝ) * (A - (0))^4 * ((((3 : ℝ) / 10)) - A)^18 + (16477838329395326207436573377495040000000000000000000 : ℝ) * (A - (0))^5 * ((((3 : ℝ) / 10)) - A)^17 + (50217173482304987127743432562263162880000000000000000 : ℝ) * (A - (0))^6 * ((((3 : ℝ) / 10)) - A)^16 + (118934912996782463359218564787431014400000000000000000 : ℝ) * (A - (0))^7 * ((((3 : ℝ) / 10)) - A)^15 + (224085647911942818786559099390770152448000000000000000 : ℝ) * (A - (0))^8 * ((((3 : ℝ) / 10)) - A)^14 + (340974383812349612915259136678761923788800000000000000 : ℝ) * (A - (0))^9 * ((((3 : ℝ) / 10)) - A)^13 + (422953361623687844141847486454643788961177600000000000 : ℝ) * (A - (0))^10 * ((((3 : ℝ) / 10)) - A)^12 + (429799255413849935724950935334802261135360000000000000 : ℝ) * (A - (0))^11 * ((((3 : ℝ) / 10)) - A)^11 + (358215874244978579102122848691574285584289280000000000 : ℝ) * (A - (0))^12 * ((((3 : ℝ) / 10)) - A)^10 + (244280912678056233587905653826367631961164800000000000 : ℝ) * (A - (0))^13 * ((((3 : ℝ) / 10)) - A)^9 + (135472156457514517245960575665208679495876318720000000 : ℝ) * (A - (0))^14 * ((((3 : ℝ) / 10)) - A)^8 + (60470376400293027723969837626294981218850549760000000 : ℝ) * (A - (0))^15 * ((((3 : ℝ) / 10)) - A)^7 + (21391105952754375562156103807021311655847608040000000 : ℝ) * (A - (0))^16 * ((((3 : ℝ) / 10)) - A)^6 + (5865034134885437711412064570090850309170911600000000 : ℝ) * (A - (0))^17 * ((((3 : ℝ) / 10)) - A)^5 + (1208131246015787120465796368342310716290019047224000 : ℝ) * (A - (0))^18 * ((((3 : ℝ) / 10)) - A)^4 + (179120300164891236810815572774499776450127708896000 : ℝ) * (A - (0))^19 * ((((3 : ℝ) / 10)) - A)^3 + (18070208152230989616307212867519903125683149526500 : ℝ) * (A - (0))^20 * ((((3 : ℝ) / 10)) - A)^2 + (1158966573660351652672391779767501529651041261000 : ℝ) * (A - (0))^21 * ((((3 : ℝ) / 10)) - A)^1 + (41174877534961540321262741388452776229000711977 : ℝ) * (A - (0))^22 * ((((3 : ℝ) / 10)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (0) := by linarith
  have hb : (0 : ℝ) ≤ (((3 : ℝ) / 10)) - A := by linarith
  have hsum : 0 ≤ (3946004096494994453600665600000000000000000000000 : ℝ) * (A - (0))^1 * ((((3 : ℝ) / 10)) - A)^21 + (76534199004045660486771946291200000000000000000000 : ℝ) * (A - (0))^2 * ((((3 : ℝ) / 10)) - A)^20 + (702179612324281431277246611456000000000000000000000 : ℝ) * (A - (0))^3 * ((((3 : ℝ) / 10)) - A)^19 + (4051022147521234725157481682534400000000000000000000 : ℝ) * (A - (0))^4 * ((((3 : ℝ) / 10)) - A)^18 + (16477838329395326207436573377495040000000000000000000 : ℝ) * (A - (0))^5 * ((((3 : ℝ) / 10)) - A)^17 + (50217173482304987127743432562263162880000000000000000 : ℝ) * (A - (0))^6 * ((((3 : ℝ) / 10)) - A)^16 + (118934912996782463359218564787431014400000000000000000 : ℝ) * (A - (0))^7 * ((((3 : ℝ) / 10)) - A)^15 + (224085647911942818786559099390770152448000000000000000 : ℝ) * (A - (0))^8 * ((((3 : ℝ) / 10)) - A)^14 + (340974383812349612915259136678761923788800000000000000 : ℝ) * (A - (0))^9 * ((((3 : ℝ) / 10)) - A)^13 + (422953361623687844141847486454643788961177600000000000 : ℝ) * (A - (0))^10 * ((((3 : ℝ) / 10)) - A)^12 + (429799255413849935724950935334802261135360000000000000 : ℝ) * (A - (0))^11 * ((((3 : ℝ) / 10)) - A)^11 + (358215874244978579102122848691574285584289280000000000 : ℝ) * (A - (0))^12 * ((((3 : ℝ) / 10)) - A)^10 + (244280912678056233587905653826367631961164800000000000 : ℝ) * (A - (0))^13 * ((((3 : ℝ) / 10)) - A)^9 + (135472156457514517245960575665208679495876318720000000 : ℝ) * (A - (0))^14 * ((((3 : ℝ) / 10)) - A)^8 + (60470376400293027723969837626294981218850549760000000 : ℝ) * (A - (0))^15 * ((((3 : ℝ) / 10)) - A)^7 + (21391105952754375562156103807021311655847608040000000 : ℝ) * (A - (0))^16 * ((((3 : ℝ) / 10)) - A)^6 + (5865034134885437711412064570090850309170911600000000 : ℝ) * (A - (0))^17 * ((((3 : ℝ) / 10)) - A)^5 + (1208131246015787120465796368342310716290019047224000 : ℝ) * (A - (0))^18 * ((((3 : ℝ) / 10)) - A)^4 + (179120300164891236810815572774499776450127708896000 : ℝ) * (A - (0))^19 * ((((3 : ℝ) / 10)) - A)^3 + (18070208152230989616307212867519903125683149526500 : ℝ) * (A - (0))^20 * ((((3 : ℝ) / 10)) - A)^2 + (1158966573660351652672391779767501529651041261000 : ℝ) * (A - (0))^21 * ((((3 : ℝ) / 10)) - A)^1 + (41174877534961540321262741388452776229000711977 : ℝ) * (A - (0))^22 * ((((3 : ℝ) / 10)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_F1_b` nonnegative on `[3/10,3/5]`. -/
private theorem env_cert_F1_b (A : ℝ) (h0 : (((3 : ℝ) / 10)) ≤ A) (h1 : A ≤ (((3 : ℝ) / 5))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 - ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 - (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 - ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 - (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) = ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (40451064658026085580065178146054078464 : ℝ) := by norm_num
  have hId : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) =
      (41174877534961540321262741388452776229000711977 : ℝ) * (A - (((3 : ℝ) / 10)))^0 * ((((3 : ℝ) / 5)) - A)^22 + (652728037877956121463168841324420624424990065988 : ℝ) * (A - (((3 : ℝ) / 10)))^1 * ((((3 : ℝ) / 5)) - A)^21 + (7439198900800683460913531160215204115936074431248 : ℝ) * (A - (((3 : ℝ) / 10)))^2 * ((((3 : ℝ) / 5)) - A)^20 + (77430595280379136354620820827333266811612384480640 : ℝ) * (A - (((3 : ℝ) / 10)))^3 * ((((3 : ℝ) / 5)) - A)^19 + (622621358391229324814629097604742241059524062064080 : ℝ) * (A - (((3 : ℝ) / 10)))^4 * ((((3 : ℝ) / 5)) - A)^18 + (3624639863710314177816554448872551507093185717994176 : ℝ) * (A - (((3 : ℝ) / 10)))^5 * ((((3 : ℝ) / 5)) - A)^17 + (15555883974786259541914219829866874252850314486081664 : ℝ) * (A - (((3 : ℝ) / 10)))^6 * ((((3 : ℝ) / 5)) - A)^16 + (50820960259925618164296092394761303266801629821374464 : ℝ) * (A - (((3 : ℝ) / 10)))^7 * ((((3 : ℝ) / 5)) - A)^15 + (129894316687795158236923524530568859248734006370378240 : ℝ) * (A - (((3 : ℝ) / 10)))^8 * ((((3 : ℝ) / 5)) - A)^14 + (265088937552394892018394101144430068566588734664878080 : ℝ) * (A - (((3 : ℝ) / 10)))^9 * ((((3 : ℝ) / 5)) - A)^13 + (438217769380629538408645684284022472258743352530321408 : ℝ) * (A - (((3 : ℝ) / 10)))^10 * ((((3 : ℝ) / 5)) - A)^12 + (592404018235804702711555562728745617417102700560515072 : ℝ) * (A - (((3 : ℝ) / 10)))^11 * ((((3 : ℝ) / 5)) - A)^11 + (658500960217876774982385895848452811905235400911429632 : ℝ) * (A - (((3 : ℝ) / 10)))^12 * ((((3 : ℝ) / 5)) - A)^10 + (603020617901886499592871480307789180118238937606881280 : ℝ) * (A - (((3 : ℝ) / 10)))^13 * ((((3 : ℝ) / 5)) - A)^9 + (454221837964315118777186101169867408034073232089743360 : ℝ) * (A - (((3 : ℝ) / 10)))^14 * ((((3 : ℝ) / 5)) - A)^8 + (279949262403098563329511823412341912299820466683510784 : ℝ) * (A - (((3 : ℝ) / 10)))^15 * ((((3 : ℝ) / 5)) - A)^7 + (139823276417415967549482787572703361961694130005671936 : ℝ) * (A - (((3 : ℝ) / 10)))^16 * ((((3 : ℝ) / 5)) - A)^6 + (55730674105087194997396851724315690173723048387280896 : ℝ) * (A - (((3 : ℝ) / 10)))^17 * ((((3 : ℝ) / 5)) - A)^5 + (17312371884321258848591927454311179051041428702494720 : ℝ) * (A - (((3 : ℝ) / 10)))^18 * ((((3 : ℝ) / 5)) - A)^4 + (4039477973376212469762160086190983450392698856407040 : ℝ) * (A - (((3 : ℝ) / 10)))^19 * ((((3 : ℝ) / 5)) - A)^3 + (665863314421652009367130918822874810827143052787712 : ℝ) * (A - (((3 : ℝ) / 10)))^20 * ((((3 : ℝ) / 5)) - A)^2 + (69101292859935995678254315894815207828078186201088 : ℝ) * (A - (((3 : ℝ) / 10)))^21 * ((((3 : ℝ) / 5)) - A)^1 + (3391337713487404754952654292822279931518420779008 : ℝ) * (A - (((3 : ℝ) / 10)))^22 * ((((3 : ℝ) / 5)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((3 : ℝ) / 10)) := by linarith
  have hb : (0 : ℝ) ≤ (((3 : ℝ) / 5)) - A := by linarith
  have hsum : 0 ≤ (41174877534961540321262741388452776229000711977 : ℝ) * (A - (((3 : ℝ) / 10)))^0 * ((((3 : ℝ) / 5)) - A)^22 + (652728037877956121463168841324420624424990065988 : ℝ) * (A - (((3 : ℝ) / 10)))^1 * ((((3 : ℝ) / 5)) - A)^21 + (7439198900800683460913531160215204115936074431248 : ℝ) * (A - (((3 : ℝ) / 10)))^2 * ((((3 : ℝ) / 5)) - A)^20 + (77430595280379136354620820827333266811612384480640 : ℝ) * (A - (((3 : ℝ) / 10)))^3 * ((((3 : ℝ) / 5)) - A)^19 + (622621358391229324814629097604742241059524062064080 : ℝ) * (A - (((3 : ℝ) / 10)))^4 * ((((3 : ℝ) / 5)) - A)^18 + (3624639863710314177816554448872551507093185717994176 : ℝ) * (A - (((3 : ℝ) / 10)))^5 * ((((3 : ℝ) / 5)) - A)^17 + (15555883974786259541914219829866874252850314486081664 : ℝ) * (A - (((3 : ℝ) / 10)))^6 * ((((3 : ℝ) / 5)) - A)^16 + (50820960259925618164296092394761303266801629821374464 : ℝ) * (A - (((3 : ℝ) / 10)))^7 * ((((3 : ℝ) / 5)) - A)^15 + (129894316687795158236923524530568859248734006370378240 : ℝ) * (A - (((3 : ℝ) / 10)))^8 * ((((3 : ℝ) / 5)) - A)^14 + (265088937552394892018394101144430068566588734664878080 : ℝ) * (A - (((3 : ℝ) / 10)))^9 * ((((3 : ℝ) / 5)) - A)^13 + (438217769380629538408645684284022472258743352530321408 : ℝ) * (A - (((3 : ℝ) / 10)))^10 * ((((3 : ℝ) / 5)) - A)^12 + (592404018235804702711555562728745617417102700560515072 : ℝ) * (A - (((3 : ℝ) / 10)))^11 * ((((3 : ℝ) / 5)) - A)^11 + (658500960217876774982385895848452811905235400911429632 : ℝ) * (A - (((3 : ℝ) / 10)))^12 * ((((3 : ℝ) / 5)) - A)^10 + (603020617901886499592871480307789180118238937606881280 : ℝ) * (A - (((3 : ℝ) / 10)))^13 * ((((3 : ℝ) / 5)) - A)^9 + (454221837964315118777186101169867408034073232089743360 : ℝ) * (A - (((3 : ℝ) / 10)))^14 * ((((3 : ℝ) / 5)) - A)^8 + (279949262403098563329511823412341912299820466683510784 : ℝ) * (A - (((3 : ℝ) / 10)))^15 * ((((3 : ℝ) / 5)) - A)^7 + (139823276417415967549482787572703361961694130005671936 : ℝ) * (A - (((3 : ℝ) / 10)))^16 * ((((3 : ℝ) / 5)) - A)^6 + (55730674105087194997396851724315690173723048387280896 : ℝ) * (A - (((3 : ℝ) / 10)))^17 * ((((3 : ℝ) / 5)) - A)^5 + (17312371884321258848591927454311179051041428702494720 : ℝ) * (A - (((3 : ℝ) / 10)))^18 * ((((3 : ℝ) / 5)) - A)^4 + (4039477973376212469762160086190983450392698856407040 : ℝ) * (A - (((3 : ℝ) / 10)))^19 * ((((3 : ℝ) / 5)) - A)^3 + (665863314421652009367130918822874810827143052787712 : ℝ) * (A - (((3 : ℝ) / 10)))^20 * ((((3 : ℝ) / 5)) - A)^2 + (69101292859935995678254315894815207828078186201088 : ℝ) * (A - (((3 : ℝ) / 10)))^21 * ((((3 : ℝ) / 5)) - A)^1 + (3391337713487404754952654292822279931518420779008 : ℝ) * (A - (((3 : ℝ) / 10)))^22 * ((((3 : ℝ) / 5)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (-26209/4802) * A^2 + (52900/117649) * A^3 + (3871773475/138355224) * A^4 + (27984100/847425747) * A^5 + (-54940188160289/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (45380362650641828245/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-15782430096235824738071581/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (445270581524016606463627482929/1223569551483486952057893888) * A^12 + (-29822521/71680) * A^14 + (95440805/229376) * A^16 + (-121197447/327680) * A^18 + (4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_F2_a` nonnegative on `[0,3/10]`. -/
private theorem env_cert_F2_a (A : ℝ) (h0 : (0) ≤ A) (h1 : A ≤ (((3 : ℝ) / 10))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 + ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 + (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 + ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 + (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) = ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (40451064658026085580065178146054078464 : ℝ) := by norm_num
  have hId : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) =
      (3946004096494994453600665600000000000000000000000 : ℝ) * (A - (0))^1 * ((((3 : ℝ) / 10)) - A)^21 + (86975325843371415810999307468800000000000000000000 : ℝ) * (A - (0))^2 * ((((3 : ℝ) / 10)) - A)^20 + (911002149110796537761793835008000000000000000000000 : ℝ) * (A - (0))^3 * ((((3 : ℝ) / 10)) - A)^19 + (6028963113146007499390802415616000000000000000000000 : ℝ) * (A - (0))^4 * ((((3 : ℝ) / 10)) - A)^18 + (28275006516978514004397963088035840000000000000000000 : ℝ) * (A - (0))^5 * ((((3 : ℝ) / 10)) - A)^17 + (99907397571444747003141749886257233920000000000000000 : ℝ) * (A - (0))^6 * ((((3 : ℝ) / 10)) - A)^16 + (276046530793893622565948328742331351040000000000000000 : ℝ) * (A - (0))^7 * ((((3 : ℝ) / 10)) - A)^15 + (610998131952537109685293028759534435328000000000000000 : ℝ) * (A - (0))^8 * ((((3 : ℝ) / 10)) - A)^14 + (1100915773120134355472320933044339119308800000000000000 : ℝ) * (A - (0))^9 * ((((3 : ℝ) / 10)) - A)^13 + (1631995566425798605796699162141931966999142400000000000 : ℝ) * (A - (0))^10 * ((((3 : ℝ) / 10)) - A)^12 + (2003268555162035539774442774882910504470937600000000000 : ℝ) * (A - (0))^11 * ((((3 : ℝ) / 10)) - A)^11 + (2042440817082237007553213216719254363791700480000000000 : ℝ) * (A - (0))^12 * ((((3 : ℝ) / 10)) - A)^10 + (1729634579983598751804944942538585542290764800000000000 : ℝ) * (A - (0))^13 * ((((3 : ℝ) / 10)) - A)^9 + (1212904872632503552737888613152705557215854881280000000 : ℝ) * (A - (0))^14 * ((((3 : ℝ) / 10)) - A)^8 + (699787287062233439161397624782345072369936650240000000 : ℝ) * (A - (0))^15 * ((((3 : ℝ) / 10)) - A)^7 + (328682174428004275292407833373817503468837191960000000 : ℝ) * (A - (0))^16 * ((((3 : ℝ) / 10)) - A)^6 + (123669469245825658195710642195960695422392608400000000 : ℝ) * (A - (0))^17 * ((((3 : ℝ) / 10)) - A)^5 + (36384751062610749241255015311430033970711580952776000 : ℝ) * (A - (0))^18 * ((((3 : ℝ) / 10)) - A)^4 + (8064083239313608228002371300831935937393072291104000 : ℝ) * (A - (0))^19 * ((((3 : ℝ) / 10)) - A)^3 + (1266241416046785769504450713217822309789516850473500 : ℝ) * (A - (0))^20 * ((((3 : ℝ) / 10)) - A)^2 + (125571479274917842850976507754020335705548958739000 : ℝ) * (A - (0))^21 * ((((3 : ℝ) / 10)) - A)^1 + (5913746306076766936203403872594177950926693898977 : ℝ) * (A - (0))^22 * ((((3 : ℝ) / 10)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (0) := by linarith
  have hb : (0 : ℝ) ≤ (((3 : ℝ) / 10)) - A := by linarith
  have hsum : 0 ≤ (3946004096494994453600665600000000000000000000000 : ℝ) * (A - (0))^1 * ((((3 : ℝ) / 10)) - A)^21 + (86975325843371415810999307468800000000000000000000 : ℝ) * (A - (0))^2 * ((((3 : ℝ) / 10)) - A)^20 + (911002149110796537761793835008000000000000000000000 : ℝ) * (A - (0))^3 * ((((3 : ℝ) / 10)) - A)^19 + (6028963113146007499390802415616000000000000000000000 : ℝ) * (A - (0))^4 * ((((3 : ℝ) / 10)) - A)^18 + (28275006516978514004397963088035840000000000000000000 : ℝ) * (A - (0))^5 * ((((3 : ℝ) / 10)) - A)^17 + (99907397571444747003141749886257233920000000000000000 : ℝ) * (A - (0))^6 * ((((3 : ℝ) / 10)) - A)^16 + (276046530793893622565948328742331351040000000000000000 : ℝ) * (A - (0))^7 * ((((3 : ℝ) / 10)) - A)^15 + (610998131952537109685293028759534435328000000000000000 : ℝ) * (A - (0))^8 * ((((3 : ℝ) / 10)) - A)^14 + (1100915773120134355472320933044339119308800000000000000 : ℝ) * (A - (0))^9 * ((((3 : ℝ) / 10)) - A)^13 + (1631995566425798605796699162141931966999142400000000000 : ℝ) * (A - (0))^10 * ((((3 : ℝ) / 10)) - A)^12 + (2003268555162035539774442774882910504470937600000000000 : ℝ) * (A - (0))^11 * ((((3 : ℝ) / 10)) - A)^11 + (2042440817082237007553213216719254363791700480000000000 : ℝ) * (A - (0))^12 * ((((3 : ℝ) / 10)) - A)^10 + (1729634579983598751804944942538585542290764800000000000 : ℝ) * (A - (0))^13 * ((((3 : ℝ) / 10)) - A)^9 + (1212904872632503552737888613152705557215854881280000000 : ℝ) * (A - (0))^14 * ((((3 : ℝ) / 10)) - A)^8 + (699787287062233439161397624782345072369936650240000000 : ℝ) * (A - (0))^15 * ((((3 : ℝ) / 10)) - A)^7 + (328682174428004275292407833373817503468837191960000000 : ℝ) * (A - (0))^16 * ((((3 : ℝ) / 10)) - A)^6 + (123669469245825658195710642195960695422392608400000000 : ℝ) * (A - (0))^17 * ((((3 : ℝ) / 10)) - A)^5 + (36384751062610749241255015311430033970711580952776000 : ℝ) * (A - (0))^18 * ((((3 : ℝ) / 10)) - A)^4 + (8064083239313608228002371300831935937393072291104000 : ℝ) * (A - (0))^19 * ((((3 : ℝ) / 10)) - A)^3 + (1266241416046785769504450713217822309789516850473500 : ℝ) * (A - (0))^20 * ((((3 : ℝ) / 10)) - A)^2 + (125571479274917842850976507754020335705548958739000 : ℝ) * (A - (0))^21 * ((((3 : ℝ) / 10)) - A)^1 + (5913746306076766936203403872594177950926693898977 : ℝ) * (A - (0))^22 * ((((3 : ℝ) / 10)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_F2_b` nonnegative on `[3/10,3/5]`. -/
private theorem env_cert_F2_b (A : ℝ) (h0 : (((3 : ℝ) / 10)) ≤ A) (h1 : A ≤ (((3 : ℝ) / 5))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 + ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 + (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8 + (-7204610645852/4616552550076122915) * A^9 + (165706044854596/1131055374768650114175) * A^10) - ((((46 / 49 : ℝ)) * A) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + (-1/185794560) * A^18 + (1/3715891200) * A^20 + ((A ^ 2 / 2) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 - 8 * A^2 + 32 * A^4 + (-256/3) * A^6 + (512/3) * A^8 + (-4096/15) * A^10 + (16384/45) * A^12 + (-131072/315) * A^14 + (131072/315) * A^16 + (-1048576/2835) * A^18 + (4194304/14175) * A^20 + (((8 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)))) = ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (40451064658026085580065178146054078464 : ℝ) := by norm_num
  have hId : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) =
      (5913746306076766936203403872594177950926693898977 : ℝ) * (A - (((3 : ℝ) / 10)))^0 * ((((3 : ℝ) / 5)) - A)^22 + (134633358192459902341973262640123494135225572815988 : ℝ) * (A - (((3 : ℝ) / 10)))^1 * ((((3 : ℝ) / 5)) - A)^21 + (1456540873315169018815382565825988636812725746090248 : ℝ) * (A - (((3 : ℝ) / 10)))^2 * ((((3 : ℝ) / 5)) - A)^20 + (9962885302492603211381326424864146816943345222472640 : ℝ) * (A - (((3 : ℝ) / 10)))^3 * ((((3 : ℝ) / 5)) - A)^19 + (48357392342349775679403794671007639259226973203992080 : ℝ) * (A - (((3 : ℝ) / 10)))^4 * ((((3 : ℝ) / 5)) - A)^18 + (177188539473425448942302063856671093573902074597610176 : ℝ) * (A - (((3 : ℝ) / 10)))^5 * ((((3 : ℝ) / 5)) - A)^17 + (509030755345322337512734414068480321643899893969009664 : ℝ) * (A - (((3 : ℝ) / 10)))^6 * ((((3 : ℝ) / 5)) - A)^16 + (1175358567884827944853742309730448528326749951687614464 : ℝ) * (A - (((3 : ℝ) / 10)))^7 * ((((3 : ℝ) / 5)) - A)^15 + (2218308521114300079682645326300414309923660424288330240 : ℝ) * (A - (((3 : ℝ) / 10)))^8 * ((((3 : ℝ) / 5)) - A)^14 + (3461424371930572349801173806908244358926179716273326080 : ℝ) * (A - (((3 : ℝ) / 10)))^9 * ((((3 : ℝ) / 5)) - A)^13 + (4498759254221353873656941029817975991818934619909009408 : ℝ) * (A - (((3 : ℝ) / 10)))^10 * ((((3 : ℝ) / 5)) - A)^12 + (4890709742846066165644308710965917547093680366579843072 : ℝ) * (A - (((3 : ℝ) / 10)))^11 * ((((3 : ℝ) / 5)) - A)^11 + (4453661287784765795987688564579103755651914888845893632 : ℝ) * (A - (((3 : ℝ) / 10)))^12 * ((((3 : ℝ) / 5)) - A)^10 + (3393095573409770873563432831836427889990542677404385280 : ℝ) * (A - (((3 : ℝ) / 10)))^13 * ((((3 : ℝ) / 5)) - A)^9 + (2154086751997969094766685658759249878884738330067599360 : ℝ) * (A - (((3 : ℝ) / 10)))^14 * ((((3 : ℝ) / 5)) - A)^8 + (1131310311216606284280107749285220174153648079617654784 : ℝ) * (A - (((3 : ℝ) / 10)))^15 * ((((3 : ℝ) / 5)) - A)^7 + (486042984788225668523698012759534658282057248007847936 : ℝ) * (A - (((3 : ℝ) / 10)))^16 * ((((3 : ℝ) / 5)) - A)^6 + (167995611017855060273951639578930129194439524328144896 : ℝ) * (A - (((3 : ℝ) / 10)))^17 * ((((3 : ℝ) / 5)) - A)^5 + (45572254513332414949312798677548593279716978361630720 : ℝ) * (A - (((3 : ℝ) / 10)))^18 * ((((3 : ℝ) / 5)) - A)^4 + (9341318815737300075364581146671942113600230433751040 : ℝ) * (A - (((3 : ℝ) / 10)))^19 * ((((3 : ℝ) / 5)) - A)^3 + (1359483963400720388226920945999165206628015734259712 : ℝ) * (A - (((3 : ℝ) / 10)))^20 * ((((3 : ℝ) / 5)) - A)^2 + (125034634560497872461374253055755402303266344665088 : ℝ) * (A - (((3 : ℝ) / 10)))^21 * ((((3 : ℝ) / 5)) - A)^1 + (5449199448571666789384301483022326640131082027008 : ℝ) * (A - (((3 : ℝ) / 10)))^22 * ((((3 : ℝ) / 5)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((3 : ℝ) / 10)) := by linarith
  have hb : (0 : ℝ) ≤ (((3 : ℝ) / 5)) - A := by linarith
  have hsum : 0 ≤ (5913746306076766936203403872594177950926693898977 : ℝ) * (A - (((3 : ℝ) / 10)))^0 * ((((3 : ℝ) / 5)) - A)^22 + (134633358192459902341973262640123494135225572815988 : ℝ) * (A - (((3 : ℝ) / 10)))^1 * ((((3 : ℝ) / 5)) - A)^21 + (1456540873315169018815382565825988636812725746090248 : ℝ) * (A - (((3 : ℝ) / 10)))^2 * ((((3 : ℝ) / 5)) - A)^20 + (9962885302492603211381326424864146816943345222472640 : ℝ) * (A - (((3 : ℝ) / 10)))^3 * ((((3 : ℝ) / 5)) - A)^19 + (48357392342349775679403794671007639259226973203992080 : ℝ) * (A - (((3 : ℝ) / 10)))^4 * ((((3 : ℝ) / 5)) - A)^18 + (177188539473425448942302063856671093573902074597610176 : ℝ) * (A - (((3 : ℝ) / 10)))^5 * ((((3 : ℝ) / 5)) - A)^17 + (509030755345322337512734414068480321643899893969009664 : ℝ) * (A - (((3 : ℝ) / 10)))^6 * ((((3 : ℝ) / 5)) - A)^16 + (1175358567884827944853742309730448528326749951687614464 : ℝ) * (A - (((3 : ℝ) / 10)))^7 * ((((3 : ℝ) / 5)) - A)^15 + (2218308521114300079682645326300414309923660424288330240 : ℝ) * (A - (((3 : ℝ) / 10)))^8 * ((((3 : ℝ) / 5)) - A)^14 + (3461424371930572349801173806908244358926179716273326080 : ℝ) * (A - (((3 : ℝ) / 10)))^9 * ((((3 : ℝ) / 5)) - A)^13 + (4498759254221353873656941029817975991818934619909009408 : ℝ) * (A - (((3 : ℝ) / 10)))^10 * ((((3 : ℝ) / 5)) - A)^12 + (4890709742846066165644308710965917547093680366579843072 : ℝ) * (A - (((3 : ℝ) / 10)))^11 * ((((3 : ℝ) / 5)) - A)^11 + (4453661287784765795987688564579103755651914888845893632 : ℝ) * (A - (((3 : ℝ) / 10)))^12 * ((((3 : ℝ) / 5)) - A)^10 + (3393095573409770873563432831836427889990542677404385280 : ℝ) * (A - (((3 : ℝ) / 10)))^13 * ((((3 : ℝ) / 5)) - A)^9 + (2154086751997969094766685658759249878884738330067599360 : ℝ) * (A - (((3 : ℝ) / 10)))^14 * ((((3 : ℝ) / 5)) - A)^8 + (1131310311216606284280107749285220174153648079617654784 : ℝ) * (A - (((3 : ℝ) / 10)))^15 * ((((3 : ℝ) / 5)) - A)^7 + (486042984788225668523698012759534658282057248007847936 : ℝ) * (A - (((3 : ℝ) / 10)))^16 * ((((3 : ℝ) / 5)) - A)^6 + (167995611017855060273951639578930129194439524328144896 : ℝ) * (A - (((3 : ℝ) / 10)))^17 * ((((3 : ℝ) / 5)) - A)^5 + (45572254513332414949312798677548593279716978361630720 : ℝ) * (A - (((3 : ℝ) / 10)))^18 * ((((3 : ℝ) / 5)) - A)^4 + (9341318815737300075364581146671942113600230433751040 : ℝ) * (A - (((3 : ℝ) / 10)))^19 * ((((3 : ℝ) / 5)) - A)^3 + (1359483963400720388226920945999165206628015734259712 : ℝ) * (A - (((3 : ℝ) / 10)))^20 * ((((3 : ℝ) / 5)) - A)^2 + (125034634560497872461374253055755402303266344665088 : ℝ) * (A - (((3 : ℝ) / 10)))^21 * ((((3 : ℝ) / 5)) - A)^1 + (5449199448571666789384301483022326640131082027008 : ℝ) * (A - (((3 : ℝ) / 10)))^22 * ((((3 : ℝ) / 5)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (40451064658026085580065178146054078464 : ℝ) * ((50/49) * A + (17009/4802) * A^2 + (52900/117649) * A^3 + (-3910707875/138355224) * A^4 + (27984100/847425747) * A^5 + (54931949641249/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-45380432381466982805/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (15782429911797792204260381/57910035188154885845760) * A^10 + (331412089709192/2216868534546554223783) * A^11 + (-445270581586459946758274602801/1223569551483486952057893888) * A^12 + (29822521/71680) * A^14 + (-95440805/229376) * A^16 + (121197447/327680) * A^18 + (-4886709025/16515072) * A^20 + (-703687777321/1634992128) * A^22) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_G1_a` nonnegative on `[3/5,4/5]`. -/
private theorem env_cert_G1_a (A : ℝ) (h0 : (((3 : ℝ) / 5)) ≤ A) (h1 : A ≤ (((4 : ℝ) / 5))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 - ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 - ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)))) = ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7412484504083825388257280 : ℝ) := by norm_num
  have hId : (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) =
      (5947784872660269979018644785616817704 : ℝ) * (A - (((3 : ℝ) / 5)))^0 * ((((4 : ℝ) / 5)) - A)^18 + (118873726823311916535785577046708893546 : ℝ) * (A - (((3 : ℝ) / 5)))^1 * ((((4 : ℝ) / 5)) - A)^17 + (1109127452135343957526702657522389880113 : ℝ) * (A - (((3 : ℝ) / 5)))^2 * ((((4 : ℝ) / 5)) - A)^16 + (6432151385703360566953674758864958939648 : ℝ) * (A - (((3 : ℝ) / 5)))^3 * ((((4 : ℝ) / 5)) - A)^15 + (26020991301915579042794694805193073348240 : ℝ) * (A - (((3 : ℝ) / 5)))^4 * ((((4 : ℝ) / 5)) - A)^14 + (78070513300745202115360645799644121647296 : ℝ) * (A - (((3 : ℝ) / 5)))^5 * ((((4 : ℝ) / 5)) - A)^13 + (180199321256359120700195565858674481445344 : ℝ) * (A - (((3 : ℝ) / 5)))^6 * ((((4 : ℝ) / 5)) - A)^12 + (327415783307300490810233006775485812726272 : ℝ) * (A - (((3 : ℝ) / 5)))^7 * ((((4 : ℝ) / 5)) - A)^11 + (475023967537161792844174321663310070306432 : ℝ) * (A - (((3 : ℝ) / 5)))^8 * ((((4 : ℝ) / 5)) - A)^10 + (554691214627892321102035910445206784560640 : ℝ) * (A - (((3 : ℝ) / 5)))^9 * ((((4 : ℝ) / 5)) - A)^9 + (522777341310896620885862436354857207898368 : ℝ) * (A - (((3 : ℝ) / 5)))^10 * ((((4 : ℝ) / 5)) - A)^8 + (396856328016368677797379230093584564764672 : ℝ) * (A - (((3 : ℝ) / 5)))^11 * ((((4 : ℝ) / 5)) - A)^7 + (240932190405723360260867962890412481939456 : ℝ) * (A - (((3 : ℝ) / 5)))^12 * ((((4 : ℝ) / 5)) - A)^6 + (115420758056835877841398947618997070749696 : ℝ) * (A - (((3 : ℝ) / 5)))^13 * ((((4 : ℝ) / 5)) - A)^5 + (42681496373537750489040072737231054581760 : ℝ) * (A - (((3 : ℝ) / 5)))^14 * ((((4 : ℝ) / 5)) - A)^4 + (11758133089596381795191837584244699496448 : ℝ) * (A - (((3 : ℝ) / 5)))^15 * ((((4 : ℝ) / 5)) - A)^3 + (2272789551248772042443247218563279142912 : ℝ) * (A - (((3 : ℝ) / 5)))^16 * ((((4 : ℝ) / 5)) - A)^2 + (275114804660637467159159010552043012096 : ℝ) * (A - (((3 : ℝ) / 5)))^17 * ((((4 : ℝ) / 5)) - A)^1 + (15697342075260877529967328168411037696 : ℝ) * (A - (((3 : ℝ) / 5)))^18 * ((((4 : ℝ) / 5)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((3 : ℝ) / 5)) := by linarith
  have hb : (0 : ℝ) ≤ (((4 : ℝ) / 5)) - A := by linarith
  have hsum : 0 ≤ (5947784872660269979018644785616817704 : ℝ) * (A - (((3 : ℝ) / 5)))^0 * ((((4 : ℝ) / 5)) - A)^18 + (118873726823311916535785577046708893546 : ℝ) * (A - (((3 : ℝ) / 5)))^1 * ((((4 : ℝ) / 5)) - A)^17 + (1109127452135343957526702657522389880113 : ℝ) * (A - (((3 : ℝ) / 5)))^2 * ((((4 : ℝ) / 5)) - A)^16 + (6432151385703360566953674758864958939648 : ℝ) * (A - (((3 : ℝ) / 5)))^3 * ((((4 : ℝ) / 5)) - A)^15 + (26020991301915579042794694805193073348240 : ℝ) * (A - (((3 : ℝ) / 5)))^4 * ((((4 : ℝ) / 5)) - A)^14 + (78070513300745202115360645799644121647296 : ℝ) * (A - (((3 : ℝ) / 5)))^5 * ((((4 : ℝ) / 5)) - A)^13 + (180199321256359120700195565858674481445344 : ℝ) * (A - (((3 : ℝ) / 5)))^6 * ((((4 : ℝ) / 5)) - A)^12 + (327415783307300490810233006775485812726272 : ℝ) * (A - (((3 : ℝ) / 5)))^7 * ((((4 : ℝ) / 5)) - A)^11 + (475023967537161792844174321663310070306432 : ℝ) * (A - (((3 : ℝ) / 5)))^8 * ((((4 : ℝ) / 5)) - A)^10 + (554691214627892321102035910445206784560640 : ℝ) * (A - (((3 : ℝ) / 5)))^9 * ((((4 : ℝ) / 5)) - A)^9 + (522777341310896620885862436354857207898368 : ℝ) * (A - (((3 : ℝ) / 5)))^10 * ((((4 : ℝ) / 5)) - A)^8 + (396856328016368677797379230093584564764672 : ℝ) * (A - (((3 : ℝ) / 5)))^11 * ((((4 : ℝ) / 5)) - A)^7 + (240932190405723360260867962890412481939456 : ℝ) * (A - (((3 : ℝ) / 5)))^12 * ((((4 : ℝ) / 5)) - A)^6 + (115420758056835877841398947618997070749696 : ℝ) * (A - (((3 : ℝ) / 5)))^13 * ((((4 : ℝ) / 5)) - A)^5 + (42681496373537750489040072737231054581760 : ℝ) * (A - (((3 : ℝ) / 5)))^14 * ((((4 : ℝ) / 5)) - A)^4 + (11758133089596381795191837584244699496448 : ℝ) * (A - (((3 : ℝ) / 5)))^15 * ((((4 : ℝ) / 5)) - A)^3 + (2272789551248772042443247218563279142912 : ℝ) * (A - (((3 : ℝ) / 5)))^16 * ((((4 : ℝ) / 5)) - A)^2 + (275114804660637467159159010552043012096 : ℝ) * (A - (((3 : ℝ) / 5)))^17 * ((((4 : ℝ) / 5)) - A)^1 + (15697342075260877529967328168411037696 : ℝ) * (A - (((3 : ℝ) / 5)))^18 * ((((4 : ℝ) / 5)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_G1_b` nonnegative on `[4/5,1]`. -/
private theorem env_cert_G1_b (A : ℝ) (h0 : (((4 : ℝ) / 5)) ≤ A) (h1 : A ≤ (1)) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 - ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) - (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 - ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)))) = ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7412484504083825388257280 : ℝ) := by norm_num
  have hId : (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) =
      (15697342075260877529967328168411037696 : ℝ) * (A - (((4 : ℝ) / 5)))^0 * ((1) - A)^18 + (289989510048754123919664803510754344960 : ℝ) * (A - (((4 : ℝ) / 5)))^1 * ((1) - A)^17 + (2525659542846755207371845698861371801600 : ℝ) * (A - (((4 : ℝ) / 5)))^2 * ((1) - A)^16 + (13780927882280549944036289952856088576000 : ℝ) * (A - (((4 : ℝ) / 5)))^3 * ((1) - A)^15 + (52793818935961619527418979842554478080000 : ℝ) * (A - (((4 : ℝ) / 5)))^4 * ((1) - A)^14 + (150805131715891140252445888884656000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^5 * ((1) - A)^13 + (332900617697502708700184093163706144000000 : ℝ) * (A - (((4 : ℝ) / 5)))^6 * ((1) - A)^12 + (580713585567432629388212089902978560000000 : ℝ) * (A - (((4 : ℝ) / 5)))^7 * ((1) - A)^11 + (811540094720675740442288979944409700000000 : ℝ) * (A - (((4 : ℝ) / 5)))^8 * ((1) - A)^10 + (915406868428261939191073872639527000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^9 * ((1) - A)^9 + (835452966082141142428698652172886250000000 : ℝ) * (A - (((4 : ℝ) / 5)))^10 * ((1) - A)^8 + (615484845079875739234847599791275000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^11 * ((1) - A)^7 + (363308611100720280363088335548992187500000 : ℝ) * (A - (((4 : ℝ) / 5)))^12 * ((1) - A)^6 + (169502335272494435991635282759609375000000 : ℝ) * (A - (((4 : ℝ) / 5)))^13 * ((1) - A)^5 + (61131249967604419882061317401660156250000 : ℝ) * (A - (((4 : ℝ) / 5)))^14 * ((1) - A)^4 + (16444829097383879491519520269531250000000 : ℝ) * (A - (((4 : ℝ) / 5)))^15 * ((1) - A)^3 + (3107222432705366458164736911773681640625 : ℝ) * (A - (((4 : ℝ) / 5)))^16 * ((1) - A)^2 + (367980998942330747443389759826660156250 : ℝ) * (A - (((4 : ℝ) / 5)))^17 * ((1) - A)^1 + (20555730378104436492483245849609375000 : ℝ) * (A - (((4 : ℝ) / 5)))^18 * ((1) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((4 : ℝ) / 5)) := by linarith
  have hb : (0 : ℝ) ≤ (1) - A := by linarith
  have hsum : 0 ≤ (15697342075260877529967328168411037696 : ℝ) * (A - (((4 : ℝ) / 5)))^0 * ((1) - A)^18 + (289989510048754123919664803510754344960 : ℝ) * (A - (((4 : ℝ) / 5)))^1 * ((1) - A)^17 + (2525659542846755207371845698861371801600 : ℝ) * (A - (((4 : ℝ) / 5)))^2 * ((1) - A)^16 + (13780927882280549944036289952856088576000 : ℝ) * (A - (((4 : ℝ) / 5)))^3 * ((1) - A)^15 + (52793818935961619527418979842554478080000 : ℝ) * (A - (((4 : ℝ) / 5)))^4 * ((1) - A)^14 + (150805131715891140252445888884656000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^5 * ((1) - A)^13 + (332900617697502708700184093163706144000000 : ℝ) * (A - (((4 : ℝ) / 5)))^6 * ((1) - A)^12 + (580713585567432629388212089902978560000000 : ℝ) * (A - (((4 : ℝ) / 5)))^7 * ((1) - A)^11 + (811540094720675740442288979944409700000000 : ℝ) * (A - (((4 : ℝ) / 5)))^8 * ((1) - A)^10 + (915406868428261939191073872639527000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^9 * ((1) - A)^9 + (835452966082141142428698652172886250000000 : ℝ) * (A - (((4 : ℝ) / 5)))^10 * ((1) - A)^8 + (615484845079875739234847599791275000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^11 * ((1) - A)^7 + (363308611100720280363088335548992187500000 : ℝ) * (A - (((4 : ℝ) / 5)))^12 * ((1) - A)^6 + (169502335272494435991635282759609375000000 : ℝ) * (A - (((4 : ℝ) / 5)))^13 * ((1) - A)^5 + (61131249967604419882061317401660156250000 : ℝ) * (A - (((4 : ℝ) / 5)))^14 * ((1) - A)^4 + (16444829097383879491519520269531250000000 : ℝ) * (A - (((4 : ℝ) / 5)))^15 * ((1) - A)^3 + (3107222432705366458164736911773681640625 : ℝ) * (A - (((4 : ℝ) / 5)))^16 * ((1) - A)^2 + (367980998942330747443389759826660156250 : ℝ) * (A - (((4 : ℝ) / 5)))^17 * ((1) - A)^1 + (20555730378104436492483245849609375000 : ℝ) * (A - (((4 : ℝ) / 5)))^18 * ((1) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7412484504083825388257280 : ℝ) * ((-1) + (50/49) * A + (12207/4802) * A^2 + (52900/117649) * A^3 + (-555593693/138355224) * A^4 + (27984100/847425747) * A^5 + (1753724215007/664381785648) * A^6 + (5921435560/6104007655641) * A^7 + (-356657443354965611/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (30870086923986489971683/57910035188154885845760) * A^10 + (-8191/46080) * A^12 + (4681/92160) * A^14 + (-131071/10321920) * A^16 + (-174763/30965760) * A^18) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_G2_a` nonnegative on `[3/5,4/5]`. -/
private theorem env_cert_G2_a (A : ℝ) (h0 : (((3 : ℝ) / 5)) ≤ A) (h1 : A ≤ (((4 : ℝ) / 5))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 - (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/16))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 - (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/16))) = (((15/16)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7412484504083825388257280 : ℝ) := by norm_num
  have hId : (7412484504083825388257280 : ℝ) * (((15/16)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) =
      (11998058390444852769065922246146763654 : ℝ) * (A - (((3 : ℝ) / 5)))^0 * ((((4 : ℝ) / 5)) - A)^18 + (207021061051998614781218965195617059046 : ℝ) * (A - (((3 : ℝ) / 5)))^1 * ((((4 : ℝ) / 5)) - A)^17 + (1684483084130820324997043665137304249263 : ℝ) * (A - (((3 : ℝ) / 5)))^2 * ((((4 : ℝ) / 5)) - A)^16 + (8587827239187875127676943906341754869248 : ℝ) * (A - (((3 : ℝ) / 5)))^3 * ((((4 : ℝ) / 5)) - A)^15 + (30739591635588420218598438806040495696240 : ℝ) * (A - (((3 : ℝ) / 5)))^4 * ((((4 : ℝ) / 5)) - A)^14 + (82032181613201006247525645445547869452096 : ℝ) * (A - (((3 : ℝ) / 5)))^5 * ((((4 : ℝ) / 5)) - A)^13 + (169132075832112381962360772800529048397344 : ℝ) * (A - (((3 : ℝ) / 5)))^6 * ((((4 : ℝ) / 5)) - A)^12 + (275457587940942944313457533165596541199872 : ℝ) * (A - (((3 : ℝ) / 5)))^7 * ((((4 : ℝ) / 5)) - A)^11 + (359228394306329263026106304072794245224832 : ℝ) * (A - (((3 : ℝ) / 5)))^8 * ((((4 : ℝ) / 5)) - A)^10 + (377900645456414490319724230741629238448640 : ℝ) * (A - (((3 : ℝ) / 5)))^9 * ((((4 : ℝ) / 5)) - A)^9 + (321418539729192054602546042847546019712768 : ℝ) * (A - (((3 : ℝ) / 5)))^10 * ((((4 : ℝ) / 5)) - A)^8 + (220486094929363316701776366117279171100672 : ℝ) * (A - (((3 : ℝ) / 5)))^11 * ((((4 : ℝ) / 5)) - A)^7 + (121067982557168866266263901473637090400256 : ℝ) * (A - (((3 : ℝ) / 5)))^12 * ((((4 : ℝ) / 5)) - A)^6 + (52485263625312423588775020504048819920896 : ℝ) * (A - (((3 : ℝ) / 5)))^13 * ((((4 : ℝ) / 5)) - A)^5 + (17566789264979259930776423153686036213760 : ℝ) * (A - (((3 : ℝ) / 5)))^14 * ((((4 : ℝ) / 5)) - A)^4 + (4379486879758203367021571429521377230848 : ℝ) * (A - (((3 : ℝ) / 5)))^15 * ((((4 : ℝ) / 5)) - A)^3 + (765706902286348040857262962098240038912 : ℝ) * (A - (((3 : ℝ) / 5)))^16 * ((((4 : ℝ) / 5)) - A)^2 + (83767058241667516097514835985450192896 : ℝ) * (A - (((3 : ℝ) / 5)))^17 * ((((4 : ℝ) / 5)) - A)^1 + (4314433296066529726581902522514384896 : ℝ) * (A - (((3 : ℝ) / 5)))^18 * ((((4 : ℝ) / 5)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((3 : ℝ) / 5)) := by linarith
  have hb : (0 : ℝ) ≤ (((4 : ℝ) / 5)) - A := by linarith
  have hsum : 0 ≤ (11998058390444852769065922246146763654 : ℝ) * (A - (((3 : ℝ) / 5)))^0 * ((((4 : ℝ) / 5)) - A)^18 + (207021061051998614781218965195617059046 : ℝ) * (A - (((3 : ℝ) / 5)))^1 * ((((4 : ℝ) / 5)) - A)^17 + (1684483084130820324997043665137304249263 : ℝ) * (A - (((3 : ℝ) / 5)))^2 * ((((4 : ℝ) / 5)) - A)^16 + (8587827239187875127676943906341754869248 : ℝ) * (A - (((3 : ℝ) / 5)))^3 * ((((4 : ℝ) / 5)) - A)^15 + (30739591635588420218598438806040495696240 : ℝ) * (A - (((3 : ℝ) / 5)))^4 * ((((4 : ℝ) / 5)) - A)^14 + (82032181613201006247525645445547869452096 : ℝ) * (A - (((3 : ℝ) / 5)))^5 * ((((4 : ℝ) / 5)) - A)^13 + (169132075832112381962360772800529048397344 : ℝ) * (A - (((3 : ℝ) / 5)))^6 * ((((4 : ℝ) / 5)) - A)^12 + (275457587940942944313457533165596541199872 : ℝ) * (A - (((3 : ℝ) / 5)))^7 * ((((4 : ℝ) / 5)) - A)^11 + (359228394306329263026106304072794245224832 : ℝ) * (A - (((3 : ℝ) / 5)))^8 * ((((4 : ℝ) / 5)) - A)^10 + (377900645456414490319724230741629238448640 : ℝ) * (A - (((3 : ℝ) / 5)))^9 * ((((4 : ℝ) / 5)) - A)^9 + (321418539729192054602546042847546019712768 : ℝ) * (A - (((3 : ℝ) / 5)))^10 * ((((4 : ℝ) / 5)) - A)^8 + (220486094929363316701776366117279171100672 : ℝ) * (A - (((3 : ℝ) / 5)))^11 * ((((4 : ℝ) / 5)) - A)^7 + (121067982557168866266263901473637090400256 : ℝ) * (A - (((3 : ℝ) / 5)))^12 * ((((4 : ℝ) / 5)) - A)^6 + (52485263625312423588775020504048819920896 : ℝ) * (A - (((3 : ℝ) / 5)))^13 * ((((4 : ℝ) / 5)) - A)^5 + (17566789264979259930776423153686036213760 : ℝ) * (A - (((3 : ℝ) / 5)))^14 * ((((4 : ℝ) / 5)) - A)^4 + (4379486879758203367021571429521377230848 : ℝ) * (A - (((3 : ℝ) / 5)))^15 * ((((4 : ℝ) / 5)) - A)^3 + (765706902286348040857262962098240038912 : ℝ) * (A - (((3 : ℝ) / 5)))^16 * ((((4 : ℝ) / 5)) - A)^2 + (83767058241667516097514835985450192896 : ℝ) * (A - (((3 : ℝ) / 5)))^17 * ((((4 : ℝ) / 5)) - A)^1 + (4314433296066529726581902522514384896 : ℝ) * (A - (((3 : ℝ) / 5)))^18 * ((((4 : ℝ) / 5)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7412484504083825388257280 : ℝ) * (((15/16)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7412484504083825388257280 : ℝ) * (((15/16)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_G2_b` nonnegative on `[4/5,1]`. -/
private theorem env_cert_G2_b (A : ℝ) (h0 : (((4 : ℝ) / 5)) ≤ A) (h1 : A ≤ (1)) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 - (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/100))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 - (((2 * A ^ 2)) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/100))) = (((99/100)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7412484504083825388257280 : ℝ) := by norm_num
  have hId : (7412484504083825388257280 : ℝ) * (((99/100)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) =
      (5798943475450383001436590022514384896 : ℝ) * (A - (((4 : ℝ) / 5)))^0 * ((1) - A)^18 + (98273723645636913006818029825067663360 : ℝ) * (A - (((4 : ℝ) / 5)))^1 * ((1) - A)^17 + (785190156708098237262650069871737036800 : ℝ) * (A - (((4 : ℝ) / 5)))^2 * ((1) - A)^16 + (3929835173037335510770857248511303680000 : ℝ) * (A - (((4 : ℝ) / 5)))^3 * ((1) - A)^15 + (13805954459340817395640085566655173120000 : ℝ) * (A - (((4 : ℝ) / 5)))^4 * ((1) - A)^14 + (36151037295099359545352611787257779200000 : ℝ) * (A - (((4 : ℝ) / 5)))^5 * ((1) - A)^13 + (73116756521597848227665564797367008000000 : ℝ) * (A - (((4 : ℝ) / 5)))^6 * ((1) - A)^12 + (116783155237531710281383022229332480000000 : ℝ) * (A - (((4 : ℝ) / 5)))^7 * ((1) - A)^11 + (149314487124652670134176965874079900000000 : ℝ) * (A - (((4 : ℝ) / 5)))^8 * ((1) - A)^10 + (153947690831428291873442138739353000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^9 * ((1) - A)^9 + (128283265073501861510624003215753750000000 : ℝ) * (A - (((4 : ℝ) / 5)))^10 * ((1) - A)^8 + (86177602334127798814058194071125000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^11 * ((1) - A)^7 + (46315262008171421320556361059007812500000 : ℝ) * (A - (((4 : ℝ) / 5)))^12 * ((1) - A)^6 + (19638877622259779753534780860390625000000 : ℝ) * (A - (((4 : ℝ) / 5)))^13 * ((1) - A)^5 + (6423356740321034490338784035839843750000 : ℝ) * (A - (((4 : ℝ) / 5)))^14 * ((1) - A)^4 + (1562945624004800375445958542968750000000 : ℝ) * (A - (((4 : ℝ) / 5)))^15 * ((1) - A)^3 + (266242095327471771547173747406005859375 : ℝ) * (A - (((4 : ℝ) / 5)))^16 * ((1) - A)^2 + (28307063603634982788279270935058593750 : ℝ) * (A - (((4 : ℝ) / 5)))^17 * ((1) - A)^1 + (1411781641674537135428318786621093750 : ℝ) * (A - (((4 : ℝ) / 5)))^18 * ((1) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((4 : ℝ) / 5)) := by linarith
  have hb : (0 : ℝ) ≤ (1) - A := by linarith
  have hsum : 0 ≤ (5798943475450383001436590022514384896 : ℝ) * (A - (((4 : ℝ) / 5)))^0 * ((1) - A)^18 + (98273723645636913006818029825067663360 : ℝ) * (A - (((4 : ℝ) / 5)))^1 * ((1) - A)^17 + (785190156708098237262650069871737036800 : ℝ) * (A - (((4 : ℝ) / 5)))^2 * ((1) - A)^16 + (3929835173037335510770857248511303680000 : ℝ) * (A - (((4 : ℝ) / 5)))^3 * ((1) - A)^15 + (13805954459340817395640085566655173120000 : ℝ) * (A - (((4 : ℝ) / 5)))^4 * ((1) - A)^14 + (36151037295099359545352611787257779200000 : ℝ) * (A - (((4 : ℝ) / 5)))^5 * ((1) - A)^13 + (73116756521597848227665564797367008000000 : ℝ) * (A - (((4 : ℝ) / 5)))^6 * ((1) - A)^12 + (116783155237531710281383022229332480000000 : ℝ) * (A - (((4 : ℝ) / 5)))^7 * ((1) - A)^11 + (149314487124652670134176965874079900000000 : ℝ) * (A - (((4 : ℝ) / 5)))^8 * ((1) - A)^10 + (153947690831428291873442138739353000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^9 * ((1) - A)^9 + (128283265073501861510624003215753750000000 : ℝ) * (A - (((4 : ℝ) / 5)))^10 * ((1) - A)^8 + (86177602334127798814058194071125000000000 : ℝ) * (A - (((4 : ℝ) / 5)))^11 * ((1) - A)^7 + (46315262008171421320556361059007812500000 : ℝ) * (A - (((4 : ℝ) / 5)))^12 * ((1) - A)^6 + (19638877622259779753534780860390625000000 : ℝ) * (A - (((4 : ℝ) / 5)))^13 * ((1) - A)^5 + (6423356740321034490338784035839843750000 : ℝ) * (A - (((4 : ℝ) / 5)))^14 * ((1) - A)^4 + (1562945624004800375445958542968750000000 : ℝ) * (A - (((4 : ℝ) / 5)))^15 * ((1) - A)^3 + (266242095327471771547173747406005859375 : ℝ) * (A - (((4 : ℝ) / 5)))^16 * ((1) - A)^2 + (28307063603634982788279270935058593750 : ℝ) * (A - (((4 : ℝ) / 5)))^17 * ((1) - A)^1 + (1411781641674537135428318786621093750 : ℝ) * (A - (((4 : ℝ) / 5)))^18 * ((1) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7412484504083825388257280 : ℝ) * (((99/100)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7412484504083825388257280 : ℝ) * (((99/100)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-174763/30965760) * A^18) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

/-- Certificate: `env_cert_H` nonnegative on `[1,5/4]`. -/
private theorem env_cert_H (A : ℝ) (h0 : (1) ≤ A) (h1 : A ≤ (((5 : ℝ) / 4))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/1000))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 - (((2 * A ^ 2)) ^ 11 / (((11 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/1000))) = (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-32/155925) * A^22) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7962629838371296803792000 : ℝ) := by norm_num
  have hId : (7962629838371296803792000 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-32/155925) * A^22) =
      (8700226794334927685394416071677575168 : ℝ) * (A - (1))^0 * ((((5 : ℝ) / 4)) - A)^22 + (175493852112600504578614859632220307456 : ℝ) * (A - (1))^1 * ((((5 : ℝ) / 4)) - A)^21 + (1687853219558822649046937010681715621888 : ℝ) * (A - (1))^2 * ((((5 : ℝ) / 4)) - A)^20 + (10299537371717656617465975113965811793920 : ℝ) * (A - (1))^3 * ((((5 : ℝ) / 4)) - A)^19 + (44762781131687798143811346969672359608320 : ℝ) * (A - (1))^4 * ((((5 : ℝ) / 4)) - A)^18 + (147442641199257732994454243778301475684352 : ℝ) * (A - (1))^5 * ((((5 : ℝ) / 4)) - A)^17 + (382396293063351402503189409405294046347264 : ℝ) * (A - (1))^6 * ((((5 : ℝ) / 4)) - A)^16 + (800813246413794968684607590326777971474432 : ℝ) * (A - (1))^7 * ((((5 : ℝ) / 4)) - A)^15 + (1377712561692463354207804983915931615887360 : ℝ) * (A - (1))^8 * ((((5 : ℝ) / 4)) - A)^14 + (1970288208318537130686615303865431107829760 : ℝ) * (A - (1))^9 * ((((5 : ℝ) / 4)) - A)^13 + (2360632251543833619702065502704885783461888 : ℝ) * (A - (1))^10 * ((((5 : ℝ) / 4)) - A)^12 + (2380147195251278120499307357584691110608896 : ℝ) * (A - (1))^11 * ((((5 : ℝ) / 4)) - A)^11 + (2022593859921182034117095312332514071871488 : ℝ) * (A - (1))^12 * ((((5 : ℝ) / 4)) - A)^10 + (1446445465982700348824531590980082257141760 : ℝ) * (A - (1))^13 * ((((5 : ℝ) / 4)) - A)^9 + (866425289824147667612472964578609153346560 : ℝ) * (A - (1))^14 * ((((5 : ℝ) / 4)) - A)^8 + (430995289961114164752212386412985170399232 : ℝ) * (A - (1))^15 * ((((5 : ℝ) / 4)) - A)^7 + (175661517143474438178801966941800954997664 : ℝ) * (A - (1))^16 * ((((5 : ℝ) / 4)) - A)^6 + (57488897984012451816642574659986948885352 : ℝ) * (A - (1))^17 * ((((5 : ℝ) / 4)) - A)^5 + (14659657118804794960366040045783127539445 : ℝ) * (A - (1))^18 * ((((5 : ℝ) / 4)) - A)^4 + (2780989368644864587165752715575873495620 : ℝ) * (A - (1))^19 * ((((5 : ℝ) / 4)) - A)^3 + (363704070225939025840105453468289814718 : ℝ) * (A - (1))^20 * ((((5 : ℝ) / 4)) - A)^2 + (28443212217144804394742079443770381116 : ℝ) * (A - (1))^21 * ((((5 : ℝ) / 4)) - A)^1 + (939959862978742162022988385828149653 : ℝ) * (A - (1))^22 * ((((5 : ℝ) / 4)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (1) := by linarith
  have hb : (0 : ℝ) ≤ (((5 : ℝ) / 4)) - A := by linarith
  have hsum : 0 ≤ (8700226794334927685394416071677575168 : ℝ) * (A - (1))^0 * ((((5 : ℝ) / 4)) - A)^22 + (175493852112600504578614859632220307456 : ℝ) * (A - (1))^1 * ((((5 : ℝ) / 4)) - A)^21 + (1687853219558822649046937010681715621888 : ℝ) * (A - (1))^2 * ((((5 : ℝ) / 4)) - A)^20 + (10299537371717656617465975113965811793920 : ℝ) * (A - (1))^3 * ((((5 : ℝ) / 4)) - A)^19 + (44762781131687798143811346969672359608320 : ℝ) * (A - (1))^4 * ((((5 : ℝ) / 4)) - A)^18 + (147442641199257732994454243778301475684352 : ℝ) * (A - (1))^5 * ((((5 : ℝ) / 4)) - A)^17 + (382396293063351402503189409405294046347264 : ℝ) * (A - (1))^6 * ((((5 : ℝ) / 4)) - A)^16 + (800813246413794968684607590326777971474432 : ℝ) * (A - (1))^7 * ((((5 : ℝ) / 4)) - A)^15 + (1377712561692463354207804983915931615887360 : ℝ) * (A - (1))^8 * ((((5 : ℝ) / 4)) - A)^14 + (1970288208318537130686615303865431107829760 : ℝ) * (A - (1))^9 * ((((5 : ℝ) / 4)) - A)^13 + (2360632251543833619702065502704885783461888 : ℝ) * (A - (1))^10 * ((((5 : ℝ) / 4)) - A)^12 + (2380147195251278120499307357584691110608896 : ℝ) * (A - (1))^11 * ((((5 : ℝ) / 4)) - A)^11 + (2022593859921182034117095312332514071871488 : ℝ) * (A - (1))^12 * ((((5 : ℝ) / 4)) - A)^10 + (1446445465982700348824531590980082257141760 : ℝ) * (A - (1))^13 * ((((5 : ℝ) / 4)) - A)^9 + (866425289824147667612472964578609153346560 : ℝ) * (A - (1))^14 * ((((5 : ℝ) / 4)) - A)^8 + (430995289961114164752212386412985170399232 : ℝ) * (A - (1))^15 * ((((5 : ℝ) / 4)) - A)^7 + (175661517143474438178801966941800954997664 : ℝ) * (A - (1))^16 * ((((5 : ℝ) / 4)) - A)^6 + (57488897984012451816642574659986948885352 : ℝ) * (A - (1))^17 * ((((5 : ℝ) / 4)) - A)^5 + (14659657118804794960366040045783127539445 : ℝ) * (A - (1))^18 * ((((5 : ℝ) / 4)) - A)^4 + (2780989368644864587165752715575873495620 : ℝ) * (A - (1))^19 * ((((5 : ℝ) / 4)) - A)^3 + (363704070225939025840105453468289814718 : ℝ) * (A - (1))^20 * ((((5 : ℝ) / 4)) - A)^2 + (28443212217144804394742079443770381116 : ℝ) * (A - (1))^21 * ((((5 : ℝ) / 4)) - A)^1 + (939959862978742162022988385828149653 : ℝ) * (A - (1))^22 * ((((5 : ℝ) / 4)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7962629838371296803792000 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-32/155925) * A^22) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7962629838371296803792000 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-32/155925) * A^22) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith

set_option maxHeartbeats 800000 in
/-- Certificate: `env_cert_I` nonnegative on `[5/4,3/2]`. -/
private theorem env_cert_I (A : ℝ) (h0 : (((5 : ℝ) / 4)) ≤ A) (h1 : A ≤ (((3 : ℝ) / 2))) :
    0 ≤ (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (-8/155925) * A^22 + (4/467775) * A^24 + (-8/6081075) * A^26 + (8/42567525) * A^28 - (((2 * A ^ 2)) ^ 15 / (((15 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/1000))) := by
  have hfac : (((50 / 49 : ℝ) * A * ((1 + (-46/49) * A + (1058/2401) * A^2 + (-48668/352947) * A^3 + (559682/17294403) * A^4 + (-25745372/4237128735) * A^5 + (592143556/622857924045) * A^6 + (-27238603576/213640267947435) * A^7 + (156621970562/10468373129424315) * A^8) - ((((46 / 49 : ℝ)) * A) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2))) + (2 * (1 - 2 * A^2 + 2 * A^4 + (-4/3) * A^6 + (2/3) * A^8 + (-4/15) * A^10 + (4/45) * A^12 + (-8/315) * A^14 + (2/315) * A^16 + (-4/2835) * A^18 + (4/14175) * A^20 + (-8/155925) * A^22 + (4/467775) * A^24 + (-8/6081075) * A^26 + (8/42567525) * A^28 - (((2 * A ^ 2)) ^ 15 / (((15 : ℕ).factorial : ℝ)) * 2)) - (1 + (-1/2) * A^2 + (1/8) * A^4 + (-1/48) * A^6 + (1/384) * A^8 + (-1/3840) * A^10 + (1/46080) * A^12 + (-1/645120) * A^14 + (1/10321920) * A^16 + ((A ^ 2 / 2) ^ 9 / (((9 : ℕ).factorial : ℝ)) * 2)) - (1/1000))) = (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-16/155925) * A^22 + (8/467775) * A^24 + (-16/6081075) * A^26 + (16/42567525) * A^28 + (-64/638512875) * A^30) := by ring
  rw [hfac]
  have hD : (0 : ℝ) < (7278341336636263484716125 : ℝ) := by norm_num
  have hId : (7278341336636263484716125 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-16/155925) * A^22 + (8/467775) * A^24 + (-16/6081075) * A^26 + (16/42567525) * A^28 + (-64/638512875) * A^30) =
      (197039175540252163726200126782227601813312 : ℝ) * (A - (((5 : ℝ) / 4)))^0 * ((((3 : ℝ) / 2)) - A)^30 + (6072476272675347887477776333254339383919360 : ℝ) * (A - (((5 : ℝ) / 4)))^1 * ((((3 : ℝ) / 2)) - A)^29 + (90734632195826259928585950970717555306782720 : ℝ) * (A - (((5 : ℝ) / 4)))^2 * ((((3 : ℝ) / 2)) - A)^28 + (874978327134530044530562867310331098030622720 : ℝ) * (A - (((5 : ℝ) / 4)))^3 * ((((3 : ℝ) / 2)) - A)^27 + (6115685712822132700584180835773758536665807360 : ℝ) * (A - (((5 : ℝ) / 4)))^4 * ((((3 : ℝ) / 2)) - A)^26 + (32988956843587296902935882120753288827007567872 : ℝ) * (A - (((5 : ℝ) / 4)))^5 * ((((3 : ℝ) / 2)) - A)^25 + (142786043213236280778243304158211836661428940800 : ℝ) * (A - (((5 : ℝ) / 4)))^6 * ((((3 : ℝ) / 2)) - A)^24 + (509075511909606995478766640143247001600922521600 : ℝ) * (A - (((5 : ℝ) / 4)))^7 * ((((3 : ℝ) / 2)) - A)^23 + (1523067190697082862284924099053583205388267097600 : ℝ) * (A - (((5 : ℝ) / 4)))^8 * ((((3 : ℝ) / 2)) - A)^22 + (3876046919659762702015457204377121832980288716800 : ℝ) * (A - (((5 : ℝ) / 4)))^9 * ((((3 : ℝ) / 2)) - A)^21 + (8475731198084525021888829960957740668326771809280 : ℝ) * (A - (((5 : ℝ) / 4)))^10 * ((((3 : ℝ) / 2)) - A)^20 + (16045851364758875360286105088949242811263824537600 : ℝ) * (A - (((5 : ℝ) / 4)))^11 * ((((3 : ℝ) / 2)) - A)^19 + (26446844960326231579723405520970616443286824460800 : ℝ) * (A - (((5 : ℝ) / 4)))^12 * ((((3 : ℝ) / 2)) - A)^18 + (38102408459875650258530943378460667836807640832000 : ℝ) * (A - (((5 : ℝ) / 4)))^13 * ((((3 : ℝ) / 2)) - A)^17 + (48112849567377444440786861079053263081603895961600 : ℝ) * (A - (((5 : ℝ) / 4)))^14 * ((((3 : ℝ) / 2)) - A)^16 + (53327283940779864932187434159566867550022265405440 : ℝ) * (A - (((5 : ℝ) / 4)))^15 * ((((3 : ℝ) / 2)) - A)^15 + (51902699777846517928166423329669079011752480768000 : ℝ) * (A - (((5 : ℝ) / 4)))^16 * ((((3 : ℝ) / 2)) - A)^14 + (44328986970938385146024503381994205285758130585600 : ℝ) * (A - (((5 : ℝ) / 4)))^17 * ((((3 : ℝ) / 2)) - A)^13 + (33164039157683175890998650279052580754873335808000 : ℝ) * (A - (((5 : ℝ) / 4)))^18 * ((((3 : ℝ) / 2)) - A)^12 + (21668700815570045258527521223808161791260177203200 : ℝ) * (A - (((5 : ℝ) / 4)))^19 * ((((3 : ℝ) / 2)) - A)^11 + (12311127837016455712968734408473777022569182658560 : ℝ) * (A - (((5 : ℝ) / 4)))^20 * ((((3 : ℝ) / 2)) - A)^10 + (6046091827647945000826655450909650094610894028800 : ℝ) * (A - (((5 : ℝ) / 4)))^21 * ((((3 : ℝ) / 2)) - A)^9 + (2546275508491198885557134941521470203068379299840 : ℝ) * (A - (((5 : ℝ) / 4)))^22 * ((((3 : ℝ) / 2)) - A)^8 + (909916917621919257383517347445579708771933880320 : ℝ) * (A - (((5 : ℝ) / 4)))^23 * ((((3 : ℝ) / 2)) - A)^7 + (272043843767126209244087899869243577924772167680 : ℝ) * (A - (((5 : ℝ) / 4)))^24 * ((((3 : ℝ) / 2)) - A)^6 + (66755735709453319654221808436874124668941893632 : ℝ) * (A - (((5 : ℝ) / 4)))^25 * ((((3 : ℝ) / 2)) - A)^5 + (13087492632067911949442587062521010152244510720 : ℝ) * (A - (((5 : ℝ) / 4)))^26 * ((((3 : ℝ) / 2)) - A)^4 + (1969998104154777740544245356497715269835161600 : ℝ) * (A - (((5 : ℝ) / 4)))^27 * ((((3 : ℝ) / 2)) - A)^3 + (213622289079153607366991671808627683381739520 : ℝ) * (A - (((5 : ℝ) / 4)))^28 * ((((3 : ℝ) / 2)) - A)^2 + (14842291059875114352211514159016683734302720 : ℝ) * (A - (((5 : ℝ) / 4)))^29 * ((((3 : ℝ) / 2)) - A)^1 + (495705382008898595169225175413060607672320 : ℝ) * (A - (((5 : ℝ) / 4)))^30 * ((((3 : ℝ) / 2)) - A)^0 := by
    ring
  have ha : (0 : ℝ) ≤ A - (((5 : ℝ) / 4)) := by linarith
  have hb : (0 : ℝ) ≤ (((3 : ℝ) / 2)) - A := by linarith
  have hsum : 0 ≤ (197039175540252163726200126782227601813312 : ℝ) * (A - (((5 : ℝ) / 4)))^0 * ((((3 : ℝ) / 2)) - A)^30 + (6072476272675347887477776333254339383919360 : ℝ) * (A - (((5 : ℝ) / 4)))^1 * ((((3 : ℝ) / 2)) - A)^29 + (90734632195826259928585950970717555306782720 : ℝ) * (A - (((5 : ℝ) / 4)))^2 * ((((3 : ℝ) / 2)) - A)^28 + (874978327134530044530562867310331098030622720 : ℝ) * (A - (((5 : ℝ) / 4)))^3 * ((((3 : ℝ) / 2)) - A)^27 + (6115685712822132700584180835773758536665807360 : ℝ) * (A - (((5 : ℝ) / 4)))^4 * ((((3 : ℝ) / 2)) - A)^26 + (32988956843587296902935882120753288827007567872 : ℝ) * (A - (((5 : ℝ) / 4)))^5 * ((((3 : ℝ) / 2)) - A)^25 + (142786043213236280778243304158211836661428940800 : ℝ) * (A - (((5 : ℝ) / 4)))^6 * ((((3 : ℝ) / 2)) - A)^24 + (509075511909606995478766640143247001600922521600 : ℝ) * (A - (((5 : ℝ) / 4)))^7 * ((((3 : ℝ) / 2)) - A)^23 + (1523067190697082862284924099053583205388267097600 : ℝ) * (A - (((5 : ℝ) / 4)))^8 * ((((3 : ℝ) / 2)) - A)^22 + (3876046919659762702015457204377121832980288716800 : ℝ) * (A - (((5 : ℝ) / 4)))^9 * ((((3 : ℝ) / 2)) - A)^21 + (8475731198084525021888829960957740668326771809280 : ℝ) * (A - (((5 : ℝ) / 4)))^10 * ((((3 : ℝ) / 2)) - A)^20 + (16045851364758875360286105088949242811263824537600 : ℝ) * (A - (((5 : ℝ) / 4)))^11 * ((((3 : ℝ) / 2)) - A)^19 + (26446844960326231579723405520970616443286824460800 : ℝ) * (A - (((5 : ℝ) / 4)))^12 * ((((3 : ℝ) / 2)) - A)^18 + (38102408459875650258530943378460667836807640832000 : ℝ) * (A - (((5 : ℝ) / 4)))^13 * ((((3 : ℝ) / 2)) - A)^17 + (48112849567377444440786861079053263081603895961600 : ℝ) * (A - (((5 : ℝ) / 4)))^14 * ((((3 : ℝ) / 2)) - A)^16 + (53327283940779864932187434159566867550022265405440 : ℝ) * (A - (((5 : ℝ) / 4)))^15 * ((((3 : ℝ) / 2)) - A)^15 + (51902699777846517928166423329669079011752480768000 : ℝ) * (A - (((5 : ℝ) / 4)))^16 * ((((3 : ℝ) / 2)) - A)^14 + (44328986970938385146024503381994205285758130585600 : ℝ) * (A - (((5 : ℝ) / 4)))^17 * ((((3 : ℝ) / 2)) - A)^13 + (33164039157683175890998650279052580754873335808000 : ℝ) * (A - (((5 : ℝ) / 4)))^18 * ((((3 : ℝ) / 2)) - A)^12 + (21668700815570045258527521223808161791260177203200 : ℝ) * (A - (((5 : ℝ) / 4)))^19 * ((((3 : ℝ) / 2)) - A)^11 + (12311127837016455712968734408473777022569182658560 : ℝ) * (A - (((5 : ℝ) / 4)))^20 * ((((3 : ℝ) / 2)) - A)^10 + (6046091827647945000826655450909650094610894028800 : ℝ) * (A - (((5 : ℝ) / 4)))^21 * ((((3 : ℝ) / 2)) - A)^9 + (2546275508491198885557134941521470203068379299840 : ℝ) * (A - (((5 : ℝ) / 4)))^22 * ((((3 : ℝ) / 2)) - A)^8 + (909916917621919257383517347445579708771933880320 : ℝ) * (A - (((5 : ℝ) / 4)))^23 * ((((3 : ℝ) / 2)) - A)^7 + (272043843767126209244087899869243577924772167680 : ℝ) * (A - (((5 : ℝ) / 4)))^24 * ((((3 : ℝ) / 2)) - A)^6 + (66755735709453319654221808436874124668941893632 : ℝ) * (A - (((5 : ℝ) / 4)))^25 * ((((3 : ℝ) / 2)) - A)^5 + (13087492632067911949442587062521010152244510720 : ℝ) * (A - (((5 : ℝ) / 4)))^26 * ((((3 : ℝ) / 2)) - A)^4 + (1969998104154777740544245356497715269835161600 : ℝ) * (A - (((5 : ℝ) / 4)))^27 * ((((3 : ℝ) / 2)) - A)^3 + (213622289079153607366991671808627683381739520 : ℝ) * (A - (((5 : ℝ) / 4)))^28 * ((((3 : ℝ) / 2)) - A)^2 + (14842291059875114352211514159016683734302720 : ℝ) * (A - (((5 : ℝ) / 4)))^29 * ((((3 : ℝ) / 2)) - A)^1 + (495705382008898595169225175413060607672320 : ℝ) * (A - (((5 : ℝ) / 4)))^30 * ((((3 : ℝ) / 2)) - A)^0 := by
    repeat apply add_nonneg
    all_goals
      refine mul_nonneg (mul_nonneg ?_ (pow_nonneg ha _)) (pow_nonneg hb _)
      norm_num
  have hDP : 0 ≤ (7278341336636263484716125 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-16/155925) * A^22 + (8/467775) * A^24 + (-16/6081075) * A^26 + (16/42567525) * A^28 + (-64/638512875) * A^30) := by rw [hId]; exact hsum
  by_contra hneg
  push_neg at hneg
  have hlt : (7278341336636263484716125 : ℝ) * (((999/1000)) + (50/49) * A + (-21407/4802) * A^2 + (52900/117649) * A^3 + (516659293/138355224) * A^4 + (27984100/847425747) * A^5 + (-587320911349/221460595216) * A^6 + (5921435560/6104007655641) * A^7 + (356587712529811051/267990352113262464) * A^8 + (1566219705620/102590056668358287) * A^9 + (-30870455800051557594083/57910035188154885845760) * A^10 + (8191/46080) * A^12 + (-4681/92160) * A^14 + (131071/10321920) * A^16 + (-52429/18579456) * A^18 + (8/14175) * A^20 + (-16/155925) * A^22 + (8/467775) * A^24 + (-16/6081075) * A^26 + (16/42567525) * A^28 + (-64/638512875) * A^30) < 0 := mul_neg_of_pos_of_neg hD hneg
  linarith


private theorem exp_neg_le_sum_add (N : ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hN : y / (N.succ : ℝ) ≤ 1 / 2) :
    Real.exp (-y) ≤ (∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ)) +
      y^N / (N.factorial : ℝ) * 2 := by
  have h := (abs_le.mp (exp_neg_bound N hy hN)).2
  linarith

private theorem exp_neg_ge_sum_sub (N : ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hN : y / (N.succ : ℝ) ≤ 1 / 2) :
    (∑ k ∈ Finset.range N, (-y)^k / (k.factorial : ℝ)) -
      y^N / (N.factorial : ℝ) * 2 ≤ Real.exp (-y) := by
  have h := (abs_le.mp (exp_neg_bound N hy hN)).1
  linarith

private theorem hN12 {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 6) :
    y / ((11 : ℕ).succ : ℝ) ≤ 1 / 2 := by
  have h12 : ((11 : ℕ).succ : ℝ) = 12 := by norm_num
  rw [h12]; linarith

private theorem hN10 {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 5) :
    y / ((9 : ℕ).succ : ℝ) ≤ 1 / 2 := by
  have h10 : ((9 : ℕ).succ : ℝ) = 10 := by norm_num
  rw [h10]; linarith

private theorem hN16 {y : ℝ} (hy : 0 ≤ y) (h : y ≤ 8) :
    y / ((15 : ℕ).succ : ℝ) ≤ 1 / 2 := by
  have h16 : ((15 : ℕ).succ : ℝ) = 16 := by norm_num
  rw [h16]; linarith

private theorem exp_two_div_seven_le : Real.exp (2 / 7 : ℝ) ≤ 139 / 100 := by
  have h := Real.exp_bound (x := (2 / 7 : ℝ)) (by norm_num) (n := 4) (by norm_num)
  have h2 := (abs_le.mp h).2
  have hsum : (∑ m ∈ Finset.range 4, (2 / 7 : ℝ)^m / (m.factorial : ℝ)) ≤ 135 / 100 := by
    norm_num [Finset.sum_range_succ]
  have hb : |(2 / 7 : ℝ)|^4 * ((5 : ℝ) / ((((4 : ℕ).factorial) : ℝ) * 4)) ≤ 1 / 100 := by
    norm_num
  linarith

private theorem exp_neg_72_25_le : Real.exp (-(72 / 25 : ℝ)) ≤ 1 / 16 := by
  have hsum : (16 : ℝ) ≤ ∑ k ∈ Finset.range 6, (72 / 25 : ℝ)^k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (16 : ℝ) ≤ Real.exp (72 / 25) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  rw [Real.exp_neg]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 16) hexp
  simpa using h

private theorem exp_neg_128_25_le : Real.exp (-(128 / 25 : ℝ)) ≤ 1 / 100 := by
  have hsum : (100 : ℝ) ≤ ∑ k ∈ Finset.range 7, (128 / 25 : ℝ)^k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (100 : ℝ) ≤ Real.exp (128 / 25) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 7)
  rw [Real.exp_neg]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 100) hexp
  simpa using h

private theorem exp_neg_8_le_1000 : Real.exp (-(8 : ℝ)) ≤ 1 / 1000 := by
  have hsum : (1000 : ℝ) ≤ ∑ k ∈ Finset.range 8, (8 : ℝ)^k / (k.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hexp : (1000 : ℝ) ≤ Real.exp (8 : ℝ) :=
    hsum.trans (Real.sum_le_exp_of_nonneg (by norm_num) 8)
  rw [Real.exp_neg]
  have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1000) hexp
  simpa using h

private theorem abs_le_of_bounds_full
    {e2 e1 e8 T2 R2 T1 R1 T8 R8 Q10 Q : ℝ}
    (he2lo : T2 - R2 ≤ e2) (he2hi : e2 ≤ T2 + R2)
    (he1lo : T1 - R1 ≤ e1) (he1hi : e1 ≤ T1 + R1)
    (he8lo : T8 - R8 ≤ e8) (he8hi : e8 ≤ T8 + R8)
    (hQlow : Q10 ≤ Q)
    (hcert1 : 0 ≤ Q10 - (2 * (T2 + R2) - (T1 - R1) - (T8 - R8)))
    (hcert2 : 0 ≤ Q10 + (2 * (T2 - R2) - (T1 + R1) - (T8 + R8))) :
    |2 * e2 - e1 - e8| ≤ Q := by
  have h1 : 2 * e2 - e1 - e8 ≤
      2 * (T2 + R2) - (T1 - R1) - (T8 - R8) := by linarith
  have h2 : 2 * (T2 + R2) - (T1 - R1) - (T8 - R8) ≤ Q10 := by linarith
  have hup : 2 * e2 - e1 - e8 ≤ Q := le_trans (le_trans h1 h2) hQlow
  have h3 : 2 * (T2 - R2) - (T1 + R1) - (T8 + R8) ≤ 2 * e2 - e1 - e8 := by
    linarith
  have hPloQ : -(2 * (T2 - R2) - (T1 + R1) - (T8 + R8)) ≤ Q10 :=
    (neg_le_iff_add_nonneg).mpr hcert2
  have h5 : -(2 * e2 - e1 - e8) ≤ -(2 * (T2 - R2) - (T1 + R1) - (T8 + R8)) :=
    neg_le_neg h3
  have hge : -(2 * e2 - e1 - e8) ≤ Q := le_trans (le_trans h5 hPloQ) hQlow
  exact abs_le.mpr ⟨by simpa using neg_le_neg hge, hup⟩

private theorem abs_le_of_bounds_drop
    {e2 e1 e8 T2 R2 T1 R1 Q10 Q c : ℝ}
    (he2lo : T2 - R2 ≤ e2) (he2hi : e2 ≤ T2 + R2)
    (he1lo : T1 - R1 ≤ e1) (he1hi : e1 ≤ T1 + R1)
    (he8nonneg : 0 ≤ e8) (he8le : e8 ≤ c)
    (hQlow : Q10 ≤ Q)
    (hcert1 : 0 ≤ Q10 - (2 * (T2 + R2) - (T1 - R1)))
    (hcert2 : 0 ≤ Q10 + (2 * (T2 - R2) - (T1 + R1) - c)) :
    |2 * e2 - e1 - e8| ≤ Q := by
  have h1 : 2 * e2 - e1 - e8 ≤ 2 * (T2 + R2) - (T1 - R1) := by
    linarith
  have h2 : 2 * (T2 + R2) - (T1 - R1) ≤ Q10 := by linarith
  have hup : 2 * e2 - e1 - e8 ≤ Q := le_trans (le_trans h1 h2) hQlow
  have h3 : 2 * (T2 - R2) - (T1 + R1) - c ≤ 2 * e2 - e1 - e8 := by
    linarith
  have hPloQ : -(2 * (T2 - R2) - (T1 + R1) - c) ≤ Q10 :=
    (neg_le_iff_add_nonneg).mpr hcert2
  have h5 : -(2 * e2 - e1 - e8) ≤
      -(2 * (T2 - R2) - (T1 + R1) - c) := neg_le_neg h3
  have hge : -(2 * e2 - e1 - e8) ≤ Q := le_trans (le_trans h5 hPloQ) hQlow
  exact abs_le.mpr ⟨by simpa using neg_le_neg hge, hup⟩

private theorem abs_le_of_bounds_trivial
    {e2 e1 e8 T2 R2 T1 R1 Q10 Q c : ℝ}
    (hPnonpos : 2 * e2 - e1 - e8 ≤ 0)
    (hQnonneg : 0 ≤ Q)
    (he2lo : T2 - R2 ≤ e2) (he1hi : e1 ≤ T1 + R1)
    (he8le : e8 ≤ c)
    (hQlow : Q10 ≤ Q)
    (hcert : 0 ≤ Q10 + (2 * (T2 - R2) - (T1 + R1) - c)) :
    |2 * e2 - e1 - e8| ≤ Q := by
  have hup : 2 * e2 - e1 - e8 ≤ Q := le_trans hPnonpos hQnonneg
  have h3 : 2 * (T2 - R2) - (T1 + R1) - c ≤ 2 * e2 - e1 - e8 := by
    linarith
  have hPloQ : -(2 * (T2 - R2) - (T1 + R1) - c) ≤ Q10 :=
    (neg_le_iff_add_nonneg).mpr hcert
  have h5 : -(2 * e2 - e1 - e8) ≤
      -(2 * (T2 - R2) - (T1 + R1) - c) := neg_le_neg h3
  have hge : -(2 * e2 - e1 - e8) ≤ Q := le_trans (le_trans h5 hPloQ) hQlow
  exact abs_le.mpr ⟨by simpa using neg_le_neg hge, hup⟩

set_option maxHeartbeats 1000000 in
private theorem env_P_abs_le (A : ℝ) (hA : 0 < A) :
    |2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2 / 2)) -
        Real.exp (-(8 * A ^ 2))| ≤
      (50 / 49 : ℝ) * A * Real.exp (-((46 / 49 : ℝ) * A)) := by
  have hA0 : (0 : ℝ) ≤ A := hA.le
  rcases lt_or_ge (3 / 2 : ℝ) A with hA32 | hA32
  · -- A >= 3/2 analytic
    have hPnonpos : 2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2 / 2)) -
        Real.exp (-(8 * A ^ 2)) ≤ 0 := by
      have hexp2 : (2 : ℝ) ≤ Real.exp ((3 / 2) * A ^ 2) := by
        have h := Real.add_one_le_exp ((3 / 2) * A ^ 2)
        nlinarith [sq_nonneg A, hA32]
      have hmul := mul_le_mul_of_nonneg_right hexp2
        (Real.exp_pos (-(2 * A ^ 2))).le
      have heq : Real.exp ((3 / 2) * A ^ 2) * Real.exp (-(2 * A ^ 2)) =
          Real.exp (-(A ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq] at hmul
      have hpos8 : 0 < Real.exp (-(8 * A ^ 2)) := Real.exp_pos _
      linarith
    have h8le : Real.exp (-(8 * A ^ 2)) ≤ (1 / 10) * Real.exp (-(A ^ 2 / 2)) := by
      have h10 : (10 : ℝ) ≤ Real.exp ((15 / 2) * A ^ 2) := by
        have h := Real.add_one_le_exp ((15 / 2) * A ^ 2)
        nlinarith [sq_nonneg A, hA32]
      have hmul := mul_le_mul_of_nonneg_right h10 (Real.exp_pos (-(8 * A ^ 2))).le
      have heq : Real.exp ((15 / 2) * A ^ 2) * Real.exp (-(8 * A ^ 2)) =
          Real.exp (-(A ^ 2 / 2)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq] at hmul
      linarith
    have hPbound : -(2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2 / 2)) -
        Real.exp (-(8 * A ^ 2))) ≤ (11 / 10) * Real.exp (-(A ^ 2 / 2)) := by
      have hpos2 : 0 < Real.exp (-(2 * A ^ 2)) := Real.exp_pos _
      have hpos1 : 0 < Real.exp (-(A ^ 2 / 2)) := Real.exp_pos _
      nlinarith [h8le, hpos1, hpos2]
    have hhle : ((46 / 49 : ℝ) * A - A ^ 2 / 2) ≤ 2 / 7 := by
      have hprod : (0 : ℝ) ≤ (A - 3 / 2) * (A - 37 / 98) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [hprod]
    have he := Real.exp_le_exp.mpr hhle
    have he2 := mul_le_mul_of_nonneg_left he (Real.exp_pos (-((46 / 49 : ℝ) * A))).le
    have hexp27 := exp_two_div_seven_le
    have hmulform : Real.exp (-(A ^ 2 / 2)) =
        Real.exp (-((46 / 49 : ℝ) * A)) *
          Real.exp ((46 / 49 : ℝ) * A - A ^ 2 / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hcoef : (1529 / 1000 : ℝ) ≤ (50 / 49 : ℝ) * A := by nlinarith [hA32]
    have hQbound : (11 / 10) * Real.exp (-(A ^ 2 / 2)) ≤
        (50 / 49 : ℝ) * A * Real.exp (-((46 / 49 : ℝ) * A)) := by
      have epos : 0 < Real.exp (-((46 / 49 : ℝ) * A)) := Real.exp_pos _
      calc
        (11 / 10) * Real.exp (-(A ^ 2 / 2))
            = (11 / 10) * (Real.exp (-((46 / 49 : ℝ) * A)) *
                Real.exp ((46 / 49 : ℝ) * A - A ^ 2 / 2)) := by rw [hmulform]
        _ ≤ (11 / 10) * (Real.exp (-((46 / 49 : ℝ) * A)) *
                Real.exp (2 / 7)) := by gcongr
        _ ≤ (11 / 10) * (Real.exp (-((46 / 49 : ℝ) * A)) * (139 / 100)) := by gcongr
        _ = (1529 / 1000) * Real.exp (-((46 / 49 : ℝ) * A)) := by ring
        _ ≤ ((50 / 49 : ℝ) * A) * Real.exp (-((46 / 49 : ℝ) * A)) := by
              exact mul_le_mul_of_nonneg_right hcoef epos.le
    rw [abs_of_nonpos hPnonpos]
    exact hPbound.trans hQbound
  · -- A < 3/2
    rcases le_or_gt A (3 / 5 : ℝ) with hA06 | hA06
    · -- 0 < A <= 3/5
      have hy2 : (0 : ℝ) ≤ 2 * A ^ 2 := by positivity
      have hy1 : (0 : ℝ) ≤ A ^ 2 / 2 := by positivity
      have hy8 : (0 : ℝ) ≤ 8 * A ^ 2 := by positivity
      have hyq : (0 : ℝ) ≤ 46 / 49 * A := by positivity
      have e2hi := exp_neg_le_sum_add 11 hy2 (hN12 hy2 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have e2lo := exp_neg_ge_sum_sub 11 hy2 (hN12 hy2 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have e1hi := exp_neg_le_sum_add 11 hy1 (hN12 hy1 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have e1lo := exp_neg_ge_sum_sub 11 hy1 (hN12 hy1 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have e8hi := exp_neg_le_sum_add 11 hy8 (hN12 hy8 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have e8lo := exp_neg_ge_sum_sub 11 hy8 (hN12 hy8 (by nlinarith [hA0, hA06, sq_nonneg A]))
      have eqhi := exp_neg_le_sum_add 11 hyq (hN12 hyq (by nlinarith [hA0, hA06]))
      have eqlo := exp_neg_ge_sum_sub 11 hyq (hN12 hyq (by nlinarith [hA0, hA06]))
      rw [taylor_sq_2_10] at e2hi e2lo
      rw [taylor_sq_1_2_10] at e1hi e1lo
      rw [taylor_sq_8_10] at e8hi e8lo
      rw [taylor_lin_10] at eqhi eqlo
      have hAcoef : (0 : ℝ) ≤ (50 / 49 : ℝ) * A := by positivity
      have hQlow := mul_le_mul_of_nonneg_left eqlo hAcoef
      by_cases hsmall : A ≤ 3 / 10
      · exact abs_le_of_bounds_full e2lo e2hi e1lo e1hi e8lo e8hi hQlow
          (env_cert_F1_a A hA0 hsmall) (env_cert_F2_a A hA0 hsmall)
      · have hA03 : (3 / 10 : ℝ) ≤ A := le_of_not_ge hsmall
        exact abs_le_of_bounds_full e2lo e2hi e1lo e1hi e8lo e8hi hQlow
          (env_cert_F1_b A hA03 hA06) (env_cert_F2_b A hA03 hA06)
    · -- 3/5 < A < 3/2
      rcases le_or_gt A (4 / 5 : ℝ) with hA08 | hA08
      · -- 3/5 < A <= 4/5
        have hy2 : (0 : ℝ) ≤ 2 * A ^ 2 := by positivity
        have hy1 : (0 : ℝ) ≤ A ^ 2 / 2 := by positivity
        have hyq : (0 : ℝ) ≤ 46 / 49 * A := by positivity
        have e2hi := exp_neg_le_sum_add 9 hy2 (hN10 hy2 (by nlinarith [hA0, hA08, sq_nonneg A]))
        have e2lo := exp_neg_ge_sum_sub 9 hy2 (hN10 hy2 (by nlinarith [hA0, hA08, sq_nonneg A]))
        have e1hi := exp_neg_le_sum_add 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA08, sq_nonneg A]))
        have e1lo := exp_neg_ge_sum_sub 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA08, sq_nonneg A]))
        have eqhi := exp_neg_le_sum_add 9 hyq (hN10 hyq (by nlinarith [hA0, hA08]))
        have eqlo := exp_neg_ge_sum_sub 9 hyq (hN10 hyq (by nlinarith [hA0, hA08]))
        rw [taylor_sq_2_8] at e2hi e2lo
        rw [taylor_sq_1_2_8] at e1hi e1lo
        rw [taylor_lin_8] at eqhi eqlo
        have hAcoef : (0 : ℝ) ≤ (50 / 49 : ℝ) * A := by positivity
        have hQlow := mul_le_mul_of_nonneg_left eqlo hAcoef
        have he8le : Real.exp (-(8 * A ^ 2)) ≤ 1 / 16 := by
          have h := Real.exp_le_exp.mpr (show -(8 * A ^ 2) ≤ -(72 / 25 : ℝ) by nlinarith [hA06.le, hA08])
          exact h.trans exp_neg_72_25_le
        exact abs_le_of_bounds_drop e2lo e2hi e1lo e1hi
          (Real.exp_pos (-(8 * A ^ 2))).le he8le hQlow
          (env_cert_G1_a A hA06.le hA08) (env_cert_G2_a A hA06.le hA08)
      · -- A > 4/5
        rcases le_or_gt A 1 with hA1 | hA1
        · -- 4/5 < A <= 1
          have hy2 : (0 : ℝ) ≤ 2 * A ^ 2 := by positivity
          have hy1 : (0 : ℝ) ≤ A ^ 2 / 2 := by positivity
          have hyq : (0 : ℝ) ≤ 46 / 49 * A := by positivity
          have e2hi := exp_neg_le_sum_add 9 hy2 (hN10 hy2 (by nlinarith [hA0, hA1, sq_nonneg A]))
          have e2lo := exp_neg_ge_sum_sub 9 hy2 (hN10 hy2 (by nlinarith [hA0, hA1, sq_nonneg A]))
          have e1hi := exp_neg_le_sum_add 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA1, sq_nonneg A]))
          have e1lo := exp_neg_ge_sum_sub 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA1, sq_nonneg A]))
          have eqhi := exp_neg_le_sum_add 9 hyq (hN10 hyq (by nlinarith [hA0, hA1]))
          have eqlo := exp_neg_ge_sum_sub 9 hyq (hN10 hyq (by nlinarith [hA0, hA1]))
          rw [taylor_sq_2_8] at e2hi e2lo
          rw [taylor_sq_1_2_8] at e1hi e1lo
          rw [taylor_lin_8] at eqhi eqlo
          have hAcoef : (0 : ℝ) ≤ (50 / 49 : ℝ) * A := by positivity
          have hQlow := mul_le_mul_of_nonneg_left eqlo hAcoef
          have he8le : Real.exp (-(8 * A ^ 2)) ≤ 1 / 100 := by
            have h := Real.exp_le_exp.mpr (show -(8 * A ^ 2) ≤ -(128 / 25 : ℝ) by nlinarith [hA08.le, hA1])
            exact h.trans exp_neg_128_25_le
          exact abs_le_of_bounds_drop e2lo e2hi e1lo e1hi
            (Real.exp_pos (-(8 * A ^ 2))).le he8le hQlow
            (env_cert_G1_b A hA08.le hA1) (env_cert_G2_b A hA08.le hA1)
        · -- A > 1
          rcases le_or_gt A (5 / 4 : ℝ) with hA125 | hA125
          · -- 1 < A <= 5/4
            have hy2 : (0 : ℝ) ≤ 2 * A ^ 2 := by positivity
            have hy1 : (0 : ℝ) ≤ A ^ 2 / 2 := by positivity
            have hyq : (0 : ℝ) ≤ 46 / 49 * A := by positivity
            have e2hi := exp_neg_le_sum_add 11 hy2 (hN12 hy2 (by nlinarith [hA0, hA125, sq_nonneg A]))
            have e2lo := exp_neg_ge_sum_sub 11 hy2 (hN12 hy2 (by nlinarith [hA0, hA125, sq_nonneg A]))
            have e1hi := exp_neg_le_sum_add 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA125, sq_nonneg A]))
            have eqhi := exp_neg_le_sum_add 9 hyq (hN10 hyq (by nlinarith [hA0, hA125]))
            have eqlo := exp_neg_ge_sum_sub 9 hyq (hN10 hyq (by nlinarith [hA0, hA125]))
            rw [taylor_sq_2_10] at e2hi e2lo
            rw [taylor_sq_1_2_8] at e1hi
            rw [taylor_lin_8] at eqhi eqlo
            have hAcoef : (0 : ℝ) ≤ (50 / 49 : ℝ) * A := by positivity
            have hQlow := mul_le_mul_of_nonneg_left eqlo hAcoef
            have hPnonpos : 2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2 / 2)) -
                Real.exp (-(8 * A ^ 2)) ≤ 0 := by
              have hexp2 : (2 : ℝ) ≤ Real.exp ((3 / 2) * A ^ 2) := by
                have h := Real.add_one_le_exp ((3 / 2) * A ^ 2)
                nlinarith [sq_nonneg A, hA1]
              have hmul := mul_le_mul_of_nonneg_right hexp2
                (Real.exp_pos (-(2 * A ^ 2))).le
              have heq : Real.exp ((3 / 2) * A ^ 2) * Real.exp (-(2 * A ^ 2)) =
                  Real.exp (-(A ^ 2 / 2)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [heq] at hmul
              have hpos8 : 0 < Real.exp (-(8 * A ^ 2)) := Real.exp_pos _
              linarith
            have he8le : Real.exp (-(8 * A ^ 2)) ≤ 1 / 1000 := by
              have h := Real.exp_le_exp.mpr (show -(8 * A ^ 2) ≤ -(8 : ℝ) by nlinarith [hA1.le])
              exact h.trans exp_neg_8_le_1000
            have hQnonneg : (0 : ℝ) ≤ (50 / 49 : ℝ) * A * Real.exp (-((46 / 49 : ℝ) * A)) := by positivity
            exact abs_le_of_bounds_trivial hPnonpos hQnonneg e2lo e1hi he8le hQlow
              (env_cert_H A hA1.le hA125)
          · -- 5/4 < A < 3/2
            have hA125le : (5 / 4 : ℝ) ≤ A := hA125.le
            have hA32le : A ≤ 3 / 2 := hA32
            have hy2 : (0 : ℝ) ≤ 2 * A ^ 2 := by positivity
            have hy1 : (0 : ℝ) ≤ A ^ 2 / 2 := by positivity
            have hyq : (0 : ℝ) ≤ 46 / 49 * A := by positivity
            have e2lo := exp_neg_ge_sum_sub 15 hy2 (hN16 hy2 (by nlinarith [hA0, hA32le, sq_nonneg A]))
            have e1hi := exp_neg_le_sum_add 9 hy1 (hN10 hy1 (by nlinarith [hA0, hA32le, sq_nonneg A]))
            have eqhi := exp_neg_le_sum_add 9 hyq (hN10 hyq (by nlinarith [hA0, hA32le]))
            have eqlo := exp_neg_ge_sum_sub 9 hyq (hN10 hyq (by nlinarith [hA0, hA32le]))
            rw [taylor_sq_2_14] at e2lo
            rw [taylor_sq_1_2_8] at e1hi
            rw [taylor_lin_8] at eqhi eqlo
            have hAcoef : (0 : ℝ) ≤ (50 / 49 : ℝ) * A := by positivity
            have hQlow := mul_le_mul_of_nonneg_left eqlo hAcoef
            have hPnonpos : 2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2 / 2)) -
                Real.exp (-(8 * A ^ 2)) ≤ 0 := by
              have hexp2 : (2 : ℝ) ≤ Real.exp ((3 / 2) * A ^ 2) := by
                have h := Real.add_one_le_exp ((3 / 2) * A ^ 2)
                nlinarith [sq_nonneg A, hA1]
              have hmul := mul_le_mul_of_nonneg_right hexp2
                (Real.exp_pos (-(2 * A ^ 2))).le
              have heq : Real.exp ((3 / 2) * A ^ 2) * Real.exp (-(2 * A ^ 2)) =
                  Real.exp (-(A ^ 2 / 2)) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [heq] at hmul
              have hpos8 : 0 < Real.exp (-(8 * A ^ 2)) := Real.exp_pos _
              linarith
            have he8le : Real.exp (-(8 * A ^ 2)) ≤ 1 / 1000 := by
              have h := Real.exp_le_exp.mpr (show -(8 * A ^ 2) ≤ -(8 : ℝ) by nlinarith [hA1.le])
              exact h.trans exp_neg_8_le_1000
            have hQnonneg : (0 : ℝ) ≤ (50 / 49 : ℝ) * A * Real.exp (-((46 / 49 : ℝ) * A)) := by positivity
            exact abs_le_of_bounds_trivial hPnonpos hQnonneg e2lo e1hi he8le hQlow
              (env_cert_I A hA125le hA32le)


/-- LEAF: Gaussian envelope of the eta star derivative, numerics step of the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, eta star from page 60 eq 7.20. HARD.
The derivative of eta star is at most 200 times e to the minus 46 times the absolute value of s.
A Python trapezoid run of the derivative under the integral, 20000 nodes on y in 1/4 to 1,
gives a sup of the derivative times e to the 46 s of 197.62 over s positive; for s at most 0
eta star vanishes near s, up to the order two zero at 0, so the derivative is 0 there. -/
theorem starWeight_deriv_envelope :
    ∀ s : ℝ, |deriv Task580.starWeight s| ≤ 200 * Real.exp (-46 * |s|) := by
  intro s
  rcases lt_or_ge s 0 with hs | hs
  · rw [starWeight_deriv_of_nonpos hs.le, abs_zero]
    positivity
  · rcases eq_or_lt_of_le hs with h | h
    · subst h
      rw [starWeight_deriv_of_nonpos le_rfl]
      norm_num
    · rw [abs_of_pos h, starWeight_deriv_of_pos h]
      have hA : (0 : ℝ) < 49 * s := by positivity
      have hP := env_P_abs_le (49 * s) hA
      have hsq : (49 * s) * (49 * s) = (49 * s) ^ 2 := by ring
      rw [hsq]
      rw [show -(((49 * s) ^ 2)) / 2 = -(((49 * s) ^ 2) / 2) by ring]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / s)]
      have hcoef : (0 : ℝ) ≤ 4 / s := by positivity
      have hstep := mul_le_mul_of_nonneg_left hP hcoef
      have hexp : -((46 / 49 : ℝ) * (49 * s)) = -46 * s := by ring
      rw [hexp] at hstep
      have hsimp : (4 / s) * ((50 / 49 : ℝ) * (49 * s) * Real.exp (-46 * s)) =
          200 * Real.exp (-46 * s) := by
        field_simp
        ring
      exact hstep.trans_eq hsimp

/-- t times e to the minus b t is integrable on the positive axis. -/
theorem integrableOn_mul_exp_neg {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(b * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := b)
    (by norm_num) (by norm_num) hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

/-- Glue: abel_deriv_sup from the envelope LEAF, statement copied verbatim. -/
theorem abel_deriv_sup_of_leaves : ∀ s : ℝ, |deriv Task580.starWeight s| ≤ 200 := by
  intro s
  have h := starWeight_deriv_envelope s
  have : Real.exp (-46 * |s|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg s])
  nlinarith

/-- Glue: abel_mass_integrable from the envelope LEAF, statement copied verbatim. -/
theorem abel_mass_integrable_of_leaves (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => t * deriv Task580.starWeight (t / x) / x) (Set.Ioi 0) := by
  have hb : 0 < 46 / x := by positivity
  have hg := (integrableOn_mul_exp_neg hb).const_mul (200 / x)
  refine Integrable.mono' hg ?_ ?_
  · exact ((measurable_id.mul ((measurable_deriv Task580.starWeight).comp
      (measurable_id.div_const x))).div_const x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have h := starWeight_deriv_envelope (t / x)
    rw [abs_of_pos (div_pos ht0 hx)] at h
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hx]
    have he : -46 * (t / x) = -(46 / x * t) := by ring
    rw [he] at h
    rw [div_le_iff₀ hx]
    have : 200 / x * (t * Real.exp (-(46 / x * t))) * x = t * (200 * Real.exp (-(46 / x * t))) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left h ht0.le

/-- Glue: abel_deriv_moment from the envelope LEAF, statement copied verbatim. -/
theorem abel_deriv_moment_of_leaves :
    IntegrableOn (fun s => s * |deriv Task580.starWeight s|) (Set.Ioi 0) ∧
    (∫ s in Set.Ioi (0 : ℝ), s * |deriv Task580.starWeight s|) ≤ 0.1 := by
  have hg := (integrableOn_mul_exp_neg (b := 46) (by norm_num)).const_mul 200
  have hm : AEStronglyMeasurable (fun s => s * |deriv Task580.starWeight s|)
      (volume.restrict (Set.Ioi 0)) :=
    (measurable_id.mul (measurable_deriv Task580.starWeight).abs).aestronglyMeasurable
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      s * |deriv Task580.starWeight s| ≤ 200 * (s * Real.exp (-(46 * s))) := by
    intro s hs
    have hs0 : 0 < s := hs
    have h := starWeight_deriv_envelope s
    rw [abs_of_pos hs0, show -46 * s = -(46 * s) by ring] at h
    nlinarith
  have hfi : IntegrableOn (fun s => s * |deriv Task580.starWeight s|) (Set.Ioi 0) := by
    refine Integrable.mono' hg hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt s hs
  refine ⟨hfi, ?_⟩
  have hle := setIntegral_mono_on hfi hg measurableSet_Ioi hpt
  have hI : (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(46 * s))) = 1 / 46 ^ 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 46) (by norm_num) (by norm_num)
    rw [Real.Gamma_two] at h
    have h2 : (∫ s in Set.Ioi (0 : ℝ), s * Real.exp (-(46 * s))) =
        ∫ t in Set.Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-(46 * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      norm_num
    rw [h2, h]
    norm_num
  rw [integral_const_mul, hI] at hle
  linarith

/-! ### Auxiliary lemmas for the differentiability of eta star -/

/-- Eta two is at most four log two in absolute value. -/
private theorem etaTwo_abs_le (t : ℝ) :
    |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold LeanLab.Helfgott2013.EtaTwo.etaTwo
  split_ifs with h
  · have hmax : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (by positivity)]
    have hle : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) h2.le
    linarith
  · rw [abs_zero]; positivity

/-- The Gaussian smoothing profile is differentiable. -/
private theorem differentiable_phi :
    Differentiable ℝ LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

/-- Eta star is at most a multiple of `s ^ 2` near zero, restated here because the
differentiability leaf precedes the statement in this file. -/
private theorem starWeight_abs_le_sq_aux {s : ℝ} (hs : 0 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (49 * s) ^ 2 := sq_nonneg _
    linarith)
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * 1 := by gcongr
    _ = _ := by ring

/-- Eta star vanishes at nonpositive arguments. -/
private theorem starWeight_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    Task580.starWeight s = 0 := by
  have hdef : Task580.starWeight s = ∫ y in Set.Ioi (0 : ℝ),
      LeanLab.HelfgottArcs.eta2 y * LeanLab.HelfgottArcs.etaT2 (49 * s / y) / y := rfl
  rw [hdef]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun y hy => ?_)
  have hy0 : 0 < y := hy
  have hz : 49 * s / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hy0.le
  rw [LeanLab.HelfgottArcs.etaT2, if_neg (not_lt.mpr hz)]
  ring

/-- Eta star is differentiable at zero, where it vanishes on the left and is bounded by a
multiple of `s ^ 2` on the right. -/
private theorem starWeight_differentiableAt_zero : DifferentiableAt ℝ Task580.starWeight 0 := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hzero : Task580.starWeight 0 = 0 := starWeight_eq_zero_of_nonpos le_rfl
  have hslope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖slope Task580.starWeight 0 s‖ ≤ K * ‖s‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    rcases lt_or_ge 0 s with hspos | hsnonpos
    · have hb := starWeight_abs_le_sq_aux hspos.le
      rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
        abs_of_pos hspos, div_le_iff₀ hspos]
      rw [hK]
      calc |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := hb
        _ = 64 * Real.log 2 ^ 2 * 49 ^ 2 * s * s := by ring
    · have hz : Task580.starWeight s = 0 := starWeight_eq_zero_of_nonpos hsnonpos
      rw [hz, hzero, sub_self, zero_div, norm_zero]
      exact mul_nonneg hK0 (norm_nonneg s)
  have hlim : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝 (0 : ℝ)) (𝓝 (K * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  exact (hasDerivAt_iff_tendsto_slope.mpr (squeeze_zero_norm' hslope hlim)).differentiableAt

/-- Eta star is differentiable at every positive argument, by differentiation under the
Mellin convolution integral on the compact support of eta two. -/
private theorem starWeight_differentiableAt_of_pos {s₀ : ℝ} (hs₀ : 0 < s₀) :
    DifferentiableAt ℝ Task580.starWeight s₀ := by
  set W : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) / t with hW
  set W' : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) * (49 / t)) / t with hW'
  have hphi_cont : Continuous LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hphi_meas : Measurable LeanLab.Helfgott2013.GaussianL2.phi := hphi_cont.measurable
  have heta_meas : Measurable LeanLab.Helfgott2013.EtaTwo.etaTwo := by
    have h : Measurable (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0) := by
      fun_prop
    exact Measurable.ite measurableSet_Ioi h measurable_const
  have hcd : ContDiff ℝ 2 LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hderiv_cont : Continuous (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hcd.continuous_deriv (by norm_num)
  have hderiv_meas : Measurable (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hderiv_cont.measurable
  -- eta star as a parameter integral on the support of eta two
  have hstar : ∀ x : ℝ, 0 ≤ x → Task580.starWeight x = ∫ t in (1 / 4 : ℝ)..1, W x t := by
    intro x hx
    rw [show Task580.starWeight x = LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * x) from rfl,
      Task420.etaStar_eq_mellin (mul_nonneg (by norm_num) hx)]
    simp only [LeanLab.Helfgott2013.MellinL2.mellin, hW]
  -- a uniform bound for the derivative of phi on the range of `49 * s / t`
  set M : ℝ := 392 * s₀ with hM
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont.continuousOn.abs).bddAbove
  have hCbound : ∀ z ∈ Set.Icc (0 : ℝ) M,
      |deriv LeanLab.Helfgott2013.GaussianL2.phi z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hCbound 0 ⟨le_rfl, by rw [hM]; linarith⟩)
  have hnbhd : Set.Ioo (0 : ℝ) (2 * s₀) ∈ 𝓝 s₀ :=
    isOpen_Ioo.mem_nhds ⟨hs₀, by linarith⟩
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (1 / 4 : ℝ)) (b := 1) (μ := volume) (F := W) (F' := W') (x₀ := s₀)
    (s := Set.Ioo (0 : ℝ) (2 * s₀)) (bound := fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
    hnbhd
    (Eventually.of_forall fun x => by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW]
      exact (heta_meas.mul (hphi_meas.comp (measurable_const.div measurable_id))).div
        measurable_id)
    (by
      have hI : ContinuousOn (W s₀) (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          exact ht0.ne'
        have hq : ContinuousOn (fun t : ℝ => 49 * s₀ / t) (Set.Icc (1 / 4 : ℝ) 1) :=
          (continuousOn_const (c := 49 * s₀)).div continuousOn_id hne
        have hPhi : ContinuousOn (fun t : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * s₀ / t))
            (Set.Icc (1 / 4 : ℝ) 1) := hphi_cont.comp_continuousOn hq
        have h := (LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mul hPhi).div
          continuousOn_id hne
        refine ContinuousOn.congr h ?_
        intro t ht
        simp only [hW, Pi.mul_apply, Pi.div_apply, id_eq]
      exact hI.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW']
      exact (heta_meas.mul ((hderiv_meas.comp (measurable_const.div measurable_id)).mul
        (measurable_const.div measurable_id))).div measurable_id)
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hx0 : 0 < x := hx.1
      have hz0 : 0 ≤ 49 * x / t := div_nonneg (by positivity) ht0.le
      have hzM : 49 * x / t ≤ M := by
        rw [hM, div_le_iff₀ ht0]
        nlinarith [hx.2, htI.1]
      have hE : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := etaTwo_abs_le t
      have hP : |deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| ≤ C :=
        hCbound _ ⟨hz0, hzM⟩
      have h49 : 0 < 49 / t := by positivity
      rw [Real.norm_eq_abs, hW']
      have hsplit : |LeanLab.Helfgott2013.EtaTwo.etaTwo t *
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t) * (49 / t)) / t| =
          |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
            (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) / t := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos h49, abs_of_pos ht0]
      rw [hsplit, div_le_iff₀ ht0]
      have hstep : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
          (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) ≤
          (4 * Real.log 2) * (C * (49 / t)) :=
        mul_le_mul hE (mul_le_mul hP le_rfl h49.le hCnn) (by positivity)
          (by have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith)
      have hrhs : (4 * Real.log 2 * C * 49 / t ^ 2) * t =
          (4 * Real.log 2) * (C * (49 / t)) := by
        field_simp
      rw [hrhs]
      exact hstep)
    (by
      have hcont : ContinuousOn (fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
          (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ^ 2 ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          positivity
        exact continuousOn_const.div (continuousOn_id.pow 2) hne
      exact hcont.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hinner : HasDerivAt (fun s : ℝ => 49 * s / t) (49 / t) x := by
        simpa using ((hasDerivAt_id x).const_mul (49 : ℝ)).div_const t
      have hphi : HasDerivAt LeanLab.Helfgott2013.GaussianL2.phi
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)) (49 * x / t) :=
        (differentiable_phi (49 * x / t)).hasDerivAt
      have hcomp := hphi.comp x hinner
      have hfin := (hcomp.const_mul (LeanLab.Helfgott2013.EtaTwo.etaTwo t)).div_const t
      simpa only [hW, hW', Function.comp_apply] using hfin)
  obtain ⟨-, hderiv⟩ := hmain
  refine hderiv.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs₀] with x hx
  exact hstar x (le_of_lt hx)

/-- LEAF: eta star is differentiable on the closed positive axis, the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, eta star from page 60 eq 7.20. MEDIUM.
Differentiation under the Mellin convolution integral; eta two is supported on 1/4 to 1 and
the Gaussian phi is C1 on the line with bounded derivative, and eta star vanishes for s at
most 0 with an order two zero at 0. -/
theorem starWeight_differentiableAt_nonneg :
    ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ Task580.starWeight s := by
  intro s hs
  rcases lt_or_eq_of_le hs with h | h
  · exact starWeight_differentiableAt_of_pos h
  · rw [← h]
    exact starWeight_differentiableAt_zero

/-- eta star at s is at most 64 log 2 squared times 49 s squared, for s nonnegative. -/
theorem starWeight_abs_le_sq {s : ℝ} (hs : 0 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (49 * s) ^ 2 := sq_nonneg _
    linarith)
  have hK : 0 ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 := by positivity
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * 1 := by gcongr
    _ = _ := by ring

/-- eta star at s is at most 64 log 2 squared times 49 s squared times e to the minus s,
for s at least 1. -/
theorem starWeight_abs_le_exp {s : ℝ} (hs : 1 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * (s ^ 2 * Real.exp (-s)) := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by nlinarith)
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-s) := by gcongr
    _ = _ := by ring

/-- Boundary term at 0 of the integration by parts, step 2 of the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, from the Gaussian bound on eta star. -/
theorem starWeight_mul_tendsto_zero :
    Tendsto (fun s => s * Task580.starWeight s) (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hlim : Tendsto (fun s : ℝ => K * s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => K * s ^ 3) (𝓝 0) (𝓝 (K * 0 ^ 3)) :=
      (continuous_const.mul (continuous_pow 3)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have := starWeight_abs_le_sq hs0.le
  calc s * |Task580.starWeight s| ≤ s * (K * s ^ 2) := by gcongr
    _ = K * s ^ 3 := by ring

/-- Boundary term at infinity of the integration by parts, step 2 of the partial summation
replacing Helfgott 1312.7748v2 page 59 eq 7.16, from the Gaussian bound on eta star. -/
theorem starWeight_mul_tendsto_top :
    Tendsto (fun s => s * Task580.starWeight s) atTop (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hlim : Tendsto (fun s : ℝ => K * (s ^ 3 * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have := starWeight_abs_le_exp hs
  calc s * |Task580.starWeight s| ≤ s * (K * (s ^ 2 * Real.exp (-s))) := by gcongr
    _ = K * (s ^ 3 * Real.exp (-s)) := by ring

/-- The eta star weight is integrable on the positive axis, since its integral is nonzero. -/
theorem starWeight_integrableOn : IntegrableOn Task580.starWeight (Set.Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [Task580.starWeight_integral]
  have : (0 : ℝ) < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hk]; positivity

/-- The mass of eta star is minus the first moment of its derivative, by parts. -/
theorem starWeight_mass_by_parts :
    (∫ s in Set.Ioi (0 : ℝ), s * deriv Task580.starWeight s) =
      -∫ s in Set.Ioi (0 : ℝ), Task580.starWeight s := by
  have hint : IntegrableOn (fun s => s * deriv Task580.starWeight s) (Set.Ioi 0) := by
    refine Integrable.mono' abel_deriv_moment_of_leaves.1
      (measurable_id.mul (measurable_deriv Task580.starWeight)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
    (u := fun s : ℝ => s) (u' := fun _ => 1) (v := Task580.starWeight)
    (v' := deriv Task580.starWeight)
    (fun s _ => hasDerivAt_id s)
    (fun s hs => (starWeight_differentiableAt_nonneg s (le_of_lt hs)).hasDerivAt)
    hint (starWeight_integrableOn.congr_fun (fun s _ => by simp) measurableSet_Ioi)
    starWeight_mul_tendsto_zero starWeight_mul_tendsto_top
  simpa using h

/-- Glue: abel_mass_identity from the LEAFs, statement copied verbatim. -/
theorem abel_mass_identity_of_leaves (x : ℝ) (hx : 0 < x) :
    x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t) =
      -∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x := by
  have h := integral_comp_mul_left_Ioi
    (fun s => s * deriv Task580.starWeight s) 0 (inv_pos.mpr hx)
  simp only [mul_zero, smul_eq_mul, inv_inv] at h
  have heq : (∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x) =
      ∫ t in Set.Ioi (0 : ℝ), x⁻¹ * t * deriv Task580.starWeight (x⁻¹ * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only
    rw [show x⁻¹ * t = t / x by ring]
    ring
  rw [heq, h, starWeight_mass_by_parts]
  ring

/-- t to the k times e to the minus b t is integrable on the positive axis. -/
theorem integrableOn_pow_mul_exp_neg (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(b * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := b)
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) (by norm_num) hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul, Real.rpow_natCast]

/-- psi of t is at most t times t plus 1 for t nonnegative, from Lambda of n at most n. -/
theorem psiSum_le (t : ℝ) (ht : 0 ≤ t) :
    (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (t + 1) * t := by
  have hb : ∀ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) ≤ t := by
    intro n hn
    have hn' : n ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : (n : ℝ) ≤ t := (Nat.cast_le.mpr hn').trans (Nat.floor_le ht)
    calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ n := Real.log_le_self (Nat.cast_nonneg n)
      _ ≤ t := h1
  have := Finset.sum_le_card_nsmul _ _ _ hb
  rw [Finset.card_range, nsmul_eq_mul] at this
  have h2 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ t + 1 := by
    push_cast; linarith [Nat.floor_le ht]
  nlinarith

/-- Integrability of the Abel summation integrand, step 1 of the partial summation replacing
Helfgott 1312.7748v2 page 59 eq 7.16, from psi of t at most t times t plus 1 and the envelope
LEAF. -/
theorem abel_psi_integrable (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          deriv Task580.starWeight (t / x) / x) (Set.Ioi 0) := by
  have hb : 0 < 46 / x := by positivity
  have hg : IntegrableOn (fun t : ℝ => 200 / x * (t ^ 2 * Real.exp (-(46 / x * t)) +
      t ^ 1 * Real.exp (-(46 / x * t)))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg 2 hb).add (integrableOn_pow_mul_exp_neg 1 hb)).const_mul _
  have hm : Measurable (fun t : ℝ =>
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) :=
    (measurable_from_top (f := fun k : ℕ =>
      ∑ n ∈ Finset.range (k + 1), (ArithmeticFunction.vonMangoldt n : ℝ))).comp
      Nat.measurable_floor
  refine Integrable.mono' hg ?_ ?_
  · exact ((hm.mul ((measurable_deriv Task580.starWeight).comp
      (measurable_id.div_const x))).div_const x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hP0 : 0 ≤ ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hP := psiSum_le t ht0.le
    have h := starWeight_deriv_envelope (t / x)
    rw [abs_of_pos (div_pos ht0 hx), show -46 * (t / x) = -(46 / x * t) by ring] at h
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hP0, abs_of_pos hx]
    have he : 0 ≤ Real.exp (-(46 / x * t)) := (Real.exp_pos _).le
    rw [div_le_iff₀ hx]
    have : 200 / x * (t ^ 2 * Real.exp (-(46 / x * t)) + t ^ 1 * Real.exp (-(46 / x * t))) * x
        = ((t + 1) * t) * (200 * Real.exp (-(46 / x * t))) := by
      field_simp
    rw [this]
    exact mul_le_mul hP h (abs_nonneg _) (by positivity)

/-- Boundary term of Abel summation, step 1 of the partial summation replacing Helfgott
1312.7748v2 page 59 eq 7.16, from psi of n at most n times n plus 1 and the Gaussian bound. -/
theorem abel_boundary_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => Task580.starWeight (n / x) *
      ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ)) atTop (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hK : 0 ≤ K := by positivity
  have hu : Tendsto (fun n : ℕ => (n : ℝ) / x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hx
  have hlim : Tendsto (fun n : ℕ => K * (x + 1) ^ 2 * (((n : ℝ) / x) ^ 4 *
      Real.exp (-((n : ℝ) / x)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hu).const_mul
      (K * (x + 1) ^ 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
  set u : ℝ := (n : ℝ) / x with hudef
  have hnx : (n : ℝ) = x * u := by rw [hudef]; field_simp
  have hP0 : 0 ≤ ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ) :=
    Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hP : ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      ((n : ℝ) + 1) * n := by
    have := psiSum_le (n : ℝ) (Nat.cast_nonneg n)
    rwa [Nat.floor_natCast, Nat.range_succ_eq_Icc_zero] at this
  have hW := starWeight_abs_le_exp hn
  have hE : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hpoly : ((n : ℝ) + 1) * n ≤ (x + 1) ^ 2 * u ^ 2 := by
    rw [hnx]
    have h1 : x * u + 1 ≤ (x + 1) * u := by nlinarith
    have h2 : x * u ≤ (x + 1) * u := by nlinarith
    have h3 : 0 ≤ x * u := by nlinarith
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
  calc |Task580.starWeight u| * ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ)
      ≤ (K * (u ^ 2 * Real.exp (-u))) * ((x + 1) ^ 2 * u ^ 2) :=
        mul_le_mul hW (hP.trans hpoly) hP0 (by positivity)
    _ = K * (x + 1) ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring

/-- Glue: abel_sum_identity from the LEAFs, statement copied verbatim. -/
theorem abel_sum_identity_of_leaves (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) =
      -∫ t in Set.Ioi (0 : ℝ),
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          deriv Task580.starWeight (t / x) / x := by
  set f : ℝ → ℝ := fun t => Task580.starWeight (t / x) with hf
  set c : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) with hc
  have hhd : ∀ t, 0 ≤ t → HasDerivAt f (deriv Task580.starWeight (t / x) * (1 / x)) t := by
    intro t ht
    have hW := (starWeight_differentiableAt_nonneg (t / x) (div_nonneg ht hx.le)).hasDerivAt
    exact HasDerivAt.comp (h₂ := Task580.starWeight) (h := fun t => t / x) t hW
      ((hasDerivAt_id t).div_const x)
  have hderiv : ∀ t, 0 ≤ t → deriv f t = deriv Task580.starWeight (t / x) / x := by
    intro t ht
    rw [(hhd t ht).deriv]; ring
  have hdiff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f t :=
    fun t ht => (hhd t ht).differentiableAt
  have hb : 0 < 46 / x := by positivity
  have hfint : IntegrableOn (deriv f) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hg : IntegrableOn (fun t : ℝ => 200 / x * Real.exp (-(46 / x * t))) (Set.Ioi 0) := by
      have h0 : IntegrableOn (fun t : ℝ => Real.exp (-(46 / x) * t)) (Set.Ioi 0) :=
        exp_neg_integrableOn_Ioi 0 hb
      have h1 := h0.const_mul (200 / x)
      refine IntegrableOn.congr_fun h1 (fun t _ => ?_) measurableSet_Ioi
      simp only [neg_mul]
    refine Integrable.mono' hg (measurable_deriv f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [hderiv t ht0.le, Real.norm_eq_abs, abs_div, abs_of_pos hx]
    have h := starWeight_deriv_envelope (t / x)
    rw [abs_of_pos (div_pos ht0 hx), show -46 * (t / x) = -(46 / x * t) by ring] at h
    rw [div_le_iff₀ hx]
    have : 200 / x * Real.exp (-(46 / x * t)) * x = 200 * Real.exp (-(46 / x * t)) := by
      field_simp
    rw [this]; exact h
  have hP := abel_psi_integrable x hx
  have heqon : ∀ t ∈ Set.Ioi (0 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          deriv Task580.starWeight (t / x) / x := by
    intro t ht
    rw [hderiv t (le_of_lt ht), ← Nat.range_succ_eq_Icc_zero]
    simp only [hc]; ring
  have hdom : (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[atTop]
      (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          deriv Task580.starWeight (t / x) / x) := by
    refine (EventuallyEq.isBigO ?_)
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact heqon t ht
  have hgi : IntegrableAtFilter (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ)) * deriv Task580.starWeight (t / x) / x) atTop :=
    ⟨Set.Ioi 0, Ioi_mem_atTop 0, hP⟩
  have hT := tendsto_sum_mul_atTop_nhds_one_sub_integral (f := f) (c := c) hdiff
    hfint.locallyIntegrableOn (abel_boundary_tendsto x hx) hdom hgi
  have hI : (∫ t in Set.Ioi 0, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∫ t in Set.Ioi (0 : ℝ), (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ)) * deriv Task580.starWeight (t / x) / x :=
    setIntegral_congr_fun measurableSet_Ioi heqon
  rw [hI, zero_sub] at hT
  have hsum : Summable fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x) := by
    refine Summable.of_norm ?_
    refine (Task420.etaStar_coefficients_summable hx).congr (fun n => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_real]
    rfl
  have hS := hsum.hasSum.tendsto_sum_nat
  have hS' : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, f k * c k) atTop
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x))) := by
    have := hS.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, ← Nat.range_succ_eq_Icc_zero, hf, hc]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  exact tendsto_nhds_unique hS' hT

end LeanLab.Ternary.Feed1122Decomp580bP2b
