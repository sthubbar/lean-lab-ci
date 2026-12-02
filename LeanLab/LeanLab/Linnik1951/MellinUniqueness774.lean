/-
P0093 page 156 equation 4.1 and page 159 equation 5.1.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Burst1122LineShift

namespace LeanLab.Linnik1951.Task519

open Filter MeasureTheory Set
open scoped FourierTransform Topology

/-- An exponentially integrable function vanishes at every continuity point
if its complex exponential transform has zeros accumulating on the imaginary axis. -/
theorem eq_zero_of_exponential_integral774 {F : ℝ → ℂ} (hF : Measurable F)
    {δ x : ℝ} (hδ : 0 < δ)
    (hbound : Integrable (fun t : ℝ => (1 + |t|) * Real.exp (δ * |t|) * ‖F t‖))
    (hzero : ∃ᶠ w : ℂ in 𝓝[≠] ((x : ℂ) * Complex.I),
      (∫ t : ℝ, Complex.exp ((t : ℂ) * w) * F t) = 0)
    {t : ℝ} (ht : ContinuousAt F t) : F t = 0 := by
  let U : Set ℂ := {w | |w.re| < δ}
  let H : ℂ → ℂ := fun w => ∫ u : ℝ, Complex.exp ((u : ℂ) * w) * F u
  have hopen : IsOpen U := isOpen_lt Complex.continuous_re.abs continuous_const
  have hexp (w : ℂ) (hw : w ∈ U) (u : ℝ) :
      ‖Complex.exp ((u : ℂ) * w)‖ ≤ Real.exp (δ * |u|) := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    apply Real.exp_le_exp.mpr
    calc
      u * w.re ≤ |u * w.re| := le_abs_self _
      _ = |u| * |w.re| := abs_mul _ _
      _ ≤ δ * |u| := by
        rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (show |w.re| ≤ δ from hw.le) (abs_nonneg _)
  have hint (w : ℂ) (hw : w ∈ U) :
      Integrable (fun u : ℝ => Complex.exp ((u : ℂ) * w) * F u) := by
    refine hbound.mono' (by fun_prop) (.of_forall fun u => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ Real.exp (δ * |u|) := hexp w hw u
      _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (abs_nonneg _))
  have hd : DifferentiableOn ℂ H U := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply HasDerivAt.differentiableAt
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (hopen.mem_nhds hw) (μ := volume)
      (F := fun w (u : ℝ) => Complex.exp ((u : ℂ) * w) * F u)
      (F' := fun w (u : ℝ) => (u : ℂ) * Complex.exp ((u : ℂ) * w) * F u)
      (.of_forall fun v => by fun_prop) (hint w hw) (by fun_prop)
      (.of_forall fun u v hv => ?_) hbound (.of_forall fun u v _ => ?_)).2
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      · exact le_add_of_nonneg_left zero_le_one
      · exact hexp v hv u
    · simpa [mul_comm] using (((hasDerivAt_id v).const_mul (u : ℂ)).cexp.mul_const (F u))
  have hconn : IsPreconnected U := by
    simpa only [U, abs_lt, Set.ofPred_and] using
      ((convex_halfSpace_re_gt (r := -δ)).inter (convex_halfSpace_re_lt (r := δ))).isPreconnected
  have him (v : ℝ) : (v : ℂ) * Complex.I ∈ U := by simpa [U] using hδ
  have hH := (hd.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const hconn (him x) hzero
  have hfourier : 𝓕 F = 0 := by
    funext v
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply]
    simpa only [H, smul_eq_mul, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm] using
      hH (him (-2 * Real.pi * v))
  have hFint : Integrable F := by
    simpa using hint 0 (by simpa [U] using hδ)
  have hFourierInt : Integrable (𝓕 F) := hfourier ▸ integrable_zero _ _ _
  have hInv := hFint.fourierInv_fourier_eq hFourierInt ht
  simpa [hfourier, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] using
    hInv.symm

/-- If two Mellin coefficients have the same transform for phases near zero, they
agree at each common continuity point, provided their Gamma weighted norms
have an exponential moment. -/
theorem mellin_agrees_at_continuity774 (N : ℕ) (hN : 2 ≤ N) {M P : ℝ → ℂ}
    (hM : Measurable M) (hP : Measurable P) {δ : ℝ} (hδ : 0 < δ)
    (hMoment : Integrable (fun t : ℝ => (1 + |t|) * Real.exp (δ * |t|) *
      (‖Complex.Gamma (mellinLine519 N t) * M t‖ +
        ‖Complex.Gamma (mellinLine519 N t) * P t‖)))
    (heq : ∀ᶠ α : ℝ in 𝓝 0, mellinU519 N M α = mellinU519 N P α)
    {t : ℝ} (hMt : ContinuousAt M t) (hPt : ContinuousAt P t) : M t = P t := by
  let σ : ℝ := 1 / 2 + 1 / Real.log N
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hσ : 0 < σ := by
    dsimp [σ]
    have : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    positivity
  have hlineRe (u : ℝ) : (mellinLine519 N u).re = σ := by
    simp only [mellinLine519, σ, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hline : Continuous (mellinLine519 N) := by unfold mellinLine519; fun_prop
  have hΓ : Continuous fun u : ℝ => Complex.Gamma (mellinLine519 N u) := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    apply ContinuousAt.comp (g := Complex.Gamma) _ hline.continuousAt
    refine Complex.continuousAt_Gamma _ fun n hn => ?_
    have h := congrArg Complex.re hn
    simp only [hlineRe, Complex.neg_re, Complex.natCast_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let K (Q : ℝ → ℂ) (u : ℝ) := Complex.Gamma (mellinLine519 N u) * Q u
  let F : ℝ → ℂ := fun u => K M u - K P u
  have hKm (Q : ℝ → ℂ) (hQ : Measurable Q) : Measurable (K Q) :=
    hΓ.measurable.mul hQ
  have hFm : Measurable F := (hKm M hM).sub (hKm P hP)
  have hFb : Integrable (fun u : ℝ => (1 + |u|) * Real.exp (δ * |u|) * ‖F u‖) := by
    refine hMoment.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  let z (α : ℝ) : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I
  let w (α : ℝ) : ℂ := -Complex.I * Complex.log (z α)
  have hz (α : ℝ) : 0 < (z α).re := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
    positivity
  have hzn (α : ℝ) : z α ≠ 0 := by
    intro h
    simpa [h] using hz α
  have hw : Continuous w := by
    have hzc : Continuous z := by fun_prop
    have hl : Continuous (fun α => Complex.log (z α)) := by
      refine continuous_iff_continuousAt.mpr fun α => ?_
      exact hzc.continuousAt.clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hz α)))
    exact continuous_const.mul hl
  have hwinj : Function.Injective w := by
    intro α β h
    have hlog : Complex.log (z α) = Complex.log (z β) :=
      mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h
    have hbase : z α = z β := by
      simpa only [Complex.exp_log (hzn α), Complex.exp_log (hzn β)] using
        congrArg Complex.exp hlog
    have him := congrArg Complex.im hbase
    simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] at him
    exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) him
  let x : ℝ := -Real.log (1 / (N : ℝ))
  have hw0 : w 0 = (x : ℂ) * Complex.I := by
    simp only [w, z, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, x]
    rw [← Complex.ofReal_log (by positivity), Complex.ofReal_neg]
    ring
  have hwclose : ∀ᶠ α : ℝ in 𝓝 0, |(w α).re| < δ := by
    apply (Complex.continuous_re.comp hw).abs.continuousAt.eventually_lt continuousAt_const
    simpa only [Function.comp_apply, hw0, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, abs_zero] using hδ
  have hwp : Tendsto w (𝓝[≠] 0) (𝓝[≠] (w 0)) :=
    hw.continuousWithinAt.tendsto_nhdsWithin (fun _ ha => fun he => ha (hwinj he))
  have hInt (Q : ℝ → ℂ) (hQ : Measurable Q)
      (hQle : ∀ u, ‖K Q u‖ ≤ ‖K M u‖ + ‖K P u‖)
      (α : ℝ) (hα : |(w α).re| < δ) :
      Integrable (fun u : ℝ => Complex.exp ((u : ℂ) * w α) * K Q u) := by
    refine hMoment.mono' (by have := hKm Q hQ; fun_prop) (ae_of_all _ fun u => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have h := (le_abs_self (u * (w α).re)).trans_eq (abs_mul _ _)
    have h' : |u| * |(w α).re| ≤ δ * |u| := by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left hα.le (abs_nonneg _)
    calc
      _ ≤ Real.exp (δ * |u|) * ‖K Q u‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h.trans h')) (norm_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc]
        calc
          _ ≤ Real.exp (δ * |u|) * (‖K M u‖ + ‖K P u‖) := by gcongr; exact hQle u
          _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (abs_nonneg _))
  have hfactor (Q : ℝ → ℂ) (α : ℝ) :
      mellinU519 N Q α = (((1 / (2 * Real.pi) : ℝ) : ℂ) * z α ^ (-(σ : ℂ))) *
        ∫ u : ℝ, Complex.exp ((u : ℂ) * w α) * K Q u := by
    unfold mellinU519
    rw [mul_assoc (((1 / (2 * Real.pi) : ℝ) : ℂ)),
      ← integral_const_mul (z α ^ (-(σ : ℂ)))]
    congr 1
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    change z α ^ (-mellinLine519 N u) * Complex.Gamma (mellinLine519 N u) * Q u =
      z α ^ (-(σ : ℂ)) * (Complex.exp ((u : ℂ) * w α) * K Q u)
    have hp : z α ^ (-mellinLine519 N u) =
        z α ^ (-(σ : ℂ)) * Complex.exp ((u : ℂ) * w α) := by
      rw [Complex.cpow_def_of_ne_zero (hzn α), Complex.cpow_def_of_ne_zero (hzn α),
        ← Complex.exp_add]
      congr 1
      simp only [w, mellinLine519, σ]
      ring
    rw [hp]
    simp only [K, mul_assoc]
  have hFzero : ∃ᶠ w' : ℂ in 𝓝[≠] ((x : ℂ) * Complex.I),
      (∫ u : ℝ, Complex.exp ((u : ℂ) * w') * F u) = 0 := by
    rw [← hw0]
    apply hwp.frequently
    apply Filter.Eventually.frequently
    filter_upwards [hwclose.filter_mono nhdsWithin_le_nhds,
      heq.filter_mono nhdsWithin_le_nhds] with α hα hEq
    have hconst : (((1 / (2 * Real.pi) : ℝ) : ℂ) * z α ^ (-(σ : ℂ))) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (hzn α)))
    rw [hfactor M, hfactor P] at hEq
    have hm := hInt M hM (fun u => le_add_of_nonneg_right (norm_nonneg _)) α hα
    have hp := hInt P hP (fun u => le_add_of_nonneg_left (norm_nonneg _)) α hα
    simp only [F, mul_sub]
    rw [integral_sub hm hp, mul_left_cancel₀ hconst hEq, sub_self]
  have hFt : ContinuousAt F t := (hΓ.continuousAt.mul hMt).sub (hΓ.continuousAt.mul hPt)
  have hzero := eq_zero_of_exponential_integral774 hFm hδ hFb hFzero hFt
  have hgamma : Complex.Gamma (mellinLine519 N t) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hlineRe]; exact hσ)
  exact mul_left_cancel₀ hgamma (sub_eq_zero.mp hzero)

/-- Gamma supplies the exponential moment needed for Mellin uniqueness
when the coefficient is measurable and has at most cubic growth. -/
theorem gamma_mellin_exponential_moment774 (N : ℕ) (hN : 2 ≤ N)
    {M : ℝ → ℂ} (hM : Measurable M) {B : ℝ}
    (hMb : ∀ t : ℝ, ‖M t‖ ≤ B * (1 + |t|) ^ 3) :
    Integrable (fun t : ℝ => (1 + |t|) * Real.exp ((Real.pi / 4) * |t|) *
      ‖Complex.Gamma (mellinLine519 N t) * M t‖) := by
  have hB : 0 ≤ B := (norm_nonneg (M 0)).trans (by simpa using hMb 0)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : (2 : ℝ) / 3 < Real.log N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hNr
    linarith [Real.log_two_gt_d9]
  have hlogpos : 0 < Real.log N := by linarith
  have hσ (t : ℝ) : (mellinLine519 N t).re = 1 / 2 + 1 / Real.log N := by
    simp only [mellinLine519, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero]
  have hσlo (t : ℝ) : 1 / 2 ≤ (mellinLine519 N t).re := by
    rw [hσ]
    linarith [one_div_pos.mpr hlogpos]
  have hσhi (t : ℝ) : (mellinLine519 N t).re ≤ 2 := by
    rw [hσ]
    have h : 1 / Real.log N ≤ (3 : ℝ) / 2 := (div_le_iff₀ hlogpos).mpr (by linarith)
    linarith
  have hline : Continuous (mellinLine519 N) := by unfold mellinLine519; fun_prop
  have hΓ : Continuous fun t : ℝ => Complex.Gamma (mellinLine519 N t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    apply ContinuousAt.comp (g := Complex.Gamma) _ hline.continuousAt
    refine Complex.continuousAt_Gamma _ fun n hn => ?_
    have h := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.natCast_re] at h
    linarith [hσlo t, Nat.cast_nonneg (α := ℝ) n]
  let δ := Real.pi / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h6 : Integrable (fun t : ℝ => (1 + |t|) ^ 6 * Real.exp (-(δ * |t|))) := by
    have h0 := abs_pow_exp_integrable_b1122x δ hδ 0
    have h6 := abs_pow_exp_integrable_b1122x δ hδ 6
    refine ((h0.add h6).const_mul 64).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    have hpoly : (1 + |t|) ^ 6 ≤ 64 * (1 + |t| ^ 6) := by
      rcases le_total |t| 1 with ht | ht
      · have h : (1 + |t|) ^ 6 ≤ (2 : ℝ) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        linarith [pow_nonneg (abs_nonneg t) 6]
      · have h : (1 + |t|) ^ 6 ≤ (2 * |t|) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 6
        rw [mul_pow] at h
        linarith
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply, pow_zero, one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(δ * |t|))).le]
  have hweight : Continuous (fun t : ℝ => (1 + |t|) * Real.exp (δ * |t|)) := by fun_prop
  refine (h6.const_mul (9 * Real.sqrt (2 * Real.pi) * B)).mono'
    (hweight.measurable.mul (hΓ.measurable.mul hM).norm).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  have him : (mellinLine519 N t).im = t := by
    simp only [mellinLine519, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
  have hΓb := gamma_strip_two_b1122x _ (hσlo t) (hσhi t)
  rw [him] at hΓb
  rw [Real.norm_of_nonneg (by positivity), norm_mul]
  calc
    _ ≤ (1 + |t|) * Real.exp (δ * |t|) *
        ((Real.sqrt (2 * Real.pi) * (9 * (1 + |t|) ^ 2) *
          Real.exp (-(Real.pi * |t| / 2))) * (B * (1 + |t|) ^ 3)) := by
      gcongr
      exact hMb t
    _ = _ := by
      have he : Real.exp (δ * |t|) * Real.exp (-(Real.pi * |t| / 2)) =
          Real.exp (-(δ * |t|)) := by
        rw [← Real.exp_add]
        congr 1
        simp only [δ]
        ring
      linear_combination
        9 * Real.sqrt (2 * Real.pi) * B * (1 + |t|) ^ 6 * he

end LeanLab.Linnik1951.Task519
