import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.BacklundContour715
import LeanLab.PNTPort.StrongPNT.ZetaConj
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles

import LeanLab.Routes.Decomp1551b
import LeanLab.PNTPort.DirichletZF.SiegelSigns
import LeanLab.HelfgottMajor.SPLIT_strip_count_at_one_le_explicit

/-! The upper rectangle used on page 73 of the Helfgott book. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.Backlund715
open Complex Set ZeroCount1623 Filter Topology
open LeanLab.Routes.Decomp1551b
open scoped ComplexConjugate

/-- On an upper rectangle without boundary zeros the book gives each enclosed zero full weight. -/
theorem count_rectangle {f : ℂ → ℂ} (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (hz : ∀ z, f z = 0 ↔ riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1)
    (hm : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 →
      analyticOrderNatAt f z = analyticOrderNatAt riemannZeta z)
    (hr : ∀ z, f z = 0 → z.im ≠ 0)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T)
    (hf : (Complex.Rectangle (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ) ∩ {z : ℂ | f z = 0}).Finite) :
    (bookCount χ T : ℂ) = ∑ z ∈ hf.toFinset, (analyticOrderNatAt f z : ℂ) := by
  classical
  have hset : (stripZeros_finite χ T).toFinset.filter (fun z => 0 ≤ z.im) = hf.toFinset := by
    ext z
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq,
      stripZeros, DirichletCharacter.LFunction_modOne_eq, Complex.Rectangle, mem_reProdIm]
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 2), uIcc_of_le hT.le, hz]
    constructor
    · rintro ⟨⟨h0, h1, h2, h3⟩, h4⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, h4, (le_abs_self _).trans h3⟩, h0, h1, h2⟩
    · rintro ⟨⟨_, h3, h4⟩, h0, h1, h2⟩
      exact ⟨⟨h0, h1, h2, by rwa [abs_of_nonneg h3]⟩, h3⟩
  unfold bookCount
  rw [hset]
  push_cast
  refine Finset.sum_congr rfl fun z h => ?_
  have h0 : f z = 0 := (hf.mem_toFinset.mp h).2
  obtain ⟨h1,h2,h3⟩ := (hz z).mp h0
  simp [halfWeight, hr z h0, ho z h1 h2 h3, mult, DirichletCharacter.LFunction_modOne_eq,
    hm z h1 h2 h3]
private theorem xi_conj (s : ℂ) : xi (conj s) = conj (xi s) := by
  have h := completedRiemannZeta_conj s
  simp only [completedRiemannZeta_eq, map_sub, map_div₀, map_one] at h
  have h' : completedRiemannZeta₀ (conj s) = conj (completedRiemannZeta₀ s) := by linear_combination h
  simp only [xi, h', map_add, map_div₀, map_mul, map_sub, map_one, map_ofNat]

private theorem xi_diff : Differentiable ℂ xi := by
  unfold xi
  have hg := differentiable_completedZeta₀
  fun_prop

private theorem xi_log_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  have he : xi = fun z => conj (xi (conj z)) := by funext z; simp [xi_conj]
  have hd : deriv xi (conj s) = conj (deriv xi s) := by
    conv_lhs => rw [he]
    exact deriv_conj_conj' xi s
  simp [logDeriv_apply, hd, xi_conj]

/-- The logarithmic derivative of xi changes sign and conjugates on reflection in the critical line. -/
theorem xi_reflect (s : ℂ) : logDeriv xi (1 - conj s) = -conj (logDeriv xi s) := by
  let w := conj s
  have h := (xi_diff (1-w)).hasDerivAt.comp w ((hasDerivAt_id w).const_sub 1)
  have he : (fun z : ℂ => xi (1-z)) = xi := funext xi_one_sub
  change HasDerivAt (fun z => xi (1-z)) (deriv xi (1-w) * -1) w at h
  rw [he] at h
  have hd : deriv xi (1-w) = - deriv xi w := by rw [h.deriv]; ring
  change logDeriv xi (1-w) = _
  rw [← xi_log_conj, logDeriv_apply, logDeriv_apply, hd, xi_one_sub, neg_div]

private theorem xi_real_nonzero {z : ℂ} (hz : xi z = 0) : z.im ≠ 0 := by
  intro hi
  obtain ⟨h, h0, h1⟩ := (xi_zero_iff.1 z).mp hz
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have hv := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg h0 h1).2
  rw [he, h] at hv
  exact (lt_irrefl 0) hv

/-- The real part of the normalized upper rectangle integral equals the one sided zero count. -/
theorem xi_rectangle_count (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    RectangleIntegral' (logDeriv xi) (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ) = (bookCount χ T : ℂ) := by
  have he : ∃ w, xi w ≠ 0 := ⟨0, by rw [xi_at_zero_and_one.1]; norm_num⟩
  have hf := SplitStripCount.rect_zeros_finite (z := (⟨-1,0⟩ : ℂ)) (w := (⟨2,T⟩ : ℂ)) xi_diff he
  rw [count_rectangle χ hT xi_zero_iff.1 xi_zero_iff.2 (fun _ => xi_real_nonzero) ho hf]
  apply SplitStripCount.rect_logDeriv_eq_sum_mult (by norm_num) hT.le
    (fun u _ => xi_diff.analyticAt u) (fun u _ => SplitStripCount.analyticOrderAt_ne_top_of_entire xi_diff he u)
  intro z hb hz
  obtain ⟨h,h0,h1⟩ := (xi_zero_iff.1 z).mp hz
  rcases hb with ((hbot | hleft) | htop) | hright
  · exact xi_real_nonzero hz hbot.2
  · have hr : z.re = -1 := hleft.1
    linarith
  · exact ho z h h0 h1 htop.2
  · have hr : z.re = 2 := hright.1
    linarith

/-- Logarithmic differentiation of xi on the zero free part of the right half plane. -/
theorem logDeriv_xi_off_zeros (s : ℂ) (hs : 0 < s.re) (hne : s ≠ 1)
    (hzeta : riemannZeta s ≠ 0) :
    logDeriv xi s = 1 / s + 1 / (s - 1) - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2
      + logDeriv riemannZeta s := by
  have heq : ∀ z : ℂ, 0 < z.re → z ≠ 1 → xi z =
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) * riemannZeta z * (2 : ℂ)⁻¹ := by
    intro z hz hz1'
    have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
    have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1')
    have hG : Gamma (z / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hpi : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    rw [riemannZeta_eq_completedRiemannZeta₀ hz0]
    unfold xi
    field_simp
    ring
  have heq' : xi =ᶠ[𝓝 s] (fun z =>
      z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) * riemannZeta z * (2 : ℂ)⁻¹) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs, isOpen_ne.mem_nhds hne] with z hz hn
    exact heq z hz hn
  rw [(logDeriv_congr_nhds heq').self_of_nhds, logDeriv_mul_const _ _ (by norm_num)]
  have hs0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  have hG : Gamma (s / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := (Complex.cpow_ne_zero_iff).mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hdG : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s := by
    apply DifferentiableAt.comp s ((hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt)
    fun_prop
  have hdpi : DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s := by
    exact (show DifferentiableAt ℂ (fun z : ℂ => -z / 2) s by fun_prop).const_cpow
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [logDeriv_fun_mul s (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hpi) hG)
    hzeta (by fun_prop) (differentiableAt_riemannZeta hne)]
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1) * (Real.pi : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Gamma (z / 2)) s (mul_ne_zero (mul_ne_zero hs0 hs1) hpi) hG
    ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul hdpi) hdG]
  rw [logDeriv_fun_mul (f := fun z : ℂ => z * (z - 1))
    (g := fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s (mul_ne_zero hs0 hs1) hpi (by fun_prop) hdpi]
  rw [logDeriv_fun_mul s hs0 hs1 (by fun_prop) (by fun_prop)]
  have hp : logDeriv (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    rw [logDeriv_fun_comp (f := fun z : ℂ => (Real.pi : ℂ) ^ z)
      (g := fun z : ℂ => -z / 2) (by fun_prop (disch := exact Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))) (by fun_prop)]
    simp only [Complex.logDeriv_const_cpow (ofReal_ne_zero.mpr Real.pi_ne_zero)]
    simp [← Complex.ofReal_log Real.pi_pos.le]
    ring
  have hgamma : logDeriv (fun z : ℂ => Gamma (z / 2)) s = digamma (s / 2) / 2 := by
    rw [logDeriv_fun_comp (f := Gamma) (g := fun z : ℂ => z / 2)
      (hasDerivAt_Gamma_of_re_pos (by simp; linarith)).differentiableAt (by fun_prop)]
    simp [← digamma_def, div_eq_mul_inv]
  rw [hp, hgamma]
  simp [logDeriv_apply]
  ring
open MeasureTheory intervalIntegral

private theorem pathIm_add (f g : ℂ → ℂ) (T : ℝ)
    (fv : IntervalIntegrable (fun y : ℝ => f (2 + (y : ℂ) * I)) volume 0 T)
    (gv : IntervalIntegrable (fun y : ℝ => g (2 + (y : ℂ) * I)) volume 0 T)
    (fh : IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ) * I)) volume (1/2) 2)
    (gh : IntervalIntegrable (fun x : ℝ => g (x + (T : ℂ) * I)) volume (1/2) 2) :
    pathIm (fun z => f z + g z) T = pathIm f T + pathIm g T := by
  unfold pathIm
  simp_rw [add_mul]
  rw [integral_add (fv.mul_const _) (gv.mul_const _), integral_add fh gh]
  simp only [sub_im, add_im]
  ring

/-- Off zero ordinates the upper rectangle gives the exact Riemann von Mangoldt identity. -/
theorem backlund_identity (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 0 < T)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    bookCount χ T = BookZeroS1127b.rsTheta T / Real.pi + 1 + BookZeroS1127.zetaS T := by
  let P (z : ℂ) := z⁻¹ + (z-1)⁻¹
  let G (z : ℂ) := logDeriv Complex.Gamma (z/2)/2 - (Real.log Real.pi : ℂ)/2
  let Z := logDeriv riemannZeta
  have top_nz (x : ℝ) : xi ((x : ℂ) + T*I) ≠ 0 := by
    intro h
    obtain ⟨ha,hb,hc⟩ := (xi_zero_iff.1 _).mp h
    exact ho _ ha hb hc (by simp)
  have lc {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (hn : f z ≠ 0) :
      ContinuousAt (logDeriv f) z :=
    h.deriv.continuousAt.div h.continuousAt hn
  have top_cont : Continuous (fun x : ℝ => logDeriv xi (x + (T : ℂ)*I)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply ContinuousAt.comp (f := fun x : ℝ => (x : ℂ) + T*I)
    · exact lc (xi_diff.analyticAt _) (top_nz x)
    · fun_prop
  have fold := rectangle_fold T xi_reflect
    (fun x => by simpa only [conj_ofReal] using (xi_log_conj (x : ℂ)).symm) top_cont
  change _ = 2 * pathIm (logDeriv xi) T at fold
  have hcount := xi_rectangle_count χ hT ho
  let R := RectangleIntegral (logDeriv xi) (⟨-1,0⟩ : ℂ) (⟨2,T⟩ : ℂ)
  change (1 / (2 * (Real.pi : ℂ) * I)) * R = _ at hcount
  have he : R = (2 * (Real.pi : ℂ) * I) * (bookCount χ T : ℂ) := by
    have hn : 2 * (Real.pi : ℂ) * I ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hn] at hcount
    linear_combination hcount
  have him := congrArg im he
  change R.im = _ at fold
  norm_num [mul_im, mul_re] at him
  have hval : Real.pi * bookCount χ T = pathIm (logDeriv xi) T := by linarith
  have top_point (x : ℝ) (hx : x ∈ Set.uIcc (1/2 : ℝ) 2) :
      0 < ((x : ℂ)+T*I).re ∧ (x : ℂ)+T*I ≠ 1 ∧ riemannZeta ((x : ℂ)+T*I) ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hp : 0 < ((x : ℂ)+T*I).re := by simp; linarith [hx.1]
    refine ⟨hp, fun h => ?_, fun h => ?_⟩
    · have := congrArg im h
      simp at this
      linarith
    · by_cases h1 : ((x : ℂ)+T*I).re < 1
      · exact ho _ h hp h1 (by simp)
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h1) h
  have right_point (y : ℝ) : 0 < (2+(y : ℂ)*I).re ∧ 2+(y : ℂ)*I ≠ 1 ∧
      riemannZeta (2+(y : ℂ)*I) ≠ 0 := by
    refine ⟨by norm_num, fun h => ?_, riemannZeta_ne_zero_of_one_le_re (by norm_num)⟩
    have := congrArg re h
    norm_num at this
  have integr {f : ℂ → ℂ} (hf : ∀ z : ℂ, 0 < z.re → z ≠ 1 → riemannZeta z ≠ 0 → ContinuousAt f z) :
      IntervalIntegrable (fun y : ℝ => f (2 + (y : ℂ)*I)) volume 0 T ∧
      IntervalIntegrable (fun x : ℝ => f (x + (T : ℂ)*I)) volume (1/2) 2 := by
    constructor
    · apply ContinuousOn.intervalIntegrable
      intro y _
      obtain ⟨h1,h2,h3⟩ := right_point y
      exact ((hf _ h1 h2 h3).comp (f := fun y : ℝ => 2 + (y : ℂ)*I) (by fun_prop)).continuousWithinAt
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      obtain ⟨h1,h2,h3⟩ := top_point x hx
      exact ((hf _ h1 h2 h3).comp (f := fun x : ℝ => (x : ℂ)+T*I) (by fun_prop)).continuousWithinAt
  obtain ⟨pv,ph⟩ := integr (f := P) (by
    intro z hz hn _
    have hnz : z ≠ 0 := by intro h; subst z; norm_num at hz
    exact (continuousAt_id.inv₀ hnz).add
      ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hn)))
  obtain ⟨gv,gh⟩ := integr (f := G) (by
    intro z hz _ _
    have hh : 0 < (z/2).re := by simpa using half_pos hz
    have ha : AnalyticAt ℂ Complex.Gamma (z/2) :=
      DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
        (fun w hw => (hasDerivAt_Gamma_of_re_pos hw).differentiableAt.differentiableWithinAt)
        ((isOpen_re_gt 0).mem_nhds hh)
    exact (((lc ha (Gamma_ne_zero_of_re_pos hh)).comp (f := fun z : ℂ => z/2)
      (by fun_prop)).div_const 2).sub continuousAt_const)
  obtain ⟨zv,zh⟩ := integr (f := Z) (fun z _ h1 hn => lc (analyticOn_riemannZeta z h1) hn)
  have eqp (z : ℂ) (h1 : 0 < z.re) (h2 : z ≠ 1) (h3 : riemannZeta z ≠ 0) :
      logDeriv xi z = P z + G z + Z z := by
    rw [logDeriv_xi_off_zeros z h1 h2 h3]
    simp only [P,G,Z,one_div,digamma_def]
    ring
  have hpath : pathIm (logDeriv xi) T = pathIm (fun z => P z + G z + Z z) T := by
    unfold pathIm
    congr 2
    · apply integral_congr
      intro y _
      obtain ⟨h1,h2,h3⟩ := right_point y
      exact congrArg (fun w : ℂ => w * I) (eqp _ h1 h2 h3)
    · apply integral_congr
      intro x hx
      obtain ⟨h1,h2,h3⟩ := top_point x hx
      exact eqp _ h1 h2 h3
  rw [hpath, pathIm_add _ Z T (pv.add gv) zv (ph.add gh) zh, pathIm_add P G T pv gv ph gh,
    show pathIm P T = Real.pi from pathIm_poles hT, show pathIm G T = _ from pathIm_gamma T] at hval
  change bookCount χ T = _ / Real.pi + 1 + pathIm Z T / Real.pi
  field_simp [Real.pi_ne_zero]
  linarith

end LeanLab.HelfgottMajor.Backlund715
