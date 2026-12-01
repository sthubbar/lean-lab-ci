import LeanLab.HelfgottMajor.BookZeroS1127c

/-!
The phase used to evaluate Hardy Z in the low zeta zero window.
See Edwards chapter 6, page 96, and Helfgott Part I, page 73, before display 3.62.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex MeasureTheory

/-- The integrated Riemann Siegel theta of Helfgott gives the phase of Hardy Z. -/
theorem hardyZ_eq_theta_mul_zeta (t : ℝ) :
    (hardyZ t : ℂ) = Complex.exp ((rsTheta t : ℂ) * I) *
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let z (u : ℝ) := (1 / 4 : ℂ) + ((u / 2 : ℝ) : ℂ) * I
  let a (u : ℝ) := I / 2 * logDeriv Complex.Gamma (z u)
  let p (u : ℝ) := ∫ v in (0 : ℝ)..u, a v
  have hzd (u : ℝ) : HasDerivAt z (I / 2) u := by
    convert ((Complex.ofRealCLM.hasDerivAt (x := u)).div_const (2 : ℂ)).mul_const I |>.const_add
      (1 / 4 : ℂ) using 1 <;> simp [z]
    ring
  have hzRe (u : ℝ) : (z u).re = 1 / 4 := by simp [z]
  have hz_mem (u : ℝ) : z u ∈ {w : ℂ | 0 < w.re} := by
    change 0 < (z u).re
    rw [hzRe]
    norm_num
  have hG (u : ℝ) : Complex.Gamma (z u) ≠ 0 := by
    exact Complex.Gamma_ne_zero (BookZeroS1127c.path_ne u)
  have hGD : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    have hw' : 0 < w.re := hw
    apply (Complex.differentiableAt_Gamma w (fun n hn => ?_)).differentiableWithinAt
    rw [hn] at hw'
    simpa using hw'.not_ge (by simp : (-(n : ℂ)).re ≤ 0)
  have hGC : ContinuousOn (deriv Complex.Gamma) {w : ℂ | 0 < w.re} :=
    (hGD.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).deriv.continuousOn
  have hzc : Continuous z := continuous_iff_continuousAt.mpr fun u => (hzd u).continuousAt
  have ha : Continuous a := by
    simp only [a, logDeriv_apply]
    exact ((hGC.comp_continuous hzc hz_mem).div
      (hGD.continuousOn.comp_continuous hzc hz_mem) hG).const_mul _
  have hpd (u : ℝ) : HasDerivAt p (a u) u := (ha.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hgz (u : ℝ) : HasDerivAt (fun v => Complex.Gamma (z v))
      (a u * Complex.Gamma (z u)) u := by
    refine ((Complex.differentiableAt_Gamma (z u) (BookZeroS1127c.path_ne u)).hasDerivAt.comp u
      (hzd u)).congr_deriv ?_
    dsimp [a]
    rw [logDeriv_apply]
    field_simp [hG u]
  let F (u : ℝ) := Complex.exp (-p u) * Complex.Gamma (z u)
  have hFd (u : ℝ) : HasDerivAt F 0 u := by
    refine ((hpd u).neg.cexp.mul (hgz u)).congr_deriv ?_
    ring
  have hF : F t = F 0 := is_const_of_deriv_eq_zero
    (fun u => (hFd u).differentiableAt) (fun u => (hFd u).deriv) t 0
  have hΓ : Complex.Gamma (z t) = (Real.Gamma (1 / 4) : ℂ) * Complex.exp (p t) := by
    have hz0 : z 0 = ((1 / 4 : ℝ) : ℂ) := by simp [z]
    change Complex.exp (-p t) * Complex.Gamma (z t) = _ at hF
    have hF0 : F 0 = (Real.Gamma (1 / 4) : ℂ) := by
      have hp0 : p 0 = 0 := intervalIntegral.integral_same
      dsimp only [F]
      rw [hp0, neg_zero, Complex.exp_zero, one_mul, hz0, Complex.Gamma_ofReal]
    rw [hF0] at hF
    calc
      Complex.Gamma (z t) = (Complex.exp (p t) * Complex.exp (-p t)) * Complex.Gamma (z t) := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = _ := by rw [mul_assoc, hF, mul_comm]
  have hpim : (p t).im = ∫ u in (0 : ℝ)..t, (logDeriv Complex.Gamma (z u)).re / 2 := by
    change Complex.imCLM (∫ u in (0 : ℝ)..t, a u) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (ha.intervalIntegrable 0 t)]
    apply intervalIntegral.integral_congr
    intro u _
    simp [a, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  let s := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs : s / 2 = z t := by dsimp [s, z]; push_cast; ring
  let A := p t - (Real.log Real.pi : ℂ) * z t
  have hAim : A.im = rsTheta t := by
    have hzim : (z t).im = t / 2 := by simp [z]
    simp only [A, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, hzim, hpim, rsTheta, z]
    ring
  have hg : Gammaℝ s = (Real.Gamma (1 / 4) : ℂ) * Complex.exp A := by
    rw [Gammaℝ_def, neg_div, hs, cpow_def_of_ne_zero (by exact_mod_cast Real.pi_ne_zero),
      ← Complex.ofReal_log Real.pi_pos.le, hΓ]
    unfold A
    rw [sub_eq_add_neg, Complex.exp_add]
    ring_nf
  have hr : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hphase : Gammaℝ s / (‖Gammaℝ s‖ : ℝ) = Complex.exp ((rsTheta t : ℂ) * I) := by
    have hA : Complex.exp A =
        (Real.exp A.re : ℂ) * Complex.exp ((A.im : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
    rw [hg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp, hA,
      Complex.ofReal_mul, hAim]
    have hr' : (Real.Gamma (1 / 4) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have he' : (Real.exp A.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    field_simp
  have hsre : s.re = 1 / 2 := by simp [s]
  have hs0 : s ≠ 0 := by intro he; rw [he] at hsre; norm_num at hsre
  have hg0 : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by rw [hsre]; norm_num)
  have hc : completedRiemannZeta s = riemannZeta s * Gammaℝ s := by
    rw [riemannZeta_def_of_ne_zero hs0, div_mul_cancel₀ _ hg0]
  rw [ofReal_hardyZ]
  change completedRiemannZeta s / (‖Gammaℝ s‖ : ℝ) = _
  rw [hc, mul_div_assoc, hphase, mul_comm]

end LeanLab.HelfgottMajor.BookZeroS1127b
