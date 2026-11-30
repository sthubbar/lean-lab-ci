import LeanLab.HelfgottMajor.BookZeroS1127b
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import Mathlib

/-!
# Split of `BookZeroS1127b.theta_stirling`, the Stirling step of book display 3.62, burst-20261127, S1

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, the Stirling step of
display 3.62, Stirling 3.41 applied to log Gamma of iT/2 + 1/4. The theta function `rsTheta` is the
integral of its derivative, one half the real part of digamma at 1/4 + it/2 minus one half log pi.

Two LEAFs:
* `theta_limit`, HARD: theta of T minus T/2 log T over 2 pi + T/2 + pi/8 tends to 0, Stirling for
  log Gamma on the line of real part 1/4, which fixes the constant minus pi/8.
* `digamma_line`, MEDIUM: the real part of digamma at 1/4 + it/2 is log of t/2 minus 1 over 24 t
  squared, up to 0.01 over t to the 4, for t at least 14; Stirling for digamma, a consequence of
  the Binet formula proved in `Prep1122BinetSplit`. mpmath: the remainder times t to the 4 is
  -0.007311 at t = 14 and -0.007292 at t = 100.

`theta_stirling_of`, the twin of `BookZeroS1127b.theta_stirling`, is PROVED from them: the error
g of t has derivative at most 0.005 over t to the 4 in absolute value, so g minus and g plus
0.002 over t cubed are monotone, and both tend to 0.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127c
open Complex Filter Topology LeanLab.HelfgottMajor.BookZeroS1127b

/-- The path 1/4 + it/2 avoids the poles of Gamma. -/
lemma path_ne (t : ℝ) : ∀ m : ℕ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The integrand of `rsTheta` is continuous. -/
lemma cont_f : Continuous (fun t : ℝ => (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := fun s hs =>
    (Complex.differentiableAt_Gamma s (fun m h => by
      have := congrArg Complex.re h; simp at this hs; rw [this] at hs
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 0 < s.re} := hd.analyticOnNhd hU
  have hcd : ContinuousOn (deriv Complex.Gamma) {s : ℂ | 0 < s.re} := ha.deriv.continuousOn
  have hcg : ContinuousOn Complex.Gamma {s : ℂ | 0 < s.re} := hd.continuousOn
  have hp : Continuous (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by fun_prop
  have hmem : ∀ t : ℝ, (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ∈ {s : ℂ | 0 < s.re} := by
    intro t; simp
  have h1 : Continuous (fun t : ℝ => logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by
    simp only [logDeriv_apply]
    refine Continuous.div ?_ ?_ ?_
    · exact hcd.comp_continuous hp hmem
    · exact hcg.comp_continuous hp hmem
    · intro t; exact Complex.Gamma_ne_zero (path_ne t)
  exact (Complex.continuous_re.comp h1).div_const 2

/-- The derivative of `rsTheta`. -/
lemma theta_hasDerivAt (t : ℝ) : HasDerivAt rsTheta
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) t := by
  have h1 := (cont_f.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 : HasDerivAt (fun T : ℝ => T / 2 * Real.log Real.pi) (Real.log Real.pi / 2) t := by
    have := ((hasDerivAt_id t).div_const 2).mul_const (Real.log Real.pi)
    convert this using 1; simp; ring
  exact h1.sub h2

/-- The derivative of the Stirling main term with the 1/48 T term. -/
lemma theta0_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun T : ℝ => T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8 + 1 / (48 * T))
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) t := by
  have hpi := Real.pi_pos
  have hA : HasDerivAt (fun T : ℝ => T / 2) (1 / 2) t := (hasDerivAt_id' t).div_const 2
  have hl : HasDerivAt (fun T : ℝ => Real.log (T / (2 * Real.pi))) (1 / t) t := by
    have := ((hasDerivAt_id' t).div_const (2 * Real.pi)).log (by positivity)
    exact this.congr_deriv (by field_simp)
  have hi : HasDerivAt (fun T : ℝ => 1 / (48 * T)) (-(1 / (48 * t ^ 2))) t := by
    have := ((hasDerivAt_id' t).const_mul 48).inv (by positivity)
    have e : (fun T : ℝ => 1 / (48 * T)) = fun T => (48 * T)⁻¹ := by funext T; simp
    rw [e]; exact this.congr_deriv (by field_simp)
  have := (((hA.mul hl).sub hA).sub_const (Real.pi / 8)).add hi
  exact this.congr_deriv (by field_simp; ring)

/-- The derivative of c over t cubed. -/
lemma cube_hasDerivAt {t : ℝ} (ht : 0 < t) (c : ℝ) :
    HasDerivAt (fun T : ℝ => c / T ^ 3) (-(3 * c) / t ^ 4) t := by
  have := ((hasDerivAt_pow 3 t).inv (by positivity)).const_mul c
  convert this using 1
  · funext T; simp [div_eq_mul_inv]
  · field_simp; ring

/-- The point `1/4 + i x/2` of the vertical line of the book: its real part. -/
private lemma zc_re (x : ℝ) : (1 / 4 + ((x / 2 : ℝ) : ℂ) * I).re = 1 / 4 := by simp

/-- Its positive real part, so Gamma is analytic there. -/
private lemma zc_re_pos (x : ℝ) : 0 < (1 / 4 + ((x / 2 : ℝ) : ℂ) * I).re := by
  rw [zc_re]; norm_num

/-- The point is nonzero. -/
private lemma zc_ne_zero (x : ℝ) : (1 / 4 + ((x / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [zc_re] at this
  simp at this

/-- The squared norm of the point. -/
private lemma zc_normSq (x : ℝ) :
    Complex.normSq (1 / 4 + ((x / 2 : ℝ) : ℂ) * I) = 1 / 16 + x ^ 2 / 4 := by
  rw [Complex.normSq_apply]
  simp
  ring

/-- The norm of the point, `sqrt (x^2 + 1/4) / 2`. -/
private lemma zc_norm (x : ℝ) :
    ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ = Real.sqrt (x ^ 2 + 1 / 4) / 2 := by
  rw [Complex.norm_def, zc_normSq,
    show (1 : ℝ) / 16 + x ^ 2 / 4 = (x ^ 2 + 1 / 4) / 4 by ring,
    Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The real part of the reciprocal, `4 / (1 + 4 x^2)`. -/
private lemma zc_inv_re (x : ℝ) :
    (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 4 / (1 + 4 * x ^ 2) := by
  have hz := zc_ne_zero x
  have hone : (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)) = (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)⁻¹ := by
    simp
  rw [hone, Complex.inv_re, zc_re, zc_normSq]
  have : (1 : ℝ) / 16 + x ^ 2 / 4 = (1 + 4 * x ^ 2) / 16 := by ring
  rw [this]
  field_simp
  norm_num

/-- The integral of the real part of the reciprocal over the vertical line. -/
private lemma integral_zc_inv_re (T : ℝ) :
    ∫ x in (0 : ℝ)..T, (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 2 * Real.arctan (2 * T) := by
  have hpt : ∀ x : ℝ, (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re = 4 / (1 + 4 * x ^ 2) := zc_inv_re
  have hd : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => 2 * Real.arctan (2 * y)) (4 / (1 + 4 * x ^ 2)) x := by
    intro x
    have h2 : HasDerivAt (fun y : ℝ => (2 : ℝ) * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun y : ℝ => Real.arctan ((fun z : ℝ => (2 : ℝ) * z) y))
        (1 / (1 + (2 * x) ^ 2) * 2) x := h2.arctan
    refine (h3.const_mul (2 : ℝ)).congr_deriv ?_
    field_simp
    ring
  have hcont : Continuous (fun x : ℝ => 4 / (1 + 4 * x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  rw [show (fun x : ℝ => (1 / (1 / 4 + ((x / 2 : ℝ) : ℂ) * I)).re) = fun x => 4 / (1 + 4 * x ^ 2)
    from funext hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hcont.intervalIntegrable 0 T)]
  simp

/-- The integral of `log ‖1/4 + i x/2‖ / 2`, the real part of the logarithm, over the
vertical line. -/
private lemma integral_zc_log (T : ℝ) :
    ∫ x in (0 : ℝ)..T, Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2 =
      (T * Real.log (T ^ 2 + 1 / 4) - 2 * T + Real.arctan (2 * T) - 2 * (T * Real.log 2)) / 4 := by
  set F : ℝ → ℝ := fun x =>
    (x * Real.log (x ^ 2 + 1 / 4) - 2 * x + Real.arctan (2 * x) - 2 * (x * Real.log 2)) / 4 with hF
  have hpt : ∀ x : ℝ, Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2 =
      (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 := by
    intro x
    have h1 : (0 : ℝ) < x ^ 2 + 1 / 4 := by positivity
    have hs : Real.sqrt (x ^ 2 + 1 / 4) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    rw [zc_norm, Real.log_div hs (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt h1.le]
    ring
  have hd : ∀ x : ℝ, 0 < x ^ 2 + 1 / 4 →
      HasDerivAt F ((Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4) x := by
    intro x hx
    rw [hF]
    have hx0 : x ^ 2 + 1 / 4 ≠ 0 := hx.ne'
    have hx1 : (1 : ℝ) + 4 * x ^ 2 ≠ 0 := by positivity
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2 + 1 / 4) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_add ((1 : ℝ) / 4)
      simpa using h
    have h1 : HasDerivAt (fun y : ℝ => y * Real.log (y ^ 2 + 1 / 4))
        (Real.log (x ^ 2 + 1 / 4) + x * (2 * x / (x ^ 2 + 1 / 4))) x := by
      have h := (hasDerivAt_id' x).mul (hsq.log hx0)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have h3 : HasDerivAt (fun y : ℝ => Real.arctan (2 * y)) (1 / (1 + (2 * x) ^ 2) * 2) x :=
      h2y.arctan
    have h4 : HasDerivAt (fun y : ℝ => y * Real.log 2) (Real.log 2) x := by
      have h := (hasDerivAt_id' x).mul_const (Real.log 2)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    have h5 : HasDerivAt (fun y : ℝ => y * Real.log (y ^ 2 + 1 / 4) - 2 * y +
        Real.arctan (2 * y) - 2 * (y * Real.log 2))
        (Real.log (x ^ 2 + 1 / 4) + x * (2 * x / (x ^ 2 + 1 / 4)) - 2 + (1 / (1 + (2 * x) ^ 2) * 2) -
          2 * Real.log 2) x := by
      have h := ((h1.sub h2y).add h3).sub (h4.const_mul 2)
      convert h using 1
      all_goals first | (funext y; simp [Pi.mul_apply]) | (simp) | (ring)
    refine (h5.div_const 4).congr_deriv ?_
    field_simp
    ring
  have hcont : Continuous (fun x : ℝ => (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4) := by
    have h1 : Continuous (fun x : ℝ => Real.log (x ^ 2 + 1 / 4)) :=
      (by fun_prop : Continuous fun x : ℝ => x ^ 2 + 1 / 4).log (fun x => by positivity)
    exact (h1.sub continuous_const).div_const 4
  rw [show (fun x : ℝ => Real.log ‖(1 / 4 + ((x / 2 : ℝ) : ℂ) * I)‖ / 2) =
      fun x => (Real.log (x ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 from funext hpt]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x (by positivity)) (hcont.intervalIntegrable 0 T)]
  rw [hF]
  simp
  try ring

/-- The square of `1/4 + i s/2`, expanded. -/
private lemma zc_sq_complex (s : ℝ) : (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2 =
    ((1 / 16 - s ^ 2 / 4 : ℝ) : ℂ) + ((s / 4 : ℝ) : ℂ) * I := by
  apply Complex.ext <;>
    simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

/-- The real part of the square of `1/4 + i s/2`. -/
private lemma zc_sq_re (s : ℝ) : ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).re = 1 / 16 - s ^ 2 / 4 := by
  rw [zc_sq_complex]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, sub_zero]
  ring

/-- The imaginary part of the square of `1/4 + i s/2`. -/
private lemma zc_sq_im (s : ℝ) : ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).im = s / 4 := by
  rw [zc_sq_complex]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, mul_one, mul_zero, zero_mul, add_zero]
  ring

/-- `u^2 + (1/4 + i s/2)^2` never vanishes for `u > 0`. -/
private lemma zc_quad_ne_zero (u s : ℝ) (hu : 0 < u) :
    ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) ≠ 0 := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

/-- The real part of `1/(u^2 + (1/4 + i s/2)^2)`, in partial fractions: `u > 0`. -/
private lemma zc_quad_re (u s : ℝ) (hu : 0 < u) :
    (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re =
      (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) := by
  have hu2 : ((u : ℂ) ^ 2) = ((u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hw_re : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).re =
      u ^ 2 + 1 / 16 - s ^ 2 / 4 := by
    rw [Complex.add_re, hu2, zc_sq_re, Complex.ofReal_re]
    ring
  have hw_im : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2).im = s / 4 := by
    rw [Complex.add_im, hu2, zc_sq_im, Complex.ofReal_im, zero_add]
  have hone : (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) =
      (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))⁻¹ := by simp
  have hns : Complex.normSq ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (u ^ 2 + 1 / 16 - s ^ 2 / 4) ^ 2 + (s / 4) ^ 2 := by
    rw [Complex.normSq_apply, hw_re, hw_im]
    ring
  set A : ℝ := u ^ 2 + 1 / 16 - s ^ 2 / 4 with hA
  set P : ℝ := (u + s / 2) ^ 2 + 1 / 16 with hP
  set Q : ℝ := (u - s / 2) ^ 2 + 1 / 16 with hQ
  have hPne : P ≠ 0 := by rw [hP]; positivity
  have hQne : Q ≠ 0 := by rw [hQ]; positivity
  have hu0 : u ≠ 0 := hu.ne'
  have hAne : A ^ 2 + (s / 4) ^ 2 ≠ 0 := by
    intro h
    have hfac : A ^ 2 + (s / 4) ^ 2 = P * Q := by rw [hA, hP, hQ]; ring
    rw [hfac] at h
    have hpos : 0 < P * Q := by rw [hP, hQ]; positivity
    linarith
  have hPQ : A ^ 2 + (s / 4) ^ 2 = P * Q := by rw [hA, hP, hQ]; ring
  have hcore : (s + 2 * u) * Q - (s - 2 * u) * P = 4 * u * A := by rw [hA, hP, hQ]; ring
  have hP2 : (s + 2 * u) ^ 2 + 1 / 4 = 4 * P := by rw [hP]; ring
  have hQ2 : (s - 2 * u) ^ 2 + 1 / 4 = 4 * Q := by rw [hQ]; ring
  rw [hone, Complex.inv_re, hw_re, hns, hPQ, hP2, hQ2]
  field_simp
  ring

/-- `u / (e ^ (2 pi u) - 1) ≤ e ^ (-u)`: the Planck factor decays at least like `e ^ (-u)`. -/
private lemma inv_expm1_le_exp_neg (u : ℝ) (hu : 0 < u) :
    u / (Real.exp (2 * Real.pi * u) - 1) ≤ Real.exp (-u) := by
  have hpi := Real.pi_pos
  have hE : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
  have hpos : 0 < Real.exp (2 * Real.pi * u) - 1 := by linarith
  have hsum : Real.exp (2*Real.pi*u) - 1 = (Real.exp (Real.pi*u) - 1) * (Real.exp (Real.pi*u) + 1) := by
    have hm : Real.exp (2*Real.pi*u) = Real.exp (Real.pi*u) * Real.exp (Real.pi*u) := by
      rw [← Real.exp_add]; ring_nf
    rw [hm]; ring
  have hp1 : Real.pi * u ≤ Real.exp (Real.pi*u) - 1 := by
    have := Real.add_one_le_exp (Real.pi*u); linarith
  have hp2 : 0 < Real.exp (Real.pi*u) := Real.exp_pos _
  have h3 : Real.pi * u * Real.exp (Real.pi*u) ≤ Real.exp (2*Real.pi*u) - 1 := by
    rw [hsum]
    nlinarith [hp1, hp2]
  rw [div_le_iff₀ hpos]
  have he : Real.exp (-u) * Real.exp (Real.pi*u) = Real.exp ((Real.pi-1)*u) := by
    rw [← Real.exp_add]; ring_nf
  have h6 : Real.exp (-u) * (Real.pi * u * Real.exp (Real.pi*u)) =
      Real.pi * u * Real.exp ((Real.pi - 1) * u) := by
    calc Real.exp (-u) * (Real.pi * u * Real.exp (Real.pi*u))
        = Real.pi * u * (Real.exp (-u) * Real.exp (Real.pi*u)) := by ring
      _ = Real.pi * u * Real.exp ((Real.pi-1)*u) := by rw [he]
  have h7 : 1 ≤ Real.exp ((Real.pi-1)*u) := Real.one_le_exp (by nlinarith [Real.pi_gt_three])
  have h9 : u ≤ Real.pi * u * Real.exp ((Real.pi-1)*u) := by
    have h1 : u ≤ Real.pi * u := by
      have := mul_le_mul_of_nonneg_left (le_of_lt Real.pi_gt_three) hu.le
      linarith
    have h2 : Real.pi * u * 1 ≤ Real.pi * u * Real.exp ((Real.pi-1)*u) :=
      mul_le_mul_of_nonneg_left h7 (by positivity)
    linarith
  have h8 : u ≤ Real.exp (-u) * (Real.exp (2*Real.pi*u) - 1) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-u)).le
    rw [h6] at hmul
    linarith
  exact h8

/-- `u^2 + (1/4 + i s/2)^2` has norm at least `1/16`. -/
private lemma zc_quad_norm_ge (u s : ℝ) :
    (1 : ℝ) / 16 ≤ ‖(u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2‖ := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  have h1 : (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4).im = 1 / 4 := by
    simp [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
  have h2 : (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4).im = -1 / 4 := by
    simp [Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
    norm_num
  rw [hfac, norm_mul]
  have hb1 : (1 : ℝ) / 4 ≤ ‖((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4‖ := by
    have := Complex.abs_im_le_norm (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4)
    rw [h1, abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at this
    linarith
  have hb2 : (1 : ℝ) / 4 ≤ ‖((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4‖ := by
    have := Complex.abs_im_le_norm (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4)
    have h3 : |(-1/4 : ℝ)| = 1/4 := by norm_num
    rw [h2, h3] at this
    linarith
  nlinarith [hb1, hb2]

/-- `u^2 + (1/4 + i s/2)^2` never vanishes. -/
private lemma zc_quad_ne_zero' (u s : ℝ) :
    ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) ≠ 0 := by
  have hfac : ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) =
      (((u : ℂ) - ((s / 2 : ℝ) : ℂ)) + I / 4) * (((u : ℂ) + ((s / 2 : ℝ) : ℂ)) - I / 4) := by
    apply Complex.ext <;>
      simp [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im] <;> ring
  rw [hfac]
  refine mul_ne_zero ?_ ?_
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this

/-- The real part of `1/(u^2 + (1/4 + i s/2)^2)` is a continuous function of `(u, s)`. -/
private lemma quad_cont :
    Continuous (fun p : ℝ × ℝ =>
      (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re) := by
  have hz : Continuous (fun p : ℝ × ℝ => ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)) := by
    fun_prop
  exact Complex.continuous_re.comp (continuous_const.div hz (fun p => zc_quad_ne_zero' p.1 p.2))

/-- The Binet integrand of the digamma function is integrable on the half line. -/
private lemma J_integrable (s : ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => (u : ℂ) /
      (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
  have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro u _
    simp only [neg_one_mul]
  have hg : MeasureTheory.Integrable (fun u : ℝ => 16 * Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := hbase.const_mul 16
  refine MeasureTheory.Integrable.mono' hg ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) /
        (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1))) (Set.Ioi (0:ℝ)) := by
      apply ContinuousOn.div
      · exact Complex.continuous_ofReal.continuousOn
      · apply ContinuousOn.mul
        · have hz : Continuous (fun u : ℝ => ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
            fun_prop
          exact hz.continuousOn
        · exact (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
            continuous_const |>.continuousOn
      · intro u hu
        refine mul_ne_zero (zc_quad_ne_zero' u s) ?_
        have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
          have h : 1 < Real.exp (2 * Real.pi * u) :=
            Real.one_lt_exp_iff.mpr (by
              have hu' : (0:ℝ) < u := hu
              positivity)
          linarith
        have h2 : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
            ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
        rw [h2]
        exact_mod_cast ne_of_gt hpos
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0:ℝ) < u := hu
    have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hc := inv_expm1_le_exp_neg u hu'
    have hr : ‖(1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))‖ ≤ 16 := by
      set w : ℂ := (u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2 with hw
      have hw16 : (1:ℝ)/16 ≤ ‖w‖ := by rw [hw]; exact zc_quad_norm_ge u s
      have hone : (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) = w⁻¹ := by
        rw [hw]; simp
      rw [hone, norm_inv, ← one_div, div_le_iff₀ (by positivity : (0:ℝ) < ‖w‖)]
      nlinarith
    have hfac : (u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * u) : ℂ) - 1)) =
        ((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ) *
          (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
      have hE : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
          ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hE]
      push_cast
      field_simp
    rw [hfac, norm_mul]
    have hcl : ‖((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ)‖ =
        u / (Real.exp (2 * Real.pi * u) - 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hu' hpos)]
    rw [hcl]
    calc u / (Real.exp (2 * Real.pi * u) - 1) *
        ‖(1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2))‖ ≤
        Real.exp (-u) * 16 := by
          apply mul_le_mul hc hr (norm_nonneg _) (le_of_lt (Real.exp_pos _))
      _ = 16 * Real.exp (-u) := by ring

/-- The real part of the Binet integral of the digamma function, as an integral of real parts. -/
private lemma J_re (s : ℝ) :
    (∫ u in Set.Ioi (0 : ℝ), ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re := by
  have hri := integral_re (𝕜 := ℂ) (J_integrable s)
  simp only [RCLike.re_eq_complex_re] at hri
  rw [← hri]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
  have hE : ((Real.exp (2 * Real.pi * u) : ℂ) - 1) =
      ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hE]
  have hsplit : (u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * u) - 1 : ℝ) : ℂ)) =
      ((u / (Real.exp (2 * Real.pi * u) - 1) : ℝ) : ℂ) *
        (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)) := by
    have hpos : (0:ℝ) < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by
        have hu' : (0:ℝ) < u := hu
        positivity)
      linarith
    push_cast
    field_simp
  rw [hsplit, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- The Binet integrand is integrable on the product of the vertical line and the line of
integration. -/
private lemma quad_integrable (T : ℝ) :
    MeasureTheory.Integrable (Function.uncurry fun u s =>
      (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re)
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) T))) := by
  rw [MeasureTheory.Measure.prod_restrict]
  have hbase : MeasureTheory.Integrable (fun u : ℝ => Real.exp (-u))
      (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
    refine h.congr_fun ?_ measurableSet_Ioi
    intro u _
    simp only [neg_one_mul]
  have hconst : MeasureTheory.Integrable (fun _ : ℝ => (16:ℝ))
      (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) :=
    MeasureTheory.integrableOn_const (s := Set.Ioc (0:ℝ) T) (C := (16:ℝ)) (by simp) (by simp)
  have hmul := hbase.mul_prod hconst
  rw [MeasureTheory.Measure.prod_restrict] at hmul
  refine MeasureTheory.Integrable.mono' hmul ?_ ?_
  · have hcont1 : ContinuousOn (fun p : ℝ × ℝ => p.1 / (Real.exp (2 * Real.pi * p.1) - 1))
        (Set.Ioi (0:ℝ) ×ˢ Set.Ioc (0:ℝ) T) := by
      apply ContinuousOn.div
      · exact continuous_fst.continuousOn
      · exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).sub
          continuous_const |>.continuousOn
      · intro p hp
        have hp1 : 0 < p.1 := hp.1
        have h : 1 < Real.exp (2 * Real.pi * p.1) :=
          Real.one_lt_exp_iff.mpr (by positivity)
        have h2 : 0 < Real.exp (2 * Real.pi * p.1) - 1 := by linarith
        exact ne_of_gt h2
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ =>
        (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re)
        (Set.Ioi (0:ℝ) ×ˢ Set.Ioc (0:ℝ) T) :=
      quad_cont.comp_continuousOn continuousOn_id
    have hcont := hcont1.mul hcont2
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioc)
  · filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)]
      with p hp
    obtain ⟨hu1, hu2⟩ := hp
    have hu1' : (0:ℝ) < p.1 := hu1
    have hpos1 : (0:ℝ) < 2 * Real.pi * p.1 := by positivity
    have hexp : 0 < Real.exp (2 * Real.pi * p.1) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * p.1) := Real.one_lt_exp_iff.mpr hpos1
      linarith
    have hc0 : 0 ≤ p.1 / (Real.exp (2 * Real.pi * p.1) - 1) :=
      div_nonneg (le_of_lt hu1') (le_of_lt hexp)
    have hc : p.1 / (Real.exp (2 * Real.pi * p.1) - 1) ≤ Real.exp (-p.1) :=
      inv_expm1_le_exp_neg p.1 hu1'
    have hr : |(1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re| ≤ 16 := by
      set w : ℂ := (p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2 with hw
      have hw16 : (1:ℝ)/16 ≤ ‖w‖ := by rw [hw]; exact zc_quad_norm_ge p.1 p.2
      have hone : (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)) = w⁻¹ := by
        rw [hw]; simp
      calc |(1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re|
          = |(w⁻¹).re| := by rw [hone]
        _ ≤ ‖w⁻¹‖ := Complex.abs_re_le_norm _
        _ = 1 / ‖w‖ := by rw [norm_inv, one_div]
        _ ≤ 16 := by
            rw [div_le_iff₀ (by positivity : (0:ℝ) < ‖w‖)]
            nlinarith
    show ‖(p.1 / (Real.exp (2 * Real.pi * p.1) - 1)) *
      (1 / ((p.1 : ℂ) ^ 2 + (1 / 4 + ((p.2 / 2 : ℝ) : ℂ) * I) ^ 2)).re‖ ≤
      Real.exp (-p.1) * 16
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    exact mul_le_mul hc hr (abs_nonneg _) (le_of_lt (Real.exp_pos _))

/-- The integral over the vertical line of `1/(u^2 + (1/4 + i s/2)^2)`, `u > 0`. -/
private lemma zc_integral_quad_re (u T : ℝ) (hu : 0 < u) :
    ∫ s in (0 : ℝ)..T, (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re =
      (1 / (2 * u)) * Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) := by
  set F : ℝ → ℝ := fun y =>
    (1 / (2 * u)) * (Real.log ((y + 2 * u) ^ 2 + 1 / 4) - Real.log ((y - 2 * u) ^ 2 + 1 / 4))
    with hF
  have hd : ∀ s : ℝ, HasDerivAt F
      ((1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) s := by
    intro s
    rw [hF]
    have hspos : (0 : ℝ) < (s + 2 * u) ^ 2 + 1 / 4 := by positivity
    have hsneg : (0 : ℝ) < (s - 2 * u) ^ 2 + 1 / 4 := by positivity
    have h1 : HasDerivAt (fun y : ℝ => (y + 2 * u) ^ 2 + 1 / 4) (2 * (s + 2 * u)) s := by
      have h := (((hasDerivAt_id' s).add_const (2 * u)).pow 2).const_add (1 / 4)
      convert h using 1
      all_goals first | (funext y; simp only [Pi.pow_apply]; ring) | (ring)
    have h2 : HasDerivAt (fun y : ℝ => (y - 2 * u) ^ 2 + 1 / 4) (2 * (s - 2 * u)) s := by
      have h := (((hasDerivAt_id' s).sub_const (2 * u)).pow 2).const_add (1 / 4)
      convert h using 1
      all_goals first | (funext y; simp only [Pi.pow_apply]; ring) | (ring)
    have h3 : HasDerivAt (fun y : ℝ => Real.log ((y + 2 * u) ^ 2 + 1 / 4))
        (2 * (s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4)) s := h1.log hspos.ne'
    have h4 : HasDerivAt (fun y : ℝ => Real.log ((y - 2 * u) ^ 2 + 1 / 4))
        (2 * (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) s := h2.log hsneg.ne'
    have h5 : HasDerivAt (fun y : ℝ => Real.log ((y + 2 * u) ^ 2 + 1 / 4) -
        Real.log ((y - 2 * u) ^ 2 + 1 / 4))
        (2 * (s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
          2 * (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4)) s := h3.sub h4
    have h6 := h5.const_mul (1 / (2 * u))
    refine h6.congr_deriv ?_
    have hu0 : u ≠ 0 := hu.ne'
    have hP : (s + 2 * u) ^ 2 + 1 / 4 ≠ 0 := hspos.ne'
    have hQ : (s - 2 * u) ^ 2 + 1 / 4 ≠ 0 := hsneg.ne'
    field_simp
    try ring
  have hcont : Continuous (fun s : ℝ => (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
      (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) := by
    have hP : ∀ s : ℝ, (s + 2 * u) ^ 2 + 1 / 4 ≠ 0 := fun s => by positivity
    have hQ : ∀ s : ℝ, (s - 2 * u) ^ 2 + 1 / 4 ≠ 0 := fun s => by positivity
    fun_prop (disch := positivity)
  rw [intervalIntegral.integral_congr (g := fun s => (1 / u) * ((s + 2 * u) / ((s + 2 * u) ^ 2 + 1 / 4) -
        (s - 2 * u) / ((s - 2 * u) ^ 2 + 1 / 4))) (fun s _ => zc_quad_re u s hu)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hcont.intervalIntegrable 0 T)]
  have h0 : ((0 : ℝ) + 2 * u) ^ 2 + 1 / 4 = ((0 : ℝ) - 2 * u) ^ 2 + 1 / 4 := by ring
  have hpos : (0 : ℝ) < (T - 2 * u) ^ 2 + 1 / 4 := by positivity
  rw [hF]
  simp only [h0, sub_self, mul_zero]
  rw [← Real.log_div (by positivity : (0:ℝ) < (T + 2 * u) ^ 2 + 1 / 4).ne' hpos.ne']
  ring

/-- Binet's second formula for the digamma function, differentiated form, on the vertical line:
the real part of `digamma (1/4 + i s/2)`, half of it, is the real part of the logarithm minus
a quarter of the real part of the reciprocal minus the Binet integral. -/
private lemma binet_pointwise (s : ℝ) (hs : 0 < s) :
    (logDeriv Complex.Gamma (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re / 2 =
      Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2 -
        (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re -
        (∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re := by
  set z : ℂ := 1 / 4 + ((s / 2 : ℝ) : ℂ) * I with hz
  have hzre : 0 < z.re := by rw [hz]; exact zc_re_pos s
  have hbin := Prep1122BinetSplit.binet_formula z hzre
  have hre : (digamma z).re = (Complex.log z).re - (1 / (2 * z)).re -
      2 * (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re := by
    rw [hbin]
    simp [Complex.sub_re, Complex.mul_re]
  have h2 : (1 / (2 * z)).re = (1 / 2) * (1 / z).re := by
    have hone : (1 / (2 * z) : ℂ) = (1 / 2) * (1 / z) := by field_simp; try ring
    rw [hone, Complex.mul_re]
    norm_num
  have hlog : (Complex.log z).re = Real.log ‖z‖ := Complex.log_re z
  have hdg : digamma z = logDeriv Complex.Gamma z := by rw [Complex.digamma_def]
  rw [hz] at hdg ⊢
  rw [hdg, hlog] at hre
  rw [hre, h2]
  ring

/-- Fubini for the Binet integral: integrating `Re 1/(u^2 + z_s^2)` in `s` first. -/
private lemma quad_swap (T : ℝ) (hT : 0 ≤ T) :
    ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
  set F : ℝ → ℝ → ℝ := fun u s => (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re with hF
  have hInt : MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) T))) := by
    rw [hF]
    exact quad_integrable T
  have hswap := MeasureTheory.integral_integral_swap (μ := MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))
    (ν := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) (f := F) hInt
  have hL : ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ s, (∫ u, F u s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))))
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := by
    rw [intervalIntegral.integral_of_le hT]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    exact J_re s
  have hinner : ∀ u, u ∈ Set.Ioi (0:ℝ) → ∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T))
      = (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
    intro u hu
    have hq := zc_integral_quad_re u T hu
    have hstep : (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
        = (u / (Real.exp (2 * Real.pi * u) - 1)) *
            ∫ s in (0:ℝ)..T, (1 / ((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2)).re := by
      rw [intervalIntegral.integral_of_le hT, ← MeasureTheory.integral_const_mul]
    rw [hstep, hq]
    ring
  have hR : ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
        (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u))
      = ∫ u, (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
          ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact (hinner u hu).symm
  calc ∫ s in (0 : ℝ)..T, (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re
      = ∫ s, (∫ u, F u s ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))))
          ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := hL
    _ = ∫ u, (∫ s, F u s ∂(MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)))
          ∂(MeasureTheory.volume.restrict (Set.Ioi (0:ℝ))) := hswap.symm
    _ = ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := hR.symm

/-- The difference between `rsTheta` and its Stirling main term: the exact identity behind the
limit, with the Binet integral on the right. -/
private lemma theta_diff_eq (T : ℝ) (hT : 0 < T) :
    rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) =
      T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) - (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
        ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
  have hpi := Real.pi_pos
  have hcongr : ∫ s in (0:ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re / 2
      = ∫ s in (0:ℝ)..T, (Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2 -
          (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re -
          (∫ u in Set.Ioi (0 : ℝ),
            ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
              ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with s hs
    have hs1 : (0:ℝ) < s := by
      have h' := hs.1
      rw [min_eq_left hT.le] at h'
      exact h'
    exact binet_pointwise s hs1
  have hcont1 : Continuous (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2) := by
    have h1 : Continuous (fun s : ℝ => Real.log (s ^ 2 + 1 / 4)) :=
      (by fun_prop : Continuous fun s : ℝ => s ^ 2 + 1 / 4).log (fun s => by positivity)
    have h2 : (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2) =
        fun s => (Real.log (s ^ 2 + 1 / 4) - 2 * Real.log 2) / 4 := by
      funext s
      have hs : (0:ℝ) < s ^ 2 + 1 / 4 := by positivity
      rw [zc_norm, Real.log_div (Real.sqrt_pos.2 hs).ne' (by norm_num : (2:ℝ) ≠ 0),
        Real.log_sqrt hs.le]
      ring
    rw [h2]
    exact (h1.sub continuous_const).div_const 4
  have hcont2 : Continuous (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) := by
    have h2 : (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) =
        fun s => (1/4) * (4 / (1 + 4 * s ^ 2)) := by
      funext s
      rw [zc_inv_re]
    rw [h2]
    exact continuous_const.mul (continuous_const.div (by fun_prop) (fun s => by positivity))
  have hInt3 : IntervalIntegrable
      (fun s : ℝ => (∫ u in Set.Ioi (0 : ℝ),
        ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re) MeasureTheory.volume 0 T := by
    have h := MeasureTheory.Integrable.integral_prod_right (quad_integrable T)
    have h2 : MeasureTheory.Integrable
        (fun s : ℝ => (∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) / (((u : ℂ) ^ 2 + (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * u) : ℂ) - 1)))).re)
        (MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) T)) := by
      refine h.congr ?_
      filter_upwards with s
      simp only [Function.uncurry_apply_pair]
      exact (J_re s).symm
    constructor
    · exact h2
    · rw [show Set.Ioc T (0:ℝ) = ∅ from Set.Ioc_eq_empty (by linarith)]
      exact MeasureTheory.integrableOn_empty
  have hA : IntervalIntegrable (fun s : ℝ => Real.log ‖(1 / 4 + ((s / 2 : ℝ) : ℂ) * I)‖ / 2)
      MeasureTheory.volume 0 T := hcont1.intervalIntegrable 0 T
  have hB : IntervalIntegrable
      (fun s : ℝ => (1 / 4) * (1 / (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).re) MeasureTheory.volume 0 T :=
    hcont2.intervalIntegrable 0 T
  rw [rsTheta, hcongr,
    intervalIntegral.integral_sub (hA.sub hB) hInt3,
    intervalIntegral.integral_sub hA hB,
    integral_zc_log T, intervalIntegral.integral_const_mul, integral_zc_inv_re T,
    quad_swap T hT.le]
  set JI : ℝ := ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) with hJI
  have hlog1 : Real.log (T / (2 * Real.pi)) = Real.log T - Real.log (2 * Real.pi) :=
    Real.log_div hT.ne' (by positivity)
  have hlog2 : Real.log (T ^ 2 + 1 / 4) = 2 * Real.log T + Real.log (1 + 1 / (4 * T ^ 2)) := by
    have h1 : T ^ 2 + 1 / 4 = T ^ 2 * (1 + 1 / (4 * T ^ 2)) := by
      field_simp
      try ring
    rw [h1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hlog3 : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul (by norm_num) hpi.ne'
  rw [hlog1, hlog2, hlog3]
  ring

/-- The Binet integral of the Stirling error tends to zero. -/
private lemma MI_tendsto :
    Tendsto (fun T : ℝ => ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)))
      atTop (𝓝 0) := by
  have hpi := Real.pi_pos
  set f : ℝ → ℝ → ℝ := fun T u => (u / (Real.exp (2 * Real.pi * u) - 1)) *
      (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) with hf
  have hform : ∀ (T u : ℝ), 0 < u → f T u =
      (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
        Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) := by
    intro T u hu
    have hE : Real.exp (2 * Real.pi * u) - 1 ≠ 0 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    rw [hf]
    simp only
    field_simp
  have hrpos : ∀ (T u : ℝ), 0 < u → 0 < ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) := by
    intro T u hu
    apply div_pos (by positivity) (by positivity)
  have hratio1 : ∀ (T u : ℝ), 0 < T → 0 < u →
      1 ≤ ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) := by
    intro T u hT hu
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (T - 2 * u), mul_pos hT hu]
  -- region one: u ≤ T/4
  have hb1 : ∀ (T : ℝ), 0 < T → ∀ u, 0 < u → u ≤ T / 4 → f T u ≤ (16 / T) * Real.exp (-u) := by
    intro T hT u hu hu4
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hden2 : (T / 2) ^ 2 ≤ (T - 2 * u) ^ 2 := by nlinarith
    have hx0 : 0 ≤ 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by positivity
    have hsq : T ^ 2 ≤ 4 * (T - 2 * u) ^ 2 + 1 := by nlinarith [sq_nonneg (T - 2 * u)]
    have hkey : Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) ≤
        8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by
      have hone : ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) =
          1 + 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) := by
        field_simp
        ring
      rw [hone]
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < 1 + 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4))
      linarith
    have hb : 8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4) ≤ 32 * u / T := by
      rw [div_le_div_iff₀ (by positivity) hT]
      nlinarith [hsq, mul_pos hT hu]
    have hstep : f T u ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) := by
      rw [hform T u hu]
      have h1 : (0:ℝ) < 1 / (2 * (Real.exp (2 * Real.pi * u) - 1)) := by positivity
      calc (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
            Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
          ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (8 * T * u / ((T - 2 * u) ^ 2 + 1 / 4)) := by
            exact mul_le_mul_of_nonneg_left hkey h1.le
        _ ≤ (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) := by
            exact mul_le_mul_of_nonneg_left hb h1.le
    have hbound : (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) ≤
        (16 / T) * Real.exp (-u) := by
      have hc : u / (Real.exp (2 * Real.pi * u) - 1) ≤ Real.exp (-u) := inv_expm1_le_exp_neg u hu
      have hc0 : 0 ≤ u / (Real.exp (2 * Real.pi * u) - 1) := div_nonneg hu.le hE.le
      have hkey2 : (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) * (32 * u / T) =
          (16 / T) * (u / (Real.exp (2 * Real.pi * u) - 1)) := by
        field_simp
        ring
      rw [hkey2]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  -- region two: u > T/4
  have hb2 : ∀ (T : ℝ), 4 ≤ T → ∀ u, T / 4 < u → f T u ≤ 145 * Real.exp (-Real.pi * u) := by
    intro T hT u hu
    have hu1 : 1 < u := by linarith
    have hu0 : 0 < u := by linarith
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    -- ratio ≤ 145 u^2
    have hratio : ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) ≤ 145 * u ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : T + 2 * u ≤ 6 * u := by linarith
      have h3 : (T + 2 * u) ^ 2 ≤ 36 * u ^ 2 := by nlinarith [h1, hu0]
      have hu2 : 1 < u ^ 2 := by nlinarith [hu1, hu0]
      have hA : 36 * u ^ 2 + 1 / 4 ≤ 145 * u ^ 2 * ((T - 2 * u) ^ 2 + 1 / 4) := by
        have hB : (1:ℝ) / 4 ≤ (T - 2 * u) ^ 2 + 1 / 4 := by nlinarith [sq_nonneg (T - 2 * u)]
        have hC : 145 * u ^ 2 * (1 / 4) ≤ 145 * u ^ 2 * ((T - 2 * u) ^ 2 + 1 / 4) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        have hD : 36 * u ^ 2 + 1 / 4 ≤ 145 * u ^ 2 * (1 / 4) := by nlinarith [hu2]
        linarith
      linarith
    have hlog : Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) ≤ 145 * u ^ 2 := by
      have hpos := hrpos T u hu0
      calc Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
          ≤ ((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4) - 1 :=
            Real.log_le_sub_one_of_pos hpos
        _ ≤ 145 * u ^ 2 := by linarith
    have hpl : 1 / (2 * (Real.exp (2 * Real.pi * u) - 1)) ≤ Real.exp (-2 * Real.pi * u) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 2 ≤ Real.exp (2 * Real.pi * u) := by
        have : Real.exp (Real.pi * u) ≥ 2 := by
          calc (2:ℝ) ≤ Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
            _ ≤ Real.exp (Real.pi * u) := Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu1])
        have hsq : Real.exp (2 * Real.pi * u) = Real.exp (Real.pi * u) * Real.exp (Real.pi * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq]; nlinarith [Real.exp_pos (Real.pi * u)]
      have he : Real.exp (-2 * Real.pi * u) * Real.exp (2 * Real.pi * u) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-2 * Real.pi * u)]
    have hfin : Real.exp (-2 * Real.pi * u) * (145 * u ^ 2) ≤ 145 * Real.exp (-Real.pi * u) := by
      have hu2 : u ^ 2 ≤ Real.exp (Real.pi * u) := by
        have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : u ^ 2 ≤ Real.exp u * Real.exp u := by nlinarith [Real.exp_pos u]
        have h3 : Real.exp u * Real.exp u = Real.exp (2 * u) := by rw [← Real.exp_add]; ring_nf
        have h4 : Real.exp (2 * u) ≤ Real.exp (Real.pi * u) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three, hu0])
        linarith
      have he : Real.exp (-2 * Real.pi * u) * Real.exp (Real.pi * u) = Real.exp (-Real.pi * u) := by
        rw [← Real.exp_add]; ring_nf
      calc Real.exp (-2 * Real.pi * u) * (145 * u ^ 2)
          = 145 * (Real.exp (-2 * Real.pi * u) * u ^ 2) := by ring
        _ ≤ 145 * (Real.exp (-2 * Real.pi * u) * Real.exp (Real.pi * u)) := by
            have := Real.exp_pos (-2 * Real.pi * u)
            nlinarith
        _ = 145 * Real.exp (-Real.pi * u) := by rw [he]
    rw [hform T u hu0]
    have h1 : (0:ℝ) < Real.exp (-2 * Real.pi * u) := Real.exp_pos _
    have hlg0 : 0 ≤ Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) :=
      Real.log_nonneg (hratio1 T u (by linarith) hu0)
    calc (1 / (2 * (Real.exp (2 * Real.pi * u) - 1))) *
          Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4))
        ≤ Real.exp (-2 * Real.pi * u) * (145 * u ^ 2) :=
          mul_le_mul hpl hlog hlg0 h1.le
      _ ≤ 145 * Real.exp (-Real.pi * u) := hfin
  -- integrability of the two pieces
  have hInt1 : ∀ T : ℝ, 0 < T → MeasureTheory.IntegrableOn (f T) (Set.Ioc (0:ℝ) (T/4)) := by
    intro T hT
    have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
      refine h.mono_set Set.Ioc_subset_Ioi_self |>.congr_fun ?_ measurableSet_Ioc
      intro u _
      simp only [neg_one_mul]
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) :=
      MeasureTheory.Integrable.const_mul hbase (16 / T)
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · apply Measurable.aestronglyMeasurable
      rw [hf]
      measurability
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      have h := hb1 T hT u hu0 hu.2
      have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
        have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      have h0 : 0 ≤ f T u := by
        rw [hform T u hu0]
        exact mul_nonneg (by positivity) (Real.log_nonneg (hratio1 T u hT hu0))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h
  have hInt2 : ∀ T : ℝ, 4 ≤ T → MeasureTheory.IntegrableOn (f T) (Set.Ioi (T/4)) := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hdom : MeasureTheory.IntegrableOn (fun u : ℝ => 145 * Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)
      have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only
        try ring_nf
      exact MeasureTheory.Integrable.const_mul h1 145
    refine MeasureTheory.Integrable.mono' hdom ?_ ?_
    · apply Measurable.aestronglyMeasurable
      rw [hf]
      measurability
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu4 : T / 4 < u := hu
      have hu0 : 0 < u := by linarith
      have h := hb2 T hT u hu4
      have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
        have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
        linarith
      have h0 : 0 ≤ f T u := by
        rw [hform T u hu0]
        exact mul_nonneg (by positivity) (Real.log_nonneg (hratio1 T u hT0 hu0))
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h
  -- the squeeze
  have hmain : ∀ T : ℝ, 4 ≤ T → (∫ u in Set.Ioi (0:ℝ), f T u) ≤
      16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi := by
    intro T hT
    have hT0 : 0 < T := by linarith
    have hdisj : Disjoint (Set.Ioc (0:ℝ) (T/4)) (Set.Ioi (T/4)) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact absurd hx.2 (not_le.mpr hx')
    have hunion : Set.Ioi (0:ℝ) = Set.Ioc (0:ℝ) (T/4) ∪ Set.Ioi (T/4) := by
      ext x
      constructor
      · intro hx
        have hx' : (0:ℝ) < x := hx
        by_cases h : x ≤ T/4
        · exact Set.mem_union_left _ (Set.mem_Ioc.mpr ⟨hx', h⟩)
        · exact Set.mem_union_right _ (Set.mem_Ioi.mpr (by linarith))
      · intro hx
        rw [Set.mem_union] at hx
        rcases hx with h | h
        · exact Set.mem_Ioi.mpr (Set.mem_Ioc.mp h).1
        · exact Set.mem_Ioi.mpr (by have := Set.mem_Ioi.mp h; linarith)
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi (hInt1 T hT0) (hInt2 T hT)]
    have hI1 : ∫ u in Set.Ioc (0:ℝ) (T/4), f T u ≤ ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u) := by
      have hdom1 : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
        have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioc (0:ℝ) (T/4)) := by
          have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
          refine MeasureTheory.IntegrableOn.congr_fun (h.mono_set Set.Ioc_subset_Ioi_self) ?_ measurableSet_Ioc
          intro u _
          simp only [neg_one_mul]
        exact MeasureTheory.Integrable.const_mul hbase (16 / T)
      apply MeasureTheory.integral_mono_ae
        (μ := MeasureTheory.volume.restrict (Set.Ioc (0:ℝ) (T/4)))
      · exact hInt1 T hT0
      · exact hdom1
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
        exact hb1 T hT0 u hu.1 hu.2
    have hdom1' : MeasureTheory.IntegrableOn (fun u : ℝ => (16 / T) * Real.exp (-u)) (Set.Ioi (0:ℝ)) := by
      have hbase : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-u)) (Set.Ioi (0:ℝ)) := by
        have h := integrableOn_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only [neg_one_mul]
      exact MeasureTheory.Integrable.const_mul hbase (16 / T)
    have hdom2 : MeasureTheory.IntegrableOn (fun u : ℝ => 145 * Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
      have h := integrableOn_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)
      have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-Real.pi * u)) (Set.Ioi (T/4)) := by
        refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
        intro u _
        simp only
        try ring_nf
      exact MeasureTheory.Integrable.const_mul h1 145
    have hI2 : ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u) ≤ 16 / T := by
      have hexp : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u) = 1 := by
        have h := integral_exp_mul_Ioi (a := -1) (by norm_num : (-1:ℝ) < 0) (0:ℝ)
        simpa using h
      have hfull : ∫ u in Set.Ioi (0:ℝ), (16 / T) * Real.exp (-u) = 16 / T := by
        rw [MeasureTheory.integral_const_mul, hexp, mul_one]
      calc ∫ u in Set.Ioc (0:ℝ) (T/4), (16 / T) * Real.exp (-u)
          ≤ ∫ u in Set.Ioi (0:ℝ), (16 / T) * Real.exp (-u) := by
            apply MeasureTheory.setIntegral_mono_set hdom1' ?_ ?_
            · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u _
              positivity
            · filter_upwards with x hx
              exact Set.Ioc_subset_Ioi_self hx
        _ = 16 / T := hfull
    have hI3 : ∫ u in Set.Ioi (T/4), f T u ≤ ∫ u in Set.Ioi (T/4), 145 * Real.exp (-Real.pi * u) := by
      apply MeasureTheory.integral_mono_ae (μ := MeasureTheory.volume.restrict (Set.Ioi (T/4)))
      · exact hInt2 T hT
      · exact hdom2
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
        exact hb2 T hT u hu
    have hI4 : ∫ u in Set.Ioi (T/4), 145 * Real.exp (-Real.pi * u) =
        145 * Real.exp (-Real.pi * (T/4)) / Real.pi := by
      rw [MeasureTheory.integral_const_mul,
        integral_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (T/4)]
      field_simp
      try ring
    linarith
  -- conclude
  have hlim : Tendsto (fun T : ℝ => 16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => 16 / T) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (16:ℝ))).div_atTop tendsto_id
      simpa using this
    have h2 : Tendsto (fun T : ℝ => 145 * Real.exp (-Real.pi * (T/4)) / Real.pi) atTop (𝓝 0) := by
      have hlin : Tendsto (fun T : ℝ => (-Real.pi / 4) * T) atTop atBot := by
        rw [tendsto_atBot]
        intro b
        filter_upwards [eventually_ge_atTop (4 * (-b) / Real.pi)] with T hT
        have hb : -Real.pi / 4 * (4 * (-b) / Real.pi) = b := by
          field_simp
          try ring
        nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hT (le_of_lt (by linarith : (0:ℝ) < Real.pi/4))]
      have h3 : Tendsto (fun T : ℝ => Real.exp (-Real.pi * (T/4))) atTop (𝓝 0) := by
        have hcomp := Real.tendsto_exp_atBot.comp hlin
        refine hcomp.congr' (Eventually.of_forall fun T => ?_)
        simp only [Function.comp_apply]
        rw [show (-Real.pi / 4) * T = -Real.pi * (T / 4) from by ring]
      have h4 := (h3.const_mul (145:ℝ)).div_const Real.pi
      simpa using h4
    simpa using h1.add h2
  refine squeeze_zero' (g := fun T : ℝ => 16 / T + 145 * Real.exp (-Real.pi * (T/4)) / Real.pi)
    ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with T hT
    apply MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    intro u hu
    have hu0 : (0:ℝ) < u := hu
    have hE : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    apply mul_nonneg
    · exact div_nonneg (le_of_lt hu0) (le_of_lt hE)
    · exact div_nonneg (Real.log_nonneg (hratio1 T u (by linarith) hu0)) (by positivity)
  · filter_upwards [eventually_ge_atTop (4:ℝ)] with T hT
    exact hmain T hT

/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 for log Gamma of iT/2 + 1/4, main part:
theta of T minus T/2 log of T over 2 pi + T/2 + pi/8 tends to 0 as T tends to infinity. Class HARD:
Stirling with its constant for complex log Gamma on a vertical line. -/
theorem theta_limit : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hA : Tendsto (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2))) atTop (𝓝 0) := by
    have hg : Tendsto (fun T : ℝ => 1 / (16 * T)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (1 / 16 : ℝ))).div_atTop tendsto_id
      refine h.congr (fun T => ?_)
      show (1 / 16 : ℝ) / T = 1 / (16 * T)
      field_simp
    refine squeeze_zero' ?_ ?_ hg
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      have h1 : (1:ℝ) ≤ 1 + 1 / (4 * T ^ 2) := by
        have h2 : (0:ℝ) < 1 / (4 * T ^ 2) := by positivity
        linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
      have h1 : (0:ℝ) < 1 + 1 / (4 * T ^ 2) := by positivity
      have h2 : Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (4 * T ^ 2) := by
        have h3 := Real.log_le_sub_one_of_pos h1
        linarith
      calc T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) ≤ T / 4 * (1 / (4 * T ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1 / (16 * T) := by
            field_simp
            ring
  have hB : Tendsto (fun T : ℝ => -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2) tendsto_id
    have harct : Tendsto (fun T : ℝ => Real.arctan (2 * T)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp h2).mono_right nhdsWithin_le_nhds
    have h3 := (harct.const_mul (-(1 / 4))).add_const (Real.pi / 8)
    have hc : -(1 / 4 : ℝ) * (Real.pi / 2) + Real.pi / 8 = 0 := by ring
    rw [hc] at h3
    refine h3.congr (fun T => ?_)
    show -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8 = -(1 / 4) * Real.arctan (2 * T) + Real.pi / 8
    rfl
  have hlim : Tendsto (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) -
      (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
        ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
          (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)))
      atTop (𝓝 0) := by
    have h1 : (fun T : ℝ => T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) -
        (1 / 4) * Real.arctan (2 * T) + Real.pi / 8 -
          ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
            (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u))) =
        fun T : ℝ => (T / 4 * Real.log (1 + 1 / (4 * T ^ 2)) +
          (-(1 / 4) * Real.arctan (2 * T) + Real.pi / 8)) -
          ∫ u in Set.Ioi (0 : ℝ), (u / (Real.exp (2 * Real.pi * u) - 1)) *
            (Real.log (((T + 2 * u) ^ 2 + 1 / 4) / ((T - 2 * u) ^ 2 + 1 / 4)) / (2 * u)) := by
      funext T; ring
    rw [h1]
    simpa using (hA.add hB).sub MI_tendsto
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (theta_diff_eq T hT).symm

/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 differentiated, for digamma at 1/4 + it/2:
the real part is log of t/2 minus 1 over 24 t squared up to 0.01 over t to the 4, t at least 14.
Class MEDIUM: an explicit consequence of the Binet formula `Prep1122BinetSplit.binet_formula`.
mpmath: remainder times t to the 4 is -0.007311 at t = 14, -0.007301 at t = 20. -/
theorem digamma_line {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  sorry

/-- Twin of `BookZeroS1127b.theta_stirling`, PROVED from `theta_limit` and `digamma_line`. -/
theorem theta_stirling_of {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  have hpi := Real.pi_pos
  set g : ℝ → ℝ := fun t => rsTheta t -
    (t / 2 * Real.log (t / (2 * Real.pi)) - t / 2 - Real.pi / 8 + 1 / (48 * t)) with hg
  set g' : ℝ → ℝ := fun t =>
    ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 - Real.log Real.pi / 2) -
      (Real.log (t / (2 * Real.pi)) / 2 - 1 / (48 * t ^ 2)) with hg'
  have hgd : ∀ t, 0 < t → HasDerivAt g (g' t) t := fun t ht =>
    (theta_hasDerivAt t).sub (theta0_hasDerivAt ht)
  have hgb : ∀ t, 14 ≤ t → |g' t| ≤ 0.005 / t ^ 4 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have hd := digamma_line ht
    have hlog : Real.log (t / (2 * Real.pi)) + Real.log Real.pi = Real.log (t / 2) := by
      rw [← Real.log_mul (by positivity) hpi.ne']
      congr 1; field_simp
    have e : g' t = ((logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re -
        Real.log (t / 2) + 1 / (24 * t ^ 2)) / 2 := by
      rw [hg']; simp only
      rw [← hlog]; field_simp; ring
    rw [e, abs_div, abs_two]
    have : 0.01 / t ^ 4 / 2 = 0.005 / t ^ 4 := by ring
    linarith [div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 2)]
  have hglim : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => 1 / (48 * t)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := (1 / 48 : ℝ))).mul tendsto_inv_atTop_zero
      simp only [mul_zero] at this
      refine this.congr' (Eventually.of_forall fun t => ?_)
      field_simp
    have := theta_limit.sub h2
    rw [sub_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [hg]; ring
  have hc3 : Tendsto (fun t : ℝ => 0.002 / t ^ 3) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (0.002 : ℝ))).mul
      ((tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).inv_tendsto_atTop)
    simp only [mul_zero] at this
    refine this.congr' (Eventually.of_forall fun t => ?_)
    simp only [div_eq_mul_inv, Pi.inv_apply]
  have hD : interior (Set.Ici (14 : ℝ)) = Set.Ioi 14 := interior_Ici
  -- the upper function is monotone
  have hmono : MonotoneOn (fun t => g t - 0.002 / t ^ 3) (Set.Ici 14) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => g' t - (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).sub (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).1
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : -(0.005 / t ^ 4) ≥ -(0.006 / t ^ 4) := by
        have : 0 < t ^ 4 := by positivity
        have : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := div_le_div_of_nonneg_right (by norm_num) this.le
        linarith
      rw [e]; linarith
  have hanti : AntitoneOn (fun t => g t + 0.002 / t ^ 3) (Set.Ici 14) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => g' t + (-(3 * 0.002) / t ^ 4))
      (convex_Ici 14) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := by have := Set.mem_Ici.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).continuousAt.continuousWithinAt
    · intro t ht
      rw [hD] at ht
      have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
      exact ((hgd t ht0).add (cube_hasDerivAt ht0 0.002)).hasDerivWithinAt
    · intro t ht
      rw [hD] at ht
      have ht14 : 14 ≤ t := (Set.mem_Ioi.mp ht).le
      have := (abs_le.mp (hgb t ht14)).2
      have e : -(3 * 0.002) / t ^ 4 = -(0.006 / t ^ 4) := by ring
      have e2 : 0.005 / t ^ 4 ≤ 0.006 / t ^ 4 := by
        have : 0 < t ^ 4 := by positivity
        exact div_le_div_of_nonneg_right (by norm_num) this.le
      rw [e]; linarith
  have hup : g T - 0.002 / T ^ 3 ≤ 0 := by
    have hl : Tendsto (fun t => g t - 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.sub hc3
    refine ge_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hmono (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have hlo : 0 ≤ g T + 0.002 / T ^ 3 := by
    have hl : Tendsto (fun t => g t + 0.002 / t ^ 3) atTop (𝓝 0) := by
      simpa using hglim.add hc3
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_ge_atTop T] with X hX
    exact hanti (Set.mem_Ici.mpr hT) (Set.mem_Ici.mpr (hT.trans hX)) hX
  have e : rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
      1 / (48 * T) = g T := by simp only [hg]; ring
  rw [e, abs_le]
  constructor <;> linarith

end LeanLab.HelfgottMajor.BookZeroS1127c
