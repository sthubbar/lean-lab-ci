import LeanLab.RamareSaouter2003.Decomp419a
import LeanLab.HelfgottMajor.RiemannSiegelTheta715
import LeanLab.HelfgottMajor.BookZeroS1127d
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

/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 for log Gamma of iT/2 + 1/4, main part:
theta of T minus T/2 log of T over 2 pi + T/2 + pi/8 tends to 0 as T tends to infinity. Class HARD:
Stirling with its constant for complex log Gamma on a vertical line. -/
theorem theta_limit : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun T : ℝ => (25 / 48) * T⁻¹)
  · filter_upwards [eventually_ge_atTop (1400:ℝ)] with T hT
    have hpos : 0 < T := by linarith
    have hlog : Real.log (T / (2 * Real.pi)) = Real.log (T/2) - Real.log Real.pi := by
      rw [← Real.log_div (by positivity) Real.pi_ne_zero, div_div]
    have hint := intervalIntegral.integral_comp_div
      (fun t : ℝ => (logDeriv Complex.Gamma (1/4 + (t : ℂ)*I)).re)
      (a := 0) (b := T) (by norm_num : (2 : ℝ) ≠ 0)
    simp only [zero_div, smul_eq_mul] at hint
    have h := LeanLab.RamareSaouter2003.Decomp419a.gamma_remainder_bound T hT
    unfold LeanLab.RamareSaouter2003.Decomp359g.gammaRemainder at h
    rw [Real.norm_eq_abs, rsTheta, intervalIntegral.integral_div, hint, hlog]
    simp only [logDeriv_apply] at *
    convert h using 1
    · congr 1
      ring
    · field_simp
  · simpa using (tendsto_const_nhds (x := (25/48:ℝ))).mul tendsto_inv_atTop_zero

/-- LEAF: Helfgott book Part I, page 73, Stirling 3.41 differentiated, for digamma at 1/4 + it/2:
the real part is log of t/2 minus 1 over 24 t squared up to 0.01 over t to the 4, t at least 14.
Class MEDIUM: an explicit consequence of the Binet formula `Prep1122BinetSplit.binet_formula`.
mpmath: remainder times t to the 4 is -0.007311 at t = 14, -0.007301 at t = 20. -/
theorem digamma_line {t : ℝ} (ht : 14 ≤ t) :
    |(logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re - Real.log (t / 2) +
      1 / (24 * t ^ 2)| ≤ 0.01 / t ^ 4 := by
  exact BookZeroS1127d.digamma_line_of ht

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
