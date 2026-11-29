import LeanLab.HelfgottMajor.BookZeroS1127c
import LeanLab.HelfgottMajor.Prep1122BinetSplit
import Mathlib

/-!
# Split of `BookZeroS1127c.theta_limit`, burst-20261129, S1, step theta-limit-split

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, Stirling 3.41 for
log Gamma at 1/4 + iT/2; Titchmarsh, The theory of the Riemann zeta function, section 4.2;
Whittaker and Watson, A course of modern analysis, sections 12.32 and 12.33, Binet's formulas.

Route, with z of t = 1/4 + it/2. Binet's second formula for digamma, PROVED as
`Prep1122BinetSplit.binet_formula`, writes digamma z = log z - 1/(2z) - 2 J z with
J z = integral over tau > 0 of tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)). The integrand of
`rsTheta` is therefore one half the real part of log z - 1/(2z), minus the real part of J z.
* `stirling_main_integral`, L1: the first part integrates, by the fundamental theorem of
  calculus, to Im of (z_T - 1/2) log z_T - z_T, since d/dt of that is the real part of
  log z - 1/(2z) over 2 and its value at t = 0 is real. PROVED.
* `stirling_main_limit`, L2: Im of (z_T - 1/2) log z_T - z_T is T/2 log |z_T| - arg z_T / 4 - T/2,
  and this minus T/2 log(T/2) - T/2 - pi/8 tends to 0, since arg z_T tends to pi/2. PROVED.
* `binet_J_line_limit`, L3, LEAF HARD: the integral from 0 to T of the real part of J along the
  path tends to 0. It is minus Im of Binet's function mu of z_T, Whittaker and Watson 12.32, and
  mu of z tends to 0, Whittaker and Watson 12.33.

`theta_limit_of`, the twin of `BookZeroS1127c.theta_limit`, is PROVED from L1, L2, L3 and
`binet_formula`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_theta_limit
open Complex Filter Topology MeasureTheory Set LeanLab.HelfgottMajor.BookZeroS1127b

/-- The path 1/4 + it/2 has real part 1/4. -/
lemma path_re (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).re = 1 / 4 := by
  simp

/-- The path 1/4 + it/2 has imaginary part t/2. -/
lemma path_im (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).im = t / 2 := by
  simp

/-- The path 1/4 + it/2 has positive real part. -/
lemma path_re_pos (t : ℝ) : 0 < (1 / 4 + ((t / 2 : ℝ) : ℂ) * I).re := by
  rw [path_re]; norm_num

/-- The path 1/4 + it/2 lies in the slit plane. -/
lemma path_mem_slitPlane (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (path_re_pos t))

/-- The path 1/4 + it/2 avoids 0. -/
lemma path_ne_zero (t : ℝ) : (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  intro h
  have := path_re_pos t
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-- The main part of the Binet split of the integrand of `rsTheta` is continuous. -/
lemma cont_g : Continuous (fun t : ℝ =>
    (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) := by
  have hp : Continuous (fun t : ℝ => (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) := by fun_prop
  have hne : ∀ t : ℝ, (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) ≠ 0 :=
    fun t => mul_ne_zero two_ne_zero (path_ne_zero t)
  have h1 : Continuous (fun t : ℝ => Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) :=
    hp.clog path_mem_slitPlane
  have h2 : Continuous (fun t : ℝ => 1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))) :=
    continuous_const.div (continuous_const.mul hp) hne
  exact (Complex.continuous_re.comp (h1.sub h2)).div_const 2

/-- L1, the fundamental theorem of calculus step: the integral from 0 to T of one half the real
part of log z - 1/(2z), z = 1/4 + it/2, is Im of (z_T - 1/2) log z_T - z_T. PROVED. -/
theorem stirling_main_integral (T : ℝ) :
    ∫ t in (0 : ℝ)..T, (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 =
    ((1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2) * Complex.log (1 / 4 + ((T / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)).im := by
  have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ((1 / 4 + ((s / 2 : ℝ) : ℂ) * I - 1 / 2) *
      Complex.log (1 / 4 + ((s / 2 : ℝ) : ℂ) * I) - (1 / 4 + ((s / 2 : ℝ) : ℂ) * I)).im)
      ((Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) t := by
    intro t
    have hz : HasDerivAt (fun s : ℝ => (1 / 4 + ((s / 2 : ℝ) : ℂ) * I))
        (((1 / 2 : ℝ) : ℂ) * I) t := by
      have h0 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id t).div_const 2
      exact (h0.ofReal_comp.mul_const I).const_add (1 / 4 : ℂ)
    have hG : HasDerivAt (fun u : ℂ => (u - 1 / 2) * Complex.log u - u)
        (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
          1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))) (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) := by
      have h := (((hasDerivAt_id (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).sub_const (1 / 2)).mul
        (Complex.hasDerivAt_log (path_mem_slitPlane t))).sub
        (hasDerivAt_id (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))
      refine h.congr_deriv ?_
      have hw0 := path_ne_zero t
      generalize (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) = w at hw0 ⊢
      simp only [id]
      field_simp
      ring
    have hc := hG.comp t hz
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
    refine him.congr_deriv ?_
    generalize Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) = A
    simp [Complex.mul_im]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    (cont_g.intervalIntegrable 0 T)]
  have h0 : ((1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I - 1 / 2) *
      Complex.log (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I)).im = 0 := by
    have e : (1 / 4 + (((0 : ℝ) / 2 : ℝ) : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ← Complex.ofReal_log (by norm_num)]
    have e2 : (((1 / 4 : ℝ) : ℂ) - 1 / 2) * ((Real.log (1 / 4) : ℝ) : ℂ) - ((1 / 4 : ℝ) : ℂ) =
        (((1 / 4 - 1 / 2) * Real.log (1 / 4) - 1 / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [e2, Complex.ofReal_im]
  rw [h0, sub_zero]

/-- L2, the explicit limit: Im of (z_T - 1/2) log z_T - z_T, z_T = 1/4 + iT/2, minus
T/2 log(T/2) - T/2 - pi/8 tends to 0. It equals T/2 times log |z_T| - log(T/2), between 0 and
1/(16 T), minus one quarter of arg z_T - pi/2, and arg z_T = arcsin of T/2 over |z_T| tends to
pi/2. PROVED. -/
theorem stirling_main_limit : Tendsto (fun T : ℝ =>
    ((1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2) * Complex.log (1 / 4 + ((T / 2 : ℝ) : ℂ) * I) -
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)).im -
    (T / 2 * Real.log (T / 2) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  -- the norm of the path point
  have hn2 : ∀ T : ℝ, ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ^ 2 = 1 / 16 + T ^ 2 / 4 := by
    intro T
    rw [Complex.sq_norm, Complex.normSq_apply, path_re, path_im]
    ring
  have hlow : ∀ T : ℝ, 0 ≤ T → T / 2 ≤ ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by
    intro T hT
    have := Complex.abs_im_le_norm (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)
    rwa [path_im, abs_of_nonneg (by linarith)] at this
  have hup : ∀ T : ℝ, 0 < T →
      ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 ≤ 1 / (16 * T) := by
    intro T hT
    have h2 := hn2 T
    have hl := hlow T hT.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl)]
  -- the log part
  have hA : Tendsto (fun T : ℝ =>
      T / 2 * (Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2))) atTop (𝓝 0) := by
    have h16 : Tendsto (fun T : ℝ => 1 / (16 * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h16 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have : Real.log (T / 2) ≤ Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ :=
        Real.log_le_log (by positivity) hl
      have : 0 ≤ T / 2 := by positivity
      nlinarith
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      have hd : Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2) ≤
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1 := by
        rw [← Real.log_div hnpos.ne' hT2.ne']
        exact Real.log_le_sub_one_of_pos (div_pos hnpos hT2)
      have e : T / 2 * (‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1) =
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 := by
        field_simp
      calc T / 2 * (Real.log ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - Real.log (T / 2))
          ≤ T / 2 * (‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ / (T / 2) - 1) :=
            mul_le_mul_of_nonneg_left hd hT2.le
        _ = ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ - T / 2 := e
        _ ≤ 1 / (16 * T) := hup T hT
  -- the argument part
  have hq : Tendsto (fun T : ℝ =>
      (1 / 4 + ((T / 2 : ℝ) : ℂ) * I).im / ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖) atTop (𝓝 1) := by
    have hlo : Tendsto (fun T : ℝ => 1 - 1 / (2 * T)) atTop (𝓝 1) := by
      have := tendsto_const_nhds (x := (1 : ℝ)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      have hu : ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≤ T / 2 + 1 / 4 := by
        have h2 := hn2 T
        nlinarith
      rw [path_im, le_div_iff₀ hnpos]
      have : 1 / (2 * T) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ ≥ 1 / (2 * T) * (T / 2) := by
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      have e1 : 1 / (2 * T) * (T / 2) = 1 / 4 := by field_simp; ring
      have e2 : (1 - 1 / (2 * T)) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ =
          ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ -
            1 / (2 * T) * ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := by ring
      rw [e2]
      linarith
    · filter_upwards [eventually_gt_atTop 0] with T hT
      have hl := hlow T hT.le
      have hT2 : 0 < T / 2 := by positivity
      have hnpos : 0 < ‖(1 / 4 + ((T / 2 : ℝ) : ℂ) * I)‖ := lt_of_lt_of_le hT2 hl
      rw [div_le_one hnpos]
      exact (Complex.abs_im_le_norm _).trans' (le_abs_self _)
  have hB : Tendsto (fun T : ℝ => Complex.arg (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)) atTop
      (𝓝 (Real.pi / 2)) := by
    have h := (Real.continuous_arcsin.tendsto 1).comp hq
    rw [Real.arcsin_one] at h
    refine h.congr (fun T => ?_)
    rw [Function.comp_apply, Complex.arg_of_re_nonneg (path_re_pos T).le]
  -- assembly
  have hlim := hA.sub ((hB.sub_const (Real.pi / 2)).div_const 4)
  rw [sub_self, zero_div, sub_zero] at hlim
  refine hlim.congr (fun T => ?_)
  have hre : (1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2).re = -1 / 4 := by
    rw [Complex.sub_re, path_re]; norm_num
  have him : (1 / 4 + ((T / 2 : ℝ) : ℂ) * I - 1 / 2).im = T / 2 := by
    rw [Complex.sub_im, path_im]; norm_num
  rw [Complex.sub_im, Complex.mul_im, Complex.log_re, Complex.log_im, hre, him, path_im]
  ring

/-- LEAF: Whittaker and Watson 12.32 and 12.33, Binet's first and second formulas, used in book
Part I page 73 through Stirling 3.41 for log Gamma at 1/4 + iT/2: the integral from 0 to T of the
real part of J of 1/4 + it/2, J z = integral over tau > 0 of
tau / ((tau^2 + z^2)(e^{2 pi tau} - 1)), the Binet remainder of digamma, tends to 0 as T tends to
infinity. Class HARD: by Fubini and the arctan antiderivative of tau/(tau^2 + z^2) along the path,
the integral is minus Im of Binet's function mu z_T = 2 times the integral of
arctan(tau/z_T)/(e^{2 pi tau} - 1), since mu of 1/4 is real; and mu z tends to 0 as |z| tends to
infinity in re z > 0. mpmath: the integral equals minus Im mu z_T to 20 digits, 0.0331785 at
T = 5 and 0.0083309 at T = 20, about 1/(6T). -/
theorem binet_J_line_limit : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
    (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
      ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re) atTop (𝓝 0) := by
  sorry

/-- Twin of `BookZeroS1127c.theta_limit`, PROVED from `stirling_main_integral`,
`stirling_main_limit`, `binet_J_line_limit` and `Prep1122BinetSplit.binet_formula`. -/
theorem theta_limit_of : Tendsto (fun T : ℝ => rsTheta T -
    (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8)) atTop (𝓝 0) := by
  have hpt : ∀ t : ℝ, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2 =
      (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
      (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro t
    have hb := LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula
      (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) (path_re_pos t)
    rw [← Complex.digamma_def, hb]
    generalize Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
      1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)) = A
    generalize (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
        ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))) = J
    simp [Complex.sub_re, Complex.mul_re]
    ring
  have hsplit : ∀ T : ℝ,
      (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2) =
      (∫ t in (0 : ℝ)..T, (Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
        1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2) -
      ∫ t in (0 : ℝ)..T,
        (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
          ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
    intro T
    have hsub := intervalIntegral.integral_sub (cont_g.intervalIntegrable (μ := volume) 0 T)
      (LeanLab.HelfgottMajor.BookZeroS1127c.cont_f.intervalIntegrable (μ := volume) 0 T)
    have hcongr : (∫ t in (0 : ℝ)..T,
        ((Complex.log (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) -
          1 / (2 * (1 / 4 + ((t / 2 : ℝ) : ℂ) * I))).re / 2 -
        (logDeriv Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * I)).re / 2)) =
        ∫ t in (0 : ℝ)..T,
          (∫ τ in Ioi (0 : ℝ), (τ : ℂ) / (((τ : ℂ) ^ 2 + (1 / 4 + ((t / 2 : ℝ) : ℂ) * I) ^ 2) *
            ((Real.exp (2 * Real.pi * τ) : ℂ) - 1))).re := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      rw [hpt t]
      ring
    rw [← hcongr, hsub]
    ring
  have hlim := stirling_main_limit.sub binet_J_line_limit
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hlog : Real.log (T / 2) = Real.log (T / (2 * Real.pi)) + Real.log Real.pi := by
    rw [← Real.log_mul (by positivity) Real.pi_pos.ne']
    congr 1
    field_simp
  rw [rsTheta, hsplit T, stirling_main_integral T, hlog]
  ring

example : type_of% @theta_limit_of =
    type_of% @LeanLab.HelfgottMajor.BookZeroS1127c.theta_limit := rfl

end LeanLab.HelfgottMajor.SPLIT_S1_theta_limit
