import LeanLab.HelfgottMajor.SPLIT_opposite_positive_contour_before_tail

/-!
Split of `leaf_initial_segment_ray_bound` of
`HelfgottMajor/SPLIT_leaf_lower_contour_estimate.lean`.

Source: P0014, the estimate of the first contour piece `C₁`, displays 3.59 to 3.63
and the unnumbered conclusion after 3.63, page 24 to 25.  There the segment goes
from `0` to `w r₋` with `w = (1 + i) / sqrt 2`, the modulus on the segment is
`exp (-ℜ φ (t w)) t ^ (σ - 1)` with `ℜ φ (t w) = -ℓ t / sqrt 2 + π τ / 4`, display 3.60,
and the paper uses the length bound `r₋ ≤ sqrt τ`, display 3.61.  It then splits:

* `σ ≥ 1`, display 3.62: bound the integrand by its modulus, giving `τ ^ (σ / 2)`;
  on the strip `0 < σ ≤ 1` this is the single value `σ = 1`;
* `0 ≤ σ < 1`: an integration by parts, display 3.63, giving the factor
  `1 + (1 + sqrt 2) / τ`.

The parent leaf does not assume the paper's length bound `r ≤ sqrt |im s|`; it
assumes only the phase condition.  So the cut below has three leaves: the two cases
of the paper under `r ≤ sqrt |im s|`, and the long segment case `sqrt |im s| < r`,
which the paper never needs because its `r₋` obeys 3.61.  The long case is still
expected true: past the saddle `x = sqrt τ` the phase derivative grows like `x`, so
an integration by parts at the far endpoint gives a term of size
`r ^ (σ - 2) * exp (-0.4798 τ)`, but it is not a step of the paper, and the leaf says
so.  The assembly is a case split on `r ≤ sqrt |im s|` and on `s.re = 1`.
-/

namespace LeanLab.HelfgottMajor.Decomp511a
open Real SplitGaussian123 Filter
open scoped Topology

/-- The rotation base of the first contour piece is `exp (i π / 4)`, P0014 page 24, display 3.59. -/
theorem s95_rot_base_eq :
    (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) =
      Complex.cos ((π / 4 : ℝ) : ℂ) + Complex.sin ((π / 4 : ℝ) : ℂ) * Complex.I := by
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [Complex.div_re]
  · simp [Complex.div_im]

/-- `|exp (i π / 4) ^ s| = exp (-π im s / 4)`, the factor `e^(-π τ / 4)` of display 3.60. -/
theorem s95_norm_rot_base_cpow (s : ℂ) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s‖ = exp (-(π / 4) * s.im) := by
  rw [s95_rot_base_eq]
  have hne : Complex.cos ((π / 4 : ℝ) : ℂ) + Complex.sin ((π / 4 : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro h; have := Complex.norm_cos_add_sin_mul_I (π / 4); rw [h, norm_zero] at this; norm_num at this
  rw [Complex.norm_cpow_of_ne_zero hne, Complex.norm_cos_add_sin_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    Real.one_rpow, one_div, ← Real.exp_neg]
  ring_nf

/-- The case `s.re = 1` of the first contour piece, P0014 page 24, displays 3.60 to 3.62: on the
ray the integrand has modulus `exp (-2 π δ x / sqrt 2)`, the base gives `exp (-π τ / 4)`, the phase
condition gives `r * exp (-0.4798 τ)`, and `r ≤ sqrt τ ≤` the first coefficient. Proved. -/
theorem s95_leaf_ray_short_sigma_one (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ1 : s.re = 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      firstCoefficient s.re |s.im| * exp (-0.4798 * |s.im|) := by
  set τ := s.im with hτ
  have hτa : |τ| = τ := abs_of_pos hspos
  rw [hτa] at ht hrs hexp ⊢
  set C := exp (2 * π * |δ| * r / Real.sqrt 2) with hC
  have hbound : ∀ x ∈ Set.Ioc (0 : ℝ) r,
      ‖LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s x‖ ≤ C := by
    intro x hx
    rw [LeanLab.HelfgottMajor.Decomp511b.rotatedKernel_norm δ (π / 4) s x hx.1, hσ1, sub_self,
      Real.rpow_zero, one_mul, hC]
    apply Real.exp_le_exp.mpr
    have hc : Real.cos (2 * (π / 4)) = 0 := by rw [show 2 * (π / 4) = π / 2 by ring]; exact Real.cos_pi_div_two
    rw [hc, Real.sin_pi_div_four]
    have hs2 : 0 < Real.sqrt 2 := by positivity
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hxr : x ≤ r := hx.2
    have hx0 : 0 < x := hx.1
    have key : -(2 * π * δ * (Real.sqrt 2 / 2) * x) ≤ 2 * π * |δ| * r / Real.sqrt 2 := by
      rw [le_div_iff₀ hs2]
      have h1 : -(δ * x) ≤ |δ| * r := by
        have := neg_abs_le δ
        nlinarith [abs_nonneg δ]
      have e : -(2 * π * δ * (Real.sqrt 2 / 2) * x) * Real.sqrt 2 = 2 * π * (-(δ * x)) := by
        linear_combination (-(π * δ * x)) * hs
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * π)
      linarith
    linarith [key]
  have hint : ‖∫ t : ℝ in Set.Ioc (0 : ℝ) r,
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t‖ ≤ C * r := by
    have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
      (s := Set.Ioc (0 : ℝ) r) measure_Ioc_lt_top hbound
    simpa [MeasureTheory.Measure.real, Real.volume_Ioc, hr.le] using this
  rw [norm_mul, s95_norm_rot_base_cpow, hσ1]
  have hstep : exp (-(π / 4) * τ) * (C * r) ≤ r * exp (-0.4798 * τ) := by
    rw [hC, show exp (-(π / 4) * τ) * (exp (2 * π * |δ| * r / Real.sqrt 2) * r) =
      r * exp (-(π / 4) * τ + 2 * π * |δ| * r / Real.sqrt 2) by rw [Real.exp_add]; ring]
    apply mul_le_mul_of_nonneg_left _ hr.le
    apply Real.exp_le_exp.mpr; linarith
  have hfc : Real.sqrt τ ≤ firstCoefficient 1 τ := by
    unfold firstCoefficient
    rw [show (1 : ℝ) / 2 = (1 / 2 : ℝ) from rfl, ← Real.sqrt_eq_rpow]
    have h0 : 0 ≤ (1 + Real.sqrt 2) / τ := by positivity
    have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg _
    nlinarith
  calc exp (-(π / 4) * τ) * ‖∫ t : ℝ in Set.Ioc (0 : ℝ) r,
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t‖
      ≤ exp (-(π / 4) * τ) * (C * r) := mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ ≤ r * exp (-0.4798 * τ) := hstep
    _ ≤ Real.sqrt τ * exp (-0.4798 * τ) := mul_le_mul_of_nonneg_right hrs (Real.exp_pos _).le
    _ ≤ firstCoefficient 1 τ * exp (-0.4798 * τ) := mul_le_mul_of_nonneg_right hfc (Real.exp_pos _).le

/-- PROVED, was LEAF: P0014 page 24, display 3.62, the case `σ ≥ 1` of the first contour piece,
which on the strip is `s.re = 1`.  With `r ≤ sqrt |im s|`, display 3.61, the
integrand of the ray integral times `w ^ s` has modulus
`exp (2 * π * |δ| * x / sqrt 2 - π / 4 * im s)`, display 3.60, and the phase condition
bounds the whole by `r * exp (-0.4798 * |im s|) ≤ sqrt |im s| * exp (-0.4798 * |im s|)`,
which is at most the first coefficient at `σ = 1`.  MEDIUM. -/
theorem leaf_ray_short_sigma_one (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ1 : s.re = 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      firstCoefficient s.re |s.im| * exp (-0.4798 * |s.im|) := by
  exact s95_leaf_ray_short_sigma_one δ s r hσ1 ht hsign hspos hr hrs hexp


private theorem mul_cpow_ofReal_pos_m8x4 {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ≠ 0) (z : ℂ) :
    (((t : ℂ) * w) ^ z) = (t : ℂ) ^ z * w ^ z := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have htw : (t : ℂ) * w ≠ 0 := mul_ne_zero htC hw
  calc
    ((t : ℂ) * w) ^ z = Complex.exp (Complex.log ((t : ℂ) * w) * z) :=
      Complex.cpow_def_of_ne_zero htw z
    _ = Complex.exp ((Complex.log (t : ℂ) + Complex.log w) * z) := by
      rw [Complex.log_ofReal_mul ht hw, Complex.ofReal_log ht.le]
    _ = Complex.exp (Complex.log (t : ℂ) * z) * Complex.exp (Complex.log w * z) := by
      rw [add_mul, Complex.exp_add]
    _ = (t : ℂ) ^ z * w ^ z := by
      rw [← Complex.cpow_def_of_ne_zero htC, ← Complex.cpow_def_of_ne_zero hw]

private theorem w0_eq_exp_m8x4 :
    (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) =
      Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [s95_rot_base_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact (Complex.exp_ofReal_mul_I (π / 4)).symm

private theorem w0_sq_m8x4 :
    ((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ 2) = Complex.I := by
  rw [w0_eq_exp_m8x4]
  calc
    Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) ^ 2 =
        Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) := by rw [sq]
    _ = Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I +
          ((π / 4 : ℝ) : ℂ) * Complex.I) := (Complex.exp_add _ _).symm
    _ = Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    _ = Complex.I := by simpa [Complex.ofReal_div] using Complex.exp_pi_div_two_mul_I

private theorem w0_ne_m8x4 :
    (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by
  intro h
  have h2 : (Complex.I : ℂ) = 0 := by
    have := congrArg (fun z : ℂ => z ^ 2) h
    rw [w0_sq_m8x4] at this
    simpa using this
  exact Complex.I_ne_zero h2

private theorem rayDirection_eq_w0_m8x4 (τ : ℝ) (hτ : 0 < τ) :
    LeanLab.HelfgottMajor.Decomp639Contour.rayDirection τ =
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) := by
  unfold LeanLab.HelfgottMajor.Decomp639Contour.rayDirection
  simp [hτ.le]

private theorem rotatedKernel_eq_exp_m8x4 (δ : ℝ) (s : ℂ) (t : ℝ) :
    LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t =
      (t : ℂ) ^ (s - 1) *
        Complex.exp (-(((t : ℂ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))) ^ 2) / 2 +
          2 * π * Complex.I * δ *
            ((t : ℂ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)))) := by
  unfold LeanLab.HelfgottMajor.Decomp511b.rotatedKernel
  have hexp2 : Complex.exp (((2 * (π / 4) : ℝ) : ℂ) * Complex.I) = Complex.I := by
    have harg : (((2 * (π / 4) : ℝ) : ℂ) * Complex.I) =
        (((π / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [harg]
    simpa [Complex.ofReal_div] using Complex.exp_pi_div_two_mul_I
  have hexp1 : Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) =
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [w0_eq_exp_m8x4]
  have hw2 : ((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ 2) = Complex.I := w0_sq_m8x4
  congr 1
  congr 1
  rw [hexp2, hexp1, mul_pow, hw2]
  push_cast
  ring

private theorem w0_mul_rotatedKernel_eq_contour_m8x4 (δ : ℝ) (s : ℂ) (t : ℝ) (ht : 0 < t) :
    ((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t =
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s
          ((t : ℂ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))) *
        (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) := by
  let w : ℂ := (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hwC : w ≠ 0 := w0_ne_m8x4
  have hts : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * (t : ℂ) := by
    simpa using Complex.cpow_add (s - 1) 1 htC
  have hws : w ^ s = w ^ (s - 1) * w := by
    simpa using Complex.cpow_add (s - 1) 1 hwC
  have htw : ((t : ℂ) * w) ^ s = ((t : ℂ) * w) ^ (s - 1) * ((t : ℂ) * w) := by
    simpa using Complex.cpow_add (s - 1) 1 (mul_ne_zero htC hwC)
  have hmul : ((t : ℂ) * w) ^ s = (t : ℂ) ^ s * w ^ s :=
    mul_cpow_ofReal_pos_m8x4 ht hwC s
  have hmain : (((t : ℂ) * w) ^ (s - 1) * w) * (t : ℂ) =
      (w ^ s * (t : ℂ) ^ (s - 1)) * (t : ℂ) := by
    calc
      (((t : ℂ) * w) ^ (s - 1) * w) * (t : ℂ) =
          ((t : ℂ) * w) ^ (s - 1) * ((t : ℂ) * w) := by ring
      _ = ((t : ℂ) * w) ^ s := htw.symm
      _ = (t : ℂ) ^ s * w ^ s := hmul
      _ = ((t : ℂ) ^ (s - 1) * (t : ℂ)) * w ^ s := by rw [hts]
      _ = (w ^ s * (t : ℂ) ^ (s - 1)) * (t : ℂ) := by ring
  have hfactor : ((t : ℂ) * w) ^ (s - 1) * w = w ^ s * (t : ℂ) ^ (s - 1) :=
    mul_right_cancel₀ htC hmain
  rw [rotatedKernel_eq_exp_m8x4 δ s t]
  unfold LeanLab.HelfgottMajor.Decomp639Contour.contourKernel
  change w ^ s * ((t : ℂ) ^ (s - 1) *
      Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
        2 * π * Complex.I * δ * ((t : ℂ) * w))) =
    ((t : ℂ) * w) ^ (s - 1) *
      Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
        2 * π * Complex.I * δ * ((t : ℂ) * w)) * w
  calc
    w ^ s * ((t : ℂ) ^ (s - 1) *
        Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
          2 * π * Complex.I * δ * ((t : ℂ) * w))) =
        (w ^ s * (t : ℂ) ^ (s - 1)) *
          Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
            2 * π * Complex.I * δ * ((t : ℂ) * w)) := by ring_nf
    _ = (((t : ℂ) * w) ^ (s - 1) * w) *
          Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
            2 * π * Complex.I * δ * ((t : ℂ) * w)) := by rw [← hfactor]
    _ = ((t : ℂ) * w) ^ (s - 1) *
          Complex.exp (-((t : ℂ) * w) ^ 2 / 2 +
            2 * π * Complex.I * δ * ((t : ℂ) * w)) * w := by ring


private theorem rotatedKernel_ray_norm_m8x4 (δ : ℝ) (z : ℂ) (t : ℝ)
    (hδ : δ < 0) (ht : 0 < t) :
    ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ z) *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) z t‖ =
      t ^ (z.re - 1) *
        Real.exp (2 * π * |δ| * t / Real.sqrt 2 - π / 4 * z.im) := by
  rw [norm_mul, s95_norm_rot_base_cpow,
    LeanLab.HelfgottMajor.Decomp511b.rotatedKernel_norm δ (π / 4) z t ht]
  have hcos : Real.cos (2 * (π / 4)) = 0 := by
    rw [show 2 * (π / 4) = π / 2 by ring]
    exact Real.cos_pi_div_two
  have hsin : Real.sin (π / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have habs : |δ| = -δ := abs_of_neg hδ
  have hexp : 2 * π * δ * Real.sin (π / 4) * t =
      -(2 * π * |δ| * t / Real.sqrt 2) := by
    rw [hsin, habs]
    field_simp [hs]
    nlinarith [h2]
  calc
    Real.exp (-(π / 4) * z.im) *
        (t ^ (z.re - 1) *
          Real.exp (-Real.cos (2 * (π / 4)) * t ^ 2 / 2 -
            2 * π * δ * Real.sin (π / 4) * t)) =
        t ^ (z.re - 1) *
          (Real.exp (-(π / 4) * z.im) *
            Real.exp (-Real.cos (2 * (π / 4)) * t ^ 2 / 2 -
              2 * π * δ * Real.sin (π / 4) * t)) := by ring
    _ = t ^ (z.re - 1) *
          Real.exp (-(π / 4) * z.im +
            (-Real.cos (2 * (π / 4)) * t ^ 2 / 2 -
              2 * π * δ * Real.sin (π / 4) * t)) := by rw [← Real.exp_add]
    _ = t ^ (z.re - 1) *
          Real.exp (2 * π * |δ| * t / Real.sqrt 2 - π / 4 * z.im) := by
      congr 1
      rw [hcos, hexp]
      ring

private theorem contourKernel_rayDirection_norm_m8x4 (δ : ℝ) (z : ℂ) (t : ℝ)
    (hτ : 0 < z.im) (hδ : δ < 0) (ht : 0 < t) :
    ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ z
        (t * LeanLab.HelfgottMajor.Decomp639Contour.rayDirection z.im) *
      LeanLab.HelfgottMajor.Decomp639Contour.rayDirection z.im‖ =
      t ^ (z.re - 1) *
        Real.exp (2 * π * |δ| * t / Real.sqrt 2 - π / 4 * z.im) := by
  rw [rayDirection_eq_w0_m8x4 z.im hτ]
  rw [← w0_mul_rotatedKernel_eq_contour_m8x4 δ z t ht]
  exact rotatedKernel_ray_norm_m8x4 δ z t hδ ht

private theorem exp_integral_Ioo_m8x4 (C A K a : ℝ) (hC : 0 < C) (ha : 0 ≤ a) :
    (∫ t : ℝ in Set.Ioo (0 : ℝ) a, A * Real.exp (C * t - K)) =
      A * (Real.exp (C * a - K) - Real.exp (-K)) / C := by
  have hCne : C ≠ 0 := hC.ne'
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha]
  have hD : ∀ x ∈ Set.uIcc (0 : ℝ) a, HasDerivAt
      (fun r : ℝ => A * (Real.exp (C * r - K) / C))
      (A * Real.exp (C * x - K)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => C * r - K) C x := by
      simpa using ((hasDerivAt_id x).const_mul C).sub_const K
    have h2 := (h1.exp).const_mul (A / C)
    convert h2 using 1
    · funext r
      field_simp [hCne] <;> ring
    · field_simp [hCne] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun r : ℝ => A * Real.exp (C * r - K)).intervalIntegrable _ _)]
  simp only [mul_zero, zero_div, zero_sub]
  field_simp [hCne] <;> ring

private theorem exp_integral_Ioc_m8x4 (C a r : ℝ) (hC : 0 < C) (har : a ≤ r) :
    (∫ t : ℝ in Set.Ioc a r, Real.exp (C * t)) =
      (Real.exp (C * r) - Real.exp (C * a)) / C := by
  rw [← intervalIntegral.integral_of_le har]
  have hD : ∀ x ∈ Set.uIcc a r, HasDerivAt
      (fun t : ℝ => Real.exp (C * t) / C) (Real.exp (C * x)) x := by
    intro x _
    have hCne : C ≠ 0 := hC.ne'
    have h1 : HasDerivAt (fun t : ℝ => C * t) C x := by
      simpa using (hasDerivAt_id x).const_mul C
    have h2 := h1.exp.div_const C
    convert h2 using 1
    field_simp [hCne] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (C * t)).intervalIntegrable _ _)]
  ring

private theorem exp_integral_Ioc_le_m8x4 (C a r : ℝ) (hC : 0 < C) (har : a ≤ r) :
    (∫ t : ℝ in Set.Ioc a r, Real.exp (C * t)) ≤ Real.exp (C * r) / C := by
  rw [exp_integral_Ioc_m8x4 C a r hC har]
  have hpos := Real.exp_pos (C * a)
  apply div_le_div_of_nonneg_right _ hC.le
  linarith

private theorem rpow_integral_Ioc_m8x4 {p a b : ℝ} (hp : p ≠ -1)
    (ha : 0 < a) (hab : a ≤ b) :
    (∫ t : ℝ in Set.Ioc a b, t ^ p) =
      (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hab]
  have hp1 : p + 1 ≠ 0 := by
    intro h
    apply hp
    linarith
  have hmem : ∀ x ∈ Set.uIcc a b, 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact lt_of_lt_of_le ha hx.1
  have hD : ∀ x ∈ Set.uIcc a b, HasDerivAt
      (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := by
    intro x hx
    have hxpos := hmem x hx
    have hpow := (Real.hasDerivAt_rpow_const (x := x) (p := p + 1)
      (Or.inl hxpos.ne')).div_const (p + 1)
    have hexp : p + 1 - 1 = p := by ring
    convert hpow using 1
    simp only [hexp]
    field_simp [hp1] <;> ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ p) (Set.uIcc a b) := by
    intro x hx
    exact (Real.continuousAt_rpow_const x p (Or.inl (hmem x hx).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD hcont.intervalIntegrable]
  ring


private theorem ray_ibp_short_bound_m8x4 (δ : ℝ) (s : ℂ) (ρ : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (hτ : 0 < s.im) (hδ : δ < 0)
    (hρ : 0 < ρ) (hρτ : ρ ≤ Real.sqrt s.im) :
    ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) ρ,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      (ρ ^ (s.re + 2) + (1 + Real.sqrt 2) * ρ ^ s.re) / s.im *
        Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) := by
  set w : ℂ := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection s.im with hwdef
  have hw_eq : w = (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) := by
    rw [hwdef]
    exact rayDirection_eq_w0_m8x4 s.im hτ
  rw [← hw_eq]
  have hwray : LeanLab.HelfgottMajor.Decomp639Contour.rayDirection s.im = w := hwdef.symm
  set C : ℝ := 2 * π * |δ| / Real.sqrt 2 with hCdef
  have hC0 : 0 < C := by
    rw [hCdef]
    have habs : 0 < |δ| := abs_pos.mpr hδ.ne
    positivity
  set E : ℝ := Real.exp (C * ρ - π / 4 * s.im) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hIoo : (∫ t : ℝ in Set.Ioc (0 : ℝ) ρ,
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) =
      ∫ t : ℝ in Set.Ioo (0 : ℝ) ρ,
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t :=
    MeasureTheory.integral_Ioc_eq_integral_Ioo
  set J0 : ℂ := ∫ t : ℝ in Set.Ioo (0 : ℝ) ρ,
    LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (t * w) * w with hJ0def
  have hJ : w ^ s * (∫ t : ℝ in Set.Ioo (0 : ℝ) ρ,
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) = J0 := by
    rw [← MeasureTheory.integral_const_mul, hJ0def]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have h := w0_mul_rotatedKernel_eq_contour_m8x4 δ s t ht.1
    rw [← hw_eq] at h
    exact h
  have htarget : w ^ s * (∫ t : ℝ in Set.Ioc (0 : ℝ) ρ,
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) = J0 := by
    rw [hIoo]
    exact hJ
  have hrec := LeanLab.HelfgottMajor.Decomp639Contour.finite_ray_recurrence
    δ s.im s ρ hσ0 hρ
  rw [← hwdef] at hrec
  -- boundary term
  have hB : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) *
      (ρ * w)‖ ≤ ρ ^ s.re * E := by
    have hker := contourKernel_rayDirection_norm_m8x4 δ s ρ hτ hδ hρ
    rw [← hwdef] at hker
    have hm : LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) *
        (ρ * w) =
        (LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) * w) *
          (ρ : ℂ) := by ring
    rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, hker]
    have hpow : ρ ^ (s.re - 1) * ρ = ρ ^ s.re := by
      simpa [show (s.re - 1) + 1 = s.re by ring]
        using (Real.rpow_add_one hρ.ne' (s.re - 1)).symm
    have hEeq : Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) = E := by
      rw [hEdef, hCdef]
      congr 1
      ring
    have hEq : (ρ ^ (s.re - 1) *
        Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im)) * ρ =
        ρ ^ s.re * E := by
      calc
        (ρ ^ (s.re - 1) *
            Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im)) * ρ =
            (ρ ^ (s.re - 1) * ρ) *
              Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) := by ring
        _ = ρ ^ s.re * E := by rw [hpow, hEeq]
    exact le_of_eq hEq
  -- the s + 2 integral
  have hI2 : ‖∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w‖ ≤
      ρ ^ (s.re + 2) * E := by
    have hbound : ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
        ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w‖ ≤
          ρ ^ (s.re + 1) * E := by
      intro r hr
      have hτ2 : 0 < (s + 2).im := by simpa using hτ
      have hker := contourKernel_rayDirection_norm_m8x4 δ (s + 2) r hτ2 hδ hr.1
      have hker' : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w‖ =
          r ^ (s.re + 1) *
            Real.exp (2 * π * |δ| * r / Real.sqrt 2 - π / 4 * s.im) := by
        have hbase := hker
        have hre2 : (s + 2).re - 1 = s.re + 1 := by simp; ring
        have him2 : (s + 2).im = s.im := by simp
        rw [hre2, him2] at hbase
        simpa [hwray] using hbase
      rw [hker']
      have hrpow : r ^ (s.re + 1) ≤ ρ ^ (s.re + 1) :=
        Real.rpow_le_rpow hr.1.le hr.2.le (by linarith)
      have hexp_le : Real.exp (2 * π * |δ| * r / Real.sqrt 2 - π / 4 * s.im) ≤
          Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) := by
        apply Real.exp_le_exp.mpr
        have hc : 0 ≤ 2 * π * |δ| / Real.sqrt 2 := by positivity
        have := mul_le_mul_of_nonneg_left hr.2.le hc
        linarith [show (2 * π * |δ| / Real.sqrt 2) * r =
          2 * π * |δ| * r / Real.sqrt 2 by ring,
          show (2 * π * |δ| / Real.sqrt 2) * ρ =
          2 * π * |δ| * ρ / Real.sqrt 2 by ring]
      have hEeq : Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) = E := by
        rw [hEdef, hCdef]
        congr 1
        ring
      rw [← hEeq]
      exact mul_le_mul hrpow hexp_le (Real.exp_pos _).le (rpow_nonneg hρ.le _)
    have h := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := MeasureTheory.volume) (s := Set.Ioo (0 : ℝ) ρ)
      (C := ρ ^ (s.re + 1) * E) _root_.measure_Ioo_lt_top hbound
    rw [Real.volume_real_Ioo_of_le hρ.le, sub_zero] at h
    calc
      ‖∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w‖
          ≤ ρ ^ (s.re + 1) * E * ρ := h
      _ = ρ ^ ((s.re + 1) + 1) * E := by
        rw [Real.rpow_add_one hρ.ne' (s.re + 1)]
        ring
      _ = ρ ^ (s.re + 2) * E := by
        have h_exp : (s.re + 1) + 1 = s.re + 2 := by ring
        rw [h_exp]
  -- the s + 1 integral
  have hI1 : ‖(2 * π * Complex.I * δ) *
      ∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w‖ ≤
      Real.sqrt 2 * ρ ^ s.re * E := by
    have hc : ‖(2 * π * Complex.I * δ : ℂ)‖ = 2 * π * |δ| := by
      have hcoe : (2 * π * Complex.I * δ : ℂ) = ((2 * π * δ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hcoe, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      norm_num
    have hg : MeasureTheory.IntegrableOn (fun r : ℝ =>
        ρ ^ s.re * Real.exp (C * r - π / 4 * s.im)) (Set.Ioo (0 : ℝ) ρ) :=
      ((by fun_prop : Continuous fun r : ℝ =>
          ρ ^ s.re * Real.exp (C * r - π / 4 * s.im)).integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    have hint : ‖∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w‖ ≤
        ∫ r : ℝ in Set.Ioo (0 : ℝ) ρ, ρ ^ s.re * Real.exp (C * r - π / 4 * s.im) := by
      apply MeasureTheory.norm_integral_le_of_norm_le hg
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with r hr
      have hτ1 : 0 < (s + 1).im := by simpa using hτ
      have hker := contourKernel_rayDirection_norm_m8x4 δ (s + 1) r hτ1 hδ hr.1
      have hker' : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w‖ =
          r ^ s.re * Real.exp (C * r - π / 4 * s.im) := by
        have hbase := hker
        have hre1 : (s + 1).re - 1 = s.re := by simp
        have him1 : (s + 1).im = s.im := by simp
        rw [hre1, him1] at hbase
        have hbase' : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1)
            (r * LeanLab.HelfgottMajor.Decomp639Contour.rayDirection s.im) *
              LeanLab.HelfgottMajor.Decomp639Contour.rayDirection s.im‖ =
            r ^ s.re * Real.exp (2 * π * |δ| * r / Real.sqrt 2 - π / 4 * s.im) := hbase
        rw [hwray] at hbase'
        rw [hbase']
        congr 1
        rw [hCdef]
        congr 1
        ring
      rw [hker']
      have hrpow : r ^ s.re ≤ ρ ^ s.re := Real.rpow_le_rpow hr.1.le hr.2.le hσ0.le
      exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
    have hclosed := exp_integral_Ioo_m8x4 C (ρ ^ s.re) (π / 4 * s.im) ρ hC0 hρ.le
    have hint2 : (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
        ρ ^ s.re * Real.exp (C * r - π / 4 * s.im)) =
        ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im))) / C := by
      rw [hclosed, hEdef]
    rw [hint2] at hint
    rw [norm_mul, hc]
    have hsub : E - Real.exp (-(π / 4 * s.im)) ≤ E := by
      linarith [Real.exp_pos (-(π / 4 * s.im))]
    calc
      (2 * π * |δ|) * ‖∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w‖
          ≤ (2 * π * |δ|) * (ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im))) / C) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = Real.sqrt 2 * ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im))) := by
        have hCeq : (2 * π * |δ|) / C = Real.sqrt 2 := by
          rw [hCdef]
          have hnum : 0 < 2 * π * |δ| := by
            have : 0 < |δ| := abs_pos.mpr hδ.ne
            positivity
          have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          have hCne : 2 * π * |δ| / Real.sqrt 2 ≠ 0 := div_ne_zero hnum.ne' hs2ne
          have hδabs : |δ| ≠ 0 := abs_ne_zero.mpr hδ.ne
          field_simp [hnum.ne', hs2ne, hCne, hδabs] <;> ring
        calc
          (2 * π * |δ|) * (ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im))) / C) =
              ((2 * π * |δ|) / C) * (ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im)))) := by ring
          _ = Real.sqrt 2 * (ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im)))) := by rw [hCeq]
          _ = Real.sqrt 2 * ρ ^ s.re * (E - Real.exp (-(π / 4 * s.im))) := by ring
      _ ≤ Real.sqrt 2 * ρ ^ s.re * E := by
        have hpos : 0 ≤ Real.sqrt 2 * ρ ^ s.re := by positivity
        exact mul_le_mul_of_nonneg_left hsub hpos
  -- assemble
  have hmain : ‖s‖ * ‖J0‖ ≤
      (ρ ^ s.re + ρ ^ (s.re + 2) + Real.sqrt 2 * ρ ^ s.re) * E := by
    rw [← norm_mul]
    rw [hJ0def, hrec]
    calc
      ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) * (ρ * w) +
          (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
            LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w) -
          (2 * π * Complex.I * δ) *
            (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
              LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w)‖
          ≤ ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) * (ρ * w) +
              (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
                LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w)‖ +
            ‖(2 * π * Complex.I * δ) *
              (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
                LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w)‖ :=
        norm_sub_le _ _
      _ ≤ (‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) * (ρ * w)‖ +
            ‖∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
              LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w‖) +
            ‖(2 * π * Complex.I * δ) *
              (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
                LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 1) (r * w) * w)‖ := by
        linarith [norm_add_le
          (LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (ρ * w) * (ρ * w))
          (∫ r : ℝ in Set.Ioo (0 : ℝ) ρ,
            LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ (s + 2) (r * w) * w)]
      _ ≤ (ρ ^ s.re * E + ρ ^ (s.re + 2) * E) + Real.sqrt 2 * ρ ^ s.re * E := by
        linarith [hB, hI2, hI1]
      _ = (ρ ^ s.re + ρ ^ (s.re + 2) + Real.sqrt 2 * ρ ^ s.re) * E := by ring
  have hsn : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
  rw [abs_of_pos hτ] at hsn
  have hN : 0 ≤ ‖J0‖ := norm_nonneg _
  have hfinal : ‖J0‖ * s.im ≤
      (ρ ^ s.re + ρ ^ (s.re + 2) + Real.sqrt 2 * ρ ^ s.re) * E := by
    calc
      ‖J0‖ * s.im ≤ ‖s‖ * ‖J0‖ := by nlinarith
      _ ≤ _ := hmain
  rw [htarget]
  rw [div_mul_eq_mul_div, le_div_iff₀ hτ]
  refine hfinal.trans (le_of_eq ?_)
  have hE' : E = Real.exp (2 * π * |δ| * ρ / Real.sqrt 2 - π / 4 * s.im) := by
    rw [hEdef, hCdef]
    congr 1
    ring
  rw [hE']
  ring


private theorem norm_exp_H_m8x4 (δ : ℝ) (t : ℝ) (hδ : δ < 0) (ht : 0 < t) :
    ‖Complex.exp (-(((t : ℂ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))) ^ 2) / 2 +
        2 * π * Complex.I * δ * ((t : ℂ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))))‖ =
      Real.exp (2 * π * |δ| * t / Real.sqrt 2) := by
  have h1 := rotatedKernel_ray_norm_m8x4 δ 1 t hδ ht
  have hw : ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))‖ = 1 := by
    simpa using s95_norm_rot_base_cpow (1 : ℂ)
  have hpow1 : (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ (1 : ℂ) =
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) := by simp
  rw [hpow1, Complex.one_re, Complex.one_im, sub_self, Real.rpow_zero, one_mul] at h1
  rw [rotatedKernel_eq_exp_m8x4 δ 1 t] at h1
  have hpow0 : (t : ℂ) ^ ((1 : ℂ) - 1) = 1 := by simp
  rw [hpow0, one_mul, norm_mul, hw] at h1
  simpa using h1

private theorem hasDerivAt_cpow_real_m8x4 (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ (s - 1)) ((s - 1) * (t : ℂ) ^ (s - 2)) t := by
  have hbase : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp
  have hcp := (Complex.hasStrictDerivAt_cpow_const (x := (t : ℂ)) (c := s - 1)
    (Or.inl (by simpa using ht))).hasDerivAt
  have hcomp := hcp.comp t hbase
  simpa [Function.comp_def, show s - 1 - 1 = s - 2 by ring] using hcomp

private theorem hasDerivAt_H_m8x4 (δ : ℝ) (w : ℂ) (hw2 : w ^ 2 = Complex.I) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ => -(((u : ℂ) * w) ^ 2) / 2 +
        2 * π * Complex.I * δ * ((u : ℂ) * w))
      (-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w) t := by
  have hg : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const w
  have hquad : HasDerivAt (fun u : ℝ => -(((u : ℂ) * w) ^ 2) / 2)
      (-(Complex.I) * (t : ℂ)) t := by
    have hp := (hg.pow 2).neg.div_const 2
    convert hp using 1
    have hw' : w * w = Complex.I := by simpa [sq] using hw2
    have hmul : (↑(2 : ℕ) : ℂ) * ((t : ℂ) * w) * w =
        (2 : ℂ) * (Complex.I * (t : ℂ)) := by
      calc
        (↑(2 : ℕ) : ℂ) * ((t : ℂ) * w) * w = 2 * ((t : ℂ) * (w * w)) := by ring
        _ = 2 * ((t : ℂ) * Complex.I) := by rw [hw']
        _ = 2 * (Complex.I * (t : ℂ)) := by ring
    simp only [show (2 : ℕ) - 1 = 1 by norm_num, pow_one]
    rw [hmul]
    ring
  have hlin : HasDerivAt
      (fun u : ℝ => 2 * π * Complex.I * δ * ((u : ℂ) * w))
      (2 * π * Complex.I * δ * w) t :=
    hg.const_mul (2 * π * Complex.I * δ)
  have hsum := hquad.add hlin
  exact hsum

private theorem hasDerivAt_q_m8x4 (δ : ℝ) (s : ℂ) (w : ℂ) (t : ℝ)
    (ht : 0 < t)
    (hden : -(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w ≠ 0) :
    HasDerivAt
      (fun u : ℝ => (w ^ s * (u : ℂ) ^ (s - 1)) /
        (-(Complex.I) * (u : ℂ) + 2 * π * Complex.I * δ * w))
      (((w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) *
            (-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w) -
          (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))) /
        ((-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w) ^ 2)) t := by
  have hpow := hasDerivAt_cpow_real_m8x4 s t ht
  have hnum := hpow.const_mul (w ^ s)
  have hdenD : HasDerivAt
      (fun u : ℝ => -(Complex.I) * (u : ℂ) + 2 * π * Complex.I * δ * w)
      (-(Complex.I)) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-(Complex.I))).add_const
      (2 * π * Complex.I * δ * w)
  have hq := hnum.div hdenD hden
  convert hq using 1

private theorem power_exp_tail_easy_m8x4 (σ C a r : ℝ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 < C)
    (ha : 0 < a) (har : a < r) :
    (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) * Real.exp (C * t)) ≤
      Real.exp (C * r) * a ^ (σ - 2) := by
  have hr : 0 < r := lt_trans ha har
  have hp : σ - 3 ≠ -1 := by linarith
  have hrat : σ - 2 ≠ 0 := by linarith
  have hcont_pow : ContinuousOn (fun t : ℝ => t ^ (σ - 3)) (Set.Icc a r) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (Real.continuousAt_rpow_const x (σ - 3) (Or.inl hxpos.ne')).continuousWithinAt
  have hcont_exp : ContinuousOn (fun t : ℝ => Real.exp (C * t)) (Set.Icc a r) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => t ^ (σ - 3) * Real.exp (C * t))
      (Set.Icc a r) := hcont_pow.mul hcont_exp
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (σ - 3) * Real.exp (C * t))
      (Set.Ioc a r) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (σ - 3)) (Set.Ioc a r) :=
    hcont_pow.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) * Real.exp (C * t)) ≤
      ∫ t : ℝ in Set.Ioc a r, Real.exp (C * r) * t ^ (σ - 3) := by
    apply MeasureTheory.setIntegral_mono_on hint (hint2.const_mul _) measurableSet_Ioc
    intro t ht
    have htpos : 0 < t := lt_trans ha ht.1
    have hexp_le : Real.exp (C * t) ≤ Real.exp (C * r) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ht.2 hC.le
    calc
      t ^ (σ - 3) * Real.exp (C * t) = Real.exp (C * t) * t ^ (σ - 3) := by ring
      _ ≤ Real.exp (C * r) * t ^ (σ - 3) :=
        mul_le_mul_of_nonneg_right hexp_le (rpow_nonneg htpos.le _)
  have hconst : (∫ t : ℝ in Set.Ioc a r, Real.exp (C * r) * t ^ (σ - 3)) =
      Real.exp (C * r) * ∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) :=
    MeasureTheory.integral_const_mul _ _
  have hpow_int := rpow_integral_Ioc_m8x4 (p := σ - 3) hp ha har.le
  have hpow_le : (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3)) ≤ a ^ (σ - 2) := by
    rw [hpow_int]
    have hnum : r ^ (σ - 2) - a ^ (σ - 2) = -(a ^ (σ - 2) - r ^ (σ - 2)) := by ring
    have hp2 : (σ - 3) + 1 = σ - 2 := by ring
    rw [hp2]
    have hrpow0 : 0 ≤ r ^ (σ - 2) := rpow_nonneg hr.le _
    have hapow0 : 0 ≤ a ^ (σ - 2) := rpow_nonneg ha.le _
    have hdenpos : 0 < 2 - σ := by linarith
    have hrat : σ - 2 ≠ 0 := by linarith
    have hrat2 : 2 - σ ≠ 0 := by linarith
    have heq : (r ^ (σ - 2) - a ^ (σ - 2)) / (σ - 2) =
        (a ^ (σ - 2) - r ^ (σ - 2)) / (2 - σ) := by
      field_simp [hrat, hrat2] <;> ring
    rw [heq]
    rw [div_le_iff₀ hdenpos]
    have hmul : a ^ (σ - 2) * (2 - σ) = a ^ (σ - 2) + a ^ (σ - 2) * (1 - σ) := by ring
    rw [hmul]
    have hnn : 0 ≤ a ^ (σ - 2) * (1 - σ) := mul_nonneg hapow0 (by linarith)
    linarith
  calc
    (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) * Real.exp (C * t)) ≤
        ∫ t : ℝ in Set.Ioc a r, Real.exp (C * r) * t ^ (σ - 3) := hmono
    _ = Real.exp (C * r) * ∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) := hconst
    _ ≤ Real.exp (C * r) * a ^ (σ - 2) :=
      mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le

private theorem power_exp_tail_hard_m8x4 (σ C a r : ℝ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hC : 0 < C)
    (ha : 0 < a) (har : a < r) (hK15 : 15 ≤ C * r) :
    (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) * Real.exp (C * t)) ≤
      (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) +
        Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (σ - 2) := by
  have hr : 0 < r := lt_trans ha har
  have hbpos : 0 < (3 / 4 : ℝ) * r := by positivity
  have hbr : (3 / 4 : ℝ) * r < r := by nlinarith
  have hb0 : 0 < (3 / 4 : ℝ) * r := hbpos
  have hp : σ - 3 ≠ -1 := by linarith
  have hcont_pow : ContinuousOn (fun t : ℝ => t ^ (σ - 3)) (Set.Icc a r) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
    exact (Real.continuousAt_rpow_const x (σ - 3) (Or.inl hxpos.ne')).continuousWithinAt
  have hcont_exp : ContinuousOn (fun t : ℝ => Real.exp (C * t)) (Set.Icc a r) := by fun_prop
  have hcont : ContinuousOn (fun t : ℝ => t ^ (σ - 3) * Real.exp (C * t))
      (Set.Icc a r) := hcont_pow.mul hcont_exp
  have hint_ar : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (σ - 3) * Real.exp (C * t))
      (Set.Ioc a r) := hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h34 : (3 / 4 : ℝ) ^ (-3 : ℝ) = 64 / 27 := by
    rw [show (-3 : ℝ) = -(3 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4) (3 : ℝ)]
    norm_num
  have hexp_upper : ∀ t ∈ Set.Ioc ((3 / 4 : ℝ) * r) r,
      t ^ (σ - 3) * Real.exp (C * t) ≤
        (64 / 27 : ℝ) * r ^ (σ - 3) * Real.exp (C * r) := by
    intro t ht
    have htpos : 0 < t := lt_trans hbpos ht.1
    have ht_pow : t ^ (σ - 3) ≤ (64 / 27 : ℝ) * r ^ (σ - 3) := by
      have h1 : t ^ (σ - 3) ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) :=
        Real.rpow_le_rpow_of_nonpos hbpos ht.1.le (by linarith)
      have h2 : ((3 / 4 : ℝ) * r) ^ (σ - 3) =
          (3 / 4 : ℝ) ^ (σ - 3) * r ^ (σ - 3) :=
        Real.mul_rpow (by norm_num) hr.le
      have h3 : (3 / 4 : ℝ) ^ (σ - 3) ≤ (64 / 27 : ℝ) := by
        rw [← h34]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by linarith : (-3 : ℝ) ≤ σ - 3)
      calc
        t ^ (σ - 3) ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) := h1
        _ = (3 / 4 : ℝ) ^ (σ - 3) * r ^ (σ - 3) := h2
        _ ≤ (64 / 27 : ℝ) * r ^ (σ - 3) :=
          mul_le_mul_of_nonneg_right h3 (rpow_nonneg hr.le _)
    have hexp_le : Real.exp (C * t) ≤ Real.exp (C * r) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left ht.2 hC.le
    exact mul_le_mul ht_pow hexp_le (Real.exp_pos _).le (by positivity)
  have hupper (hab : a < (3 / 4 : ℝ) * r) :
      (∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
        t ^ (σ - 3) * Real.exp (C * t)) ≤
      (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by
    have hint_exp : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (C * t))
        (Set.Ioc ((3 / 4 : ℝ) * r) r) :=
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (C * t)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hmono : (∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
          t ^ (σ - 3) * Real.exp (C * t)) ≤
        ∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
          ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t) := by
      apply MeasureTheory.setIntegral_mono_on
        (hcont.integrableOn_Icc.mono_set (by
          intro x hx; constructor <;> linarith [hx.1, hx.2, hbpos, hbr, har, hab]))
        (hint_exp.const_mul _) measurableSet_Ioc
      intro t ht
      have htpos : 0 < t := lt_trans hbpos ht.1
      have h1 : t ^ (σ - 3) ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) :=
        Real.rpow_le_rpow_of_nonpos hbpos ht.1.le (by linarith)
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hexp_le := exp_integral_Ioc_le_m8x4 C ((3 / 4 : ℝ) * r) r hC hbr.le
    have hconst : (∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
          ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t)) =
        ((3 / 4 : ℝ) * r) ^ (σ - 3) *
          ∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r, Real.exp (C * t) :=
      MeasureTheory.integral_const_mul _ _
    have hbase : ((3 / 4 : ℝ) * r) ^ (σ - 3) ≤ (64 / 27 : ℝ) * r ^ (σ - 3) := by
      have h2 : ((3 / 4 : ℝ) * r) ^ (σ - 3) =
          (3 / 4 : ℝ) ^ (σ - 3) * r ^ (σ - 3) := Real.mul_rpow (by norm_num) hr.le
      have h3 : (3 / 4 : ℝ) ^ (σ - 3) ≤ (64 / 27 : ℝ) := by
        rw [← h34]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
          (by linarith : (-3 : ℝ) ≤ σ - 3)
      rw [h2]
      exact mul_le_mul_of_nonneg_right h3 (rpow_nonneg hr.le _)
    calc
      (∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
          t ^ (σ - 3) * Real.exp (C * t)) ≤
          ∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
            ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t) := hmono
      _ = ((3 / 4 : ℝ) * r) ^ (σ - 3) *
            ∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r, Real.exp (C * t) := hconst
      _ ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) * (Real.exp (C * r) / C) :=
        mul_le_mul_of_nonneg_left hexp_le (rpow_nonneg hbpos.le _)
      _ ≤ ((64 / 27 : ℝ) * r ^ (σ - 3)) * (Real.exp (C * r) / C) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by
        have hpow : r ^ (σ - 3) * r = r ^ (σ - 2) := by
          rw [show σ - 2 = (σ - 3) + 1 by ring, Real.rpow_add_one hr.ne' (σ - 3)]
        calc
          ((64 / 27 : ℝ) * r ^ (σ - 3)) * (Real.exp (C * r) / C) =
              ((64 / 27 : ℝ) * (r ^ (σ - 3) * r)) *
                (Real.exp (C * r) / (C * r)) := by
            field_simp [hr.ne'] <;> ring
          _ = ((64 / 27 : ℝ) * r ^ (σ - 2)) *
                (Real.exp (C * r) / (C * r)) := by rw [hpow]
          _ = (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by ring
  by_cases hab : a < (3 / 4 : ℝ) * r
  · have hsubset1 : Set.Ioc a ((3 / 4 : ℝ) * r) ⊆ Set.Ioc a r := by
      intro x hx
      exact ⟨hx.1, (lt_of_le_of_lt hx.2 hbr).le⟩
    have hsubset2 : Set.Ioc ((3 / 4 : ℝ) * r) r ⊆ Set.Ioc a r := by
      intro x hx
      exact ⟨lt_trans hab hx.1, hx.2⟩
    have hint1 := hint_ar.mono_set hsubset1
    have hint2 := hint_ar.mono_set hsubset2
    have hdisj : Disjoint (Set.Ioc a ((3 / 4 : ℝ) * r))
        (Set.Ioc ((3 / 4 : ℝ) * r) r) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    have hsplit : (∫ t : ℝ in Set.Ioc a r,
        t ^ (σ - 3) * Real.exp (C * t)) =
        (∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
          t ^ (σ - 3) * Real.exp (C * t)) +
        (∫ t : ℝ in Set.Ioc ((3 / 4 : ℝ) * r) r,
          t ^ (σ - 3) * Real.exp (C * t)) := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc hab.le hbr.le]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2
    rw [hsplit]
    have hlower : (∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
        t ^ (σ - 3) * Real.exp (C * t)) ≤
        Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (σ - 2) := by
      have hcont1 : ContinuousOn (fun t : ℝ => t ^ (σ - 3))
          (Set.Icc a ((3 / 4 : ℝ) * r)) := by
        intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
        exact (Real.continuousAt_rpow_const x (σ - 3) (Or.inl hxpos.ne')).continuousWithinAt
      have hint_pow1 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (σ - 3))
          (Set.Ioc a ((3 / 4 : ℝ) * r)) :=
        hcont1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hmono1 : (∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
          t ^ (σ - 3) * Real.exp (C * t)) ≤
          ∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
            Real.exp ((3 / 4 : ℝ) * (C * r)) * t ^ (σ - 3) := by
        apply MeasureTheory.setIntegral_mono_on hint1 (hint_pow1.const_mul _) measurableSet_Ioc
        intro t ht
        have htpos : 0 < t := lt_trans ha ht.1
        have hexp_le : Real.exp (C * t) ≤ Real.exp ((3 / 4 : ℝ) * (C * r)) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left ht.2 hC.le
          linarith [show C * ((3 / 4 : ℝ) * r) = (3 / 4 : ℝ) * (C * r) by ring]
        calc
          t ^ (σ - 3) * Real.exp (C * t) =
              Real.exp (C * t) * t ^ (σ - 3) := by ring
          _ ≤ Real.exp ((3 / 4 : ℝ) * (C * r)) * t ^ (σ - 3) :=
            mul_le_mul_of_nonneg_right hexp_le (rpow_nonneg htpos.le _)
      have hpow_int := rpow_integral_Ioc_m8x4 (p := σ - 3) hp ha hab.le
      have hpow_le : (∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r), t ^ (σ - 3)) ≤
          a ^ (σ - 2) := by
        rw [hpow_int]
        have hp2 : (σ - 3) + 1 = σ - 2 := by ring
        rw [hp2]
        have hap0 : 0 ≤ a ^ (σ - 2) := rpow_nonneg ha.le _
        have hbp0 : 0 ≤ ((3 / 4 : ℝ) * r) ^ (σ - 2) := rpow_nonneg hb0.le _
        have hrat : σ - 2 ≠ 0 := by linarith
        have hrat2 : 2 - σ ≠ 0 := by linarith
        have heq : (((3 / 4 : ℝ) * r) ^ (σ - 2) - a ^ (σ - 2)) / (σ - 2) =
            (a ^ (σ - 2) - ((3 / 4 : ℝ) * r) ^ (σ - 2)) / (2 - σ) := by
          field_simp [hrat, hrat2] <;> ring
        rw [heq, div_le_iff₀ (show 0 < 2 - σ by linarith)]
        have hmul : a ^ (σ - 2) * (2 - σ) =
            a ^ (σ - 2) + a ^ (σ - 2) * (1 - σ) := by ring
        rw [hmul]
        have hnn : 0 ≤ a ^ (σ - 2) * (1 - σ) := mul_nonneg hap0 (by linarith)
        linarith
      calc
        (∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
            t ^ (σ - 3) * Real.exp (C * t)) ≤
            ∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r),
              Real.exp ((3 / 4 : ℝ) * (C * r)) * t ^ (σ - 3) := hmono1
        _ = Real.exp ((3 / 4 : ℝ) * (C * r)) *
              ∫ t : ℝ in Set.Ioc a ((3 / 4 : ℝ) * r), t ^ (σ - 3) :=
          MeasureTheory.integral_const_mul _ _
        _ ≤ Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (σ - 2) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le
    linarith [hupper hab, hlower]
  · push_neg at hab
    have hupper' : (∫ t : ℝ in Set.Ioc a r,
        t ^ (σ - 3) * Real.exp (C * t)) ≤
        (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by
      have hmono : (∫ t : ℝ in Set.Ioc a r,
            t ^ (σ - 3) * Real.exp (C * t)) ≤
          ∫ t : ℝ in Set.Ioc a r,
            ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t) := by
        have hint_exp : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (C * t))
            (Set.Ioc a r) :=
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (C * t)).integrableOn_Icc).mono_set
            Set.Ioc_subset_Icc_self
        apply MeasureTheory.setIntegral_mono_on hint_ar (hint_exp.const_mul _) measurableSet_Ioc
        intro t ht
        have htb : (3 / 4 : ℝ) * r ≤ t := le_trans hab ht.1.le
        have h1 : t ^ (σ - 3) ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) :=
          Real.rpow_le_rpow_of_nonpos hbpos htb (by linarith)
        exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have hexp_le := exp_integral_Ioc_le_m8x4 C a r hC har.le
      have hconst : (∫ t : ℝ in Set.Ioc a r,
            ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t)) =
          ((3 / 4 : ℝ) * r) ^ (σ - 3) *
            ∫ t : ℝ in Set.Ioc a r, Real.exp (C * t) :=
        MeasureTheory.integral_const_mul _ _
      have hbase : ((3 / 4 : ℝ) * r) ^ (σ - 3) ≤ (64 / 27 : ℝ) * r ^ (σ - 3) := by
        have h2 : ((3 / 4 : ℝ) * r) ^ (σ - 3) =
            (3 / 4 : ℝ) ^ (σ - 3) * r ^ (σ - 3) := Real.mul_rpow (by norm_num) hr.le
        have h3 : (3 / 4 : ℝ) ^ (σ - 3) ≤ (64 / 27 : ℝ) := by
          rw [← h34]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (by linarith : (-3 : ℝ) ≤ σ - 3)
        rw [h2]
        exact mul_le_mul_of_nonneg_right h3 (rpow_nonneg hr.le _)
      calc
        (∫ t : ℝ in Set.Ioc a r, t ^ (σ - 3) * Real.exp (C * t)) ≤
            ∫ t : ℝ in Set.Ioc a r,
              ((3 / 4 : ℝ) * r) ^ (σ - 3) * Real.exp (C * t) := hmono
        _ = ((3 / 4 : ℝ) * r) ^ (σ - 3) *
              ∫ t : ℝ in Set.Ioc a r, Real.exp (C * t) := hconst
        _ ≤ ((3 / 4 : ℝ) * r) ^ (σ - 3) * (Real.exp (C * r) / C) :=
          mul_le_mul_of_nonneg_left hexp_le (rpow_nonneg hbpos.le _)
        _ ≤ ((64 / 27 : ℝ) * r ^ (σ - 3)) * (Real.exp (C * r) / C) :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
        _ = (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by
          have hpow : r ^ (σ - 3) * r = r ^ (σ - 2) := by
            rw [show σ - 2 = (σ - 3) + 1 by ring, Real.rpow_add_one hr.ne' (σ - 3)]
          calc
            ((64 / 27 : ℝ) * r ^ (σ - 3)) * (Real.exp (C * r) / C) =
                ((64 / 27 : ℝ) * (r ^ (σ - 3) * r)) *
                  (Real.exp (C * r) / (C * r)) := by
              field_simp [hr.ne']
            _ = ((64 / 27 : ℝ) * r ^ (σ - 2)) *
                  (Real.exp (C * r) / (C * r)) := by rw [hpow]
            _ = (64 / 27 : ℝ) * r ^ (σ - 2) * Real.exp (C * r) / (C * r) := by ring
    have hlow_nonneg : 0 ≤ Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (σ - 2) := by positivity
    linarith [hupper', hlow_nonneg]


private theorem w0_norm_m8x4 :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))‖ = 1 := by
  have h := s95_norm_rot_base_cpow (1 : ℂ)
  simpa using h

private theorem coeff_norm_m8x4 (δ : ℝ) :
    ‖(2 * π * Complex.I * δ) * (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))‖ =
      2 * π * |δ| := by
  rw [norm_mul, w0_norm_m8x4, mul_one]
  have hcoe : (2 * π * Complex.I * δ : ℂ) = ((2 * π * δ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hcoe, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_mul, abs_of_pos Real.pi_pos]
  norm_num

private theorem rotatedKernel_integrableOn_Ioc_m8x4 (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hτ : 0 < s.im) (hr : 0 < r) :
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Ioc (0 : ℝ) r) := by
  let w0 : ℂ := (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))
  let wray : ℂ := LeanLab.HelfgottMajor.Decomp639Contour.rayDirection s.im
  have hwray : wray = w0 := by
    dsimp [wray, w0]
    exact rayDirection_eq_w0_m8x4 s.im hτ
  have hker : MeasureTheory.IntegrableOn (fun t : ℝ =>
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (t * wray) * wray)
      (Set.Ioo (0 : ℝ) r) :=
    LeanLab.HelfgottMajor.Decomp639Contour.ray_kernel_integrable δ s.im s r hσ0 hr
  have h1 : MeasureTheory.IntegrableOn (fun t : ℝ =>
      w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Ioo (0 : ℝ) r) := by
    apply hker.congr_fun _ measurableSet_Ioo
    intro t ht
    have h := w0_mul_rotatedKernel_eq_contour_m8x4 δ s t ht.1
    dsimp [w0, wray]
    rw [rayDirection_eq_w0_m8x4 s.im hτ]
    exact h.symm
  have hw0s_ne : w0 ^ s ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    exact Or.inl (by dsimp [w0]; exact w0_ne_m8x4)
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ =>
      (w0 ^ s)⁻¹ * (w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t))
      (Set.Ioo (0 : ℝ) r) := h1.const_mul (w0 ^ s)⁻¹
  have h3 : MeasureTheory.IntegrableOn (fun t : ℝ =>
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Ioo (0 : ℝ) r) := by
    apply h2.congr_fun _ measurableSet_Ioo
    intro t _
    field_simp [hw0s_ne] <;> ring
  exact (_root_.integrableOn_Ioc_iff_integrableOn_Ioo
    (f := fun t : ℝ => LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
    (a := (0 : ℝ)) (b := r)).mpr h3

private theorem rpow_sub_one_eq_m8x4 {x y : ℝ} (hx : 0 < x) :
    x ^ (y - 1) = x ^ y / x := by
  simpa using Real.rpow_sub hx y 1

private theorem rpow_sub_two_eq_m8x4 {x y : ℝ} (hx : 0 < x) :
    x ^ (y - 2) = x ^ y / x ^ 2 := by
  simpa using Real.rpow_sub hx y 2

private theorem qderiv_norm_le_m8x4 (δ : ℝ) (s : ℂ) (w : ℂ) (t : ℝ)
    (ht : 0 < t)
    (hwn : ‖w ^ s‖ = Real.exp (-(π / 4) * s.im))
    (hlb : t / 2 ≤ ‖-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w‖) :
    ‖(((w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) *
          (-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w) -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))) /
      ((-(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w) ^ 2))‖ ≤
      Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) * t ^ (s.re - 3) := by
  let den : ℂ := -(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w
  have hdenpos : 0 < ‖den‖ := by
    have : 0 < t / 2 := by positivity
    linarith
  have hdenne : den ≠ 0 := norm_ne_zero_iff.mp hdenpos.ne'
  have hnorm_num' : ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ =
      Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * t ^ (s.re - 2) := by
    rw [norm_mul, norm_mul, hwn]
    have hr : (s - 2).re = s.re - 2 := by simp
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht (s - 2), hr]
    ring
  have hnorm_num : ‖w ^ s * (t : ℂ) ^ (s - 1)‖ =
      Real.exp (-(π / 4) * s.im) * t ^ (s.re - 1) := by
    rw [norm_mul, hwn, Complex.norm_cpow_eq_rpow_re_of_pos ht (s - 1)]
    have hr : (s - 1).re = s.re - 1 := by simp
    rw [hr]
  have hmul : ‖(w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))‖ ≤
      ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ * ‖den‖ +
        ‖w ^ s * (t : ℂ) ^ (s - 1)‖ := by
    have h1 := norm_sub_le ((w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den)
      ((w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I)))
    have h2 : ‖(w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))‖ =
        ‖w ^ s * (t : ℂ) ^ (s - 1)‖ := by
      rw [norm_mul, norm_neg, Complex.norm_I, mul_one]
    have h3 : ‖(w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den‖ =
        ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ * ‖den‖ := norm_mul _ _
    rwa [h3, h2] at h1
  have hqnorm : ‖(((w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))) / den ^ 2)‖ =
      ‖(w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))‖ / ‖den‖ ^ 2 := by
    rw [norm_div, norm_pow]
  rw [hqnorm]
  have hinv : 1 / ‖den‖ ≤ 2 / t := by
    rw [div_le_div_iff₀ hdenpos ht]
    linarith
  have hinv2 : 1 / ‖den‖ ^ 2 ≤ 4 / t ^ 2 := by
    have hden2pos : 0 < ‖den‖ ^ 2 := by positivity
    rw [div_le_div_iff₀ hden2pos (by positivity)]
    have : t ^ 2 ≤ 4 * ‖den‖ ^ 2 := by nlinarith
    linarith
  have hsplit : ‖(w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))‖ / ‖den‖ ^ 2 ≤
      (‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ * ‖den‖ +
        ‖w ^ s * (t : ℂ) ^ (s - 1)‖) / ‖den‖ ^ 2 :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hregroup :
      (‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ * ‖den‖ +
        ‖w ^ s * (t : ℂ) ^ (s - 1)‖) / ‖den‖ ^ 2 =
      ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ / ‖den‖ +
        ‖w ^ s * (t : ℂ) ^ (s - 1)‖ / ‖den‖ ^ 2 := by
    field_simp [hdenpos.ne'] <;> ring
  have hterm1 : ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ / ‖den‖ ≤
      Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * (2 * t ^ (s.re - 3)) := by
    rw [hnorm_num']
    calc
      Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * t ^ (s.re - 2) / ‖den‖ =
          (Real.exp (-(π / 4) * s.im) * ‖s - 1‖) * (t ^ (s.re - 2) / ‖den‖) := by ring
      _ ≤ (Real.exp (-(π / 4) * s.im) * ‖s - 1‖) *
          (t ^ (s.re - 2) * (2 / t)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv (rpow_nonneg ht.le _)
      _ = Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * (2 * t ^ (s.re - 3)) := by
        have hpow : t ^ (s.re - 2) / t = t ^ (s.re - 3) := by
          simpa [show s.re - 2 - 1 = s.re - 3 by ring]
            using (rpow_sub_one_eq_m8x4 ht (y := s.re - 2)).symm
        calc
          (Real.exp (-(π / 4) * s.im) * ‖s - 1‖) *
              (t ^ (s.re - 2) * (2 / t)) =
              (Real.exp (-(π / 4) * s.im) * ‖s - 1‖) *
                (2 * (t ^ (s.re - 2) / t)) := by ring
          _ = (Real.exp (-(π / 4) * s.im) * ‖s - 1‖) *
                (2 * t ^ (s.re - 3)) := by rw [hpow]
          _ = Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * (2 * t ^ (s.re - 3)) := by ring
  have hterm2 : ‖w ^ s * (t : ℂ) ^ (s - 1)‖ / ‖den‖ ^ 2 ≤
      Real.exp (-(π / 4) * s.im) * (4 * t ^ (s.re - 3)) := by
    rw [hnorm_num]
    calc
      Real.exp (-(π / 4) * s.im) * t ^ (s.re - 1) / ‖den‖ ^ 2 =
          Real.exp (-(π / 4) * s.im) * (t ^ (s.re - 1) / ‖den‖ ^ 2) := by ring
      _ ≤ Real.exp (-(π / 4) * s.im) * (t ^ (s.re - 1) * (4 / t ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv2 (rpow_nonneg ht.le _)
      _ = Real.exp (-(π / 4) * s.im) * (4 * t ^ (s.re - 3)) := by
        congr 1
        have hpow : t ^ (s.re - 1) / t ^ 2 = t ^ (s.re - 3) := by
          simpa [show s.re - 1 - 2 = s.re - 3 by ring]
            using (rpow_sub_two_eq_m8x4 ht (y := s.re - 1)).symm
        rw [← hpow]
        field_simp [ht.ne'] <;> ring
  calc
    ‖(w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den -
        (w ^ s * (t : ℂ) ^ (s - 1)) * (-(Complex.I))‖ / ‖den‖ ^ 2 ≤
        (‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ * ‖den‖ +
          ‖w ^ s * (t : ℂ) ^ (s - 1)‖) / ‖den‖ ^ 2 := hsplit
    _ = ‖w ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))‖ / ‖den‖ +
          ‖w ^ s * (t : ℂ) ^ (s - 1)‖ / ‖den‖ ^ 2 := hregroup
    _ ≤ Real.exp (-(π / 4) * s.im) * ‖s - 1‖ * (2 * t ^ (s.re - 3)) +
          Real.exp (-(π / 4) * s.im) * (4 * t ^ (s.re - 3)) :=
      add_le_add hterm1 hterm2
    _ = Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) * t ^ (s.re - 3) := by ring


private theorem exp_neg_three_halves_le_m8x4 : Real.exp (-(3 / 2 : ℝ)) ≤ 1 / 3 := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2)]
  have h3 : (3 : ℝ) ≤ Real.exp (3 / 2) := by
    calc
      (3 : ℝ) = 2 * (3 / 2) := by norm_num
      _ ≤ Real.exp 1 * Real.exp (1 / 2) := mul_le_mul h1 h2 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp (1 + 1 / 2) := by rw [Real.exp_add]
      _ = Real.exp (3 / 2) := by norm_num
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3
  simpa [one_div] using hinv

private theorem exp_neg_fifteen_le_m8x4 : Real.exp (-(15 : ℝ)) ≤ 1 / 16 := by
  have h1 : (16 : ℝ) ≤ Real.exp 15 := by linarith [Real.add_one_le_exp 15]
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 16) h1
  simpa [one_div] using hinv

private theorem exp_neg_seven_half_le_m8x4 : Real.exp (-(15 / 2 : ℝ)) ≤ 1 / 128 := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he7 : (128 : ℝ) ≤ Real.exp 7 := by
    calc
      (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he1 7
      _ = Real.exp (7 * 1) := (Real.exp_nat_mul 1 7).symm
      _ = Real.exp 7 := by norm_num
  have he75 : (128 : ℝ) ≤ Real.exp (15 / 2) := by
    have hpos : (1 : ℝ) ≤ Real.exp (1 / 2) := Real.one_le_exp (by norm_num)
    have hmul := mul_le_mul he7 hpos (by norm_num) (Real.exp_pos _).le
    calc
      (128 : ℝ) = 128 * 1 := by ring
      _ ≤ Real.exp 7 * Real.exp (1 / 2) := hmul
      _ = Real.exp (7 + 1 / 2) := by rw [Real.exp_add]
      _ = Real.exp (15 / 2) := by norm_num
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 128) he75
  simpa [one_div] using hinv

private theorem a_rpow_sub_two_le_m8x4 {σ τ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hτ : 0 < τ) :
    ((19 / 20 : ℝ) * Real.sqrt τ) ^ (σ - 2) ≤ (4 / 3 : ℝ) * τ ^ (σ / 2 - 1) := by
  rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg τ)]
  have hbase : (19 / 20 : ℝ) ^ (σ - 2) ≤ (4 / 3 : ℝ) := by
    have h1 : (19 / 20 : ℝ) ^ (σ - 2) ≤ (19 / 20 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith : (-2 : ℝ) ≤ σ - 2)
    have h2 : (19 / 20 : ℝ) ^ (-2 : ℝ) = (400 / 361 : ℝ) := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 19 / 20) (2 : ℝ)]
      norm_num
    have h3 : (400 / 361 : ℝ) ≤ 4 / 3 := by norm_num
    linarith
  have hsqrtpow : (Real.sqrt τ) ^ (σ - 2) = τ ^ (σ / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    congr 1
    ring
  rw [hsqrtpow]
  exact mul_le_mul_of_nonneg_right hbase (rpow_nonneg hτ.le _)

private theorem r_rpow_sub_two_le_m8x4 {σ τ r : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hτ : 0 < τ) (hrs : Real.sqrt τ < r) :
    r ^ (σ - 2) ≤ τ ^ (σ / 2 - 1) := by
  have hsqrtpos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have h1 : r ^ (σ - 2) ≤ (Real.sqrt τ) ^ (σ - 2) :=
    Real.rpow_le_rpow_of_nonpos hsqrtpos hrs.le (by linarith)
  have h2 : (Real.sqrt τ) ^ (σ - 2) = τ ^ (σ / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.le]
    congr 1
    ring
  linarith

private theorem norm_sub_one_le_m8x4 (s : ℂ) (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1)
    (hτ : 0 ≤ s.im) : ‖s - 1‖ ≤ s.im + 1 := by
  have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
  have hre : (s - 1).re = s.re - 1 := by simp
  have him : (s - 1).im = s.im := by simp
  rw [hre, him] at h
  have hre_le : |s.re - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have him_eq : |s.im| = s.im := abs_of_nonneg hτ
  linarith


set_option maxHeartbeats 1000000 in
private theorem ray_tail_bound_m8x4 (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ s.im) (hδ : δ < 0)
    (hrs : Real.sqrt s.im < r)
    (hphase : 0.4798 * s.im + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * s.im) :
    ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc ((19 / 20 : ℝ) * Real.sqrt s.im) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      (3 / 5 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
  rw [← MeasureTheory.integral_const_mul]
  let w0 : ℂ := (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ))
  have hw0pow : ‖w0 ^ s‖ = Real.exp (-(π / 4) * s.im) := by
    dsimp [w0]
    exact s95_norm_rot_base_cpow s
  have hw0sq : w0 ^ 2 = Complex.I := by
    dsimp [w0]
    exact w0_sq_m8x4
  have hτpos : 0 < s.im := by linarith
  have hsqrtpos : 0 < Real.sqrt s.im := Real.sqrt_pos.mpr hτpos
  let a : ℝ := (19 / 20 : ℝ) * Real.sqrt s.im
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_sqrt : a < Real.sqrt s.im := by dsimp [a]; nlinarith
  have har : a < r := lt_trans ha_sqrt hrs
  have hrpos : 0 < r := lt_trans ha har
  let C : ℝ := 2 * π * |δ| / Real.sqrt 2
  have hCpos : 0 < C := by
    dsimp [C]
    have hδabs : 0 < |δ| := abs_pos.mpr hδ.ne
    positivity
  have hCphase : C * r ≤ (π / 4 - 0.4798) * s.im := by
    have h := hphase
    dsimp [C]
    linarith [show 2 * π * |δ| * r / Real.sqrt 2 = (2 * π * |δ| / Real.sqrt 2) * r by ring]
  have hbeta_pos : 0 < π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
  have hℓa : 2 * π * |δ| ≤ a / 2 := by
    have hC_le : C ≤ (π / 4 - 0.4798) * Real.sqrt s.im := by
      have h1 : C * Real.sqrt s.im ≤ C * r :=
        mul_le_mul_of_nonneg_left hrs.le hCpos.le
      have h2 : (π / 4 - 0.4798) * s.im =
          ((π / 4 - 0.4798) * Real.sqrt s.im) * Real.sqrt s.im := by
        rw [mul_assoc, Real.mul_self_sqrt hτpos.le]
      have h3 : C * Real.sqrt s.im ≤
          ((π / 4 - 0.4798) * Real.sqrt s.im) * Real.sqrt s.im := by
        rw [← h2]
        exact h1.trans hCphase
      exact le_of_mul_le_mul_right h3 hsqrtpos
    have hℓ_eq : 2 * π * |δ| = Real.sqrt 2 * C := by
      dsimp [C]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [hs2] <;> ring
    have hbeta_lt : π / 4 - 0.4798 < 31 / 100 := by linarith [Real.pi_lt_d2]
    have hsqrt2_lt : Real.sqrt 2 < 142 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hprod : Real.sqrt 2 * (π / 4 - 0.4798) < (19 : ℝ) / 40 := by
      have h1 : Real.sqrt 2 * (π / 4 - 0.4798) <
          (142 / 100 : ℝ) * (π / 4 - 0.4798) :=
        mul_lt_mul_of_pos_right hsqrt2_lt hbeta_pos
      have h2 : (142 / 100 : ℝ) * (π / 4 - 0.4798) <
          (142 / 100 : ℝ) * (31 / 100) :=
        mul_lt_mul_of_pos_left hbeta_lt (by norm_num)
      norm_num at h2 ⊢
      linarith
    calc
      2 * π * |δ| = Real.sqrt 2 * C := hℓ_eq
      _ ≤ Real.sqrt 2 * ((π / 4 - 0.4798) * Real.sqrt s.im) :=
        mul_le_mul_of_nonneg_left hC_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * (π / 4 - 0.4798)) * Real.sqrt s.im := by ring
      _ ≤ (19 / 40 : ℝ) * Real.sqrt s.im :=
        mul_le_mul_of_nonneg_right hprod.le hsqrtpos.le
      _ = a / 2 := by dsimp [a]; ring
  let H : ℝ → ℂ := fun t =>
    -(((t : ℂ) * w0) ^ 2) / 2 + 2 * π * Complex.I * δ * ((t : ℂ) * w0)
  let den : ℝ → ℂ := fun t => -(Complex.I) * (t : ℂ) + 2 * π * Complex.I * δ * w0
  let num : ℝ → ℂ := fun t => w0 ^ s * (t : ℂ) ^ (s - 1)
  let q : ℝ → ℂ := fun t => num t / den t
  let qderiv : ℝ → ℂ := fun t =>
    ((w0 ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den t - num t * (-(Complex.I))) /
      (den t) ^ 2
  let F : ℝ → ℂ := fun t => q t * Complex.exp (H t)
  have hrot_eq : ∀ t : ℝ, 0 < t →
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t =
        (t : ℂ) ^ (s - 1) * Complex.exp (H t) := by
    intro t _ht
    dsimp [H, w0]
    exact rotatedKernel_eq_exp_m8x4 δ s t
  have hHnorm : ∀ t : ℝ, 0 < t → ‖Complex.exp (H t)‖ = Real.exp (C * t) := by
    intro t ht
    have h := norm_exp_H_m8x4 δ t hδ ht
    have hexp_eq : 2 * π * |δ| * t / Real.sqrt 2 = C * t := by dsimp [C]; ring
    rw [hexp_eq] at h
    simpa [H, w0] using h
  have hden_lb : ∀ t : ℝ, a ≤ t → t / 2 ≤ ‖den t‖ := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht
    have htri : ‖(-(Complex.I)) * (t : ℂ)‖ - ‖(2 * π * Complex.I * δ) * w0‖ ≤
        ‖den t‖ := by
      dsimp [den]
      have h := norm_sub_norm_le ((-(Complex.I)) * (t : ℂ))
        (-((2 * π * Complex.I * δ) * w0))
      rw [norm_neg, sub_neg_eq_add] at h
      exact h
    have hA : ‖(-(Complex.I)) * (t : ℂ)‖ = t := by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos htpos]
    have hB : ‖(2 * π * Complex.I * δ) * w0‖ = 2 * π * |δ| := by
      dsimp [w0]
      exact coeff_norm_m8x4 δ
    rw [hA, hB] at htri
    linarith
  have hden_ne_icc : ∀ t ∈ Set.Icc a r, den t ≠ 0 := by
    intro t ht
    have hlb := hden_lb t ht.1
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    intro hzero
    rw [hzero, norm_zero] at hlb
    linarith
  have hcont_rot : ContinuousOn (fun t : ℝ =>
      LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Icc a r) := by
    unfold LeanLab.HelfgottMajor.Decomp511b.rotatedKernel
    have hpow : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1)) (Set.Icc a r) := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 1)
        (Or.inr htpos.ne')).continuousWithinAt
    apply hpow.mul
    apply ContinuousOn.cexp
    fun_prop
  have hcont_H : ContinuousOn H (Set.Icc a r) := by dsimp [H]; fun_prop
  have hcont_num : ContinuousOn num (Set.Icc a r) := by
    dsimp [num]
    apply ContinuousOn.mul continuousOn_const
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (Or.inr htpos.ne')).continuousWithinAt
  have hcont_den : ContinuousOn den (Set.Icc a r) := by dsimp [den]; fun_prop
  have hcont_q : ContinuousOn q (Set.Icc a r) := by
    dsimp [q]
    exact hcont_num.div hcont_den hden_ne_icc
  have hcont_F : ContinuousOn F (Set.Icc a r) := by
    dsimp [F]
    exact hcont_q.mul hcont_H.cexp
  have hcont_qderiv : ContinuousOn qderiv (Set.Icc a r) := by
    have hpow2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 2)) (Set.Icc a r) := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le ha ht.1
      exact (Complex.continuousAt_ofReal_cpow_const t (s - 2)
        (Or.inr htpos.ne')).continuousWithinAt
    have h1 : ContinuousOn
        (fun t : ℝ => w0 ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) (Set.Icc a r) :=
      continuousOn_const.mul (continuousOn_const.mul hpow2)
    have h2 : ContinuousOn
        (fun t : ℝ => (w0 ^ s * ((s - 1) * (t : ℂ) ^ (s - 2))) * den t)
        (Set.Icc a r) := h1.mul hcont_den
    have h3 : ContinuousOn (fun t : ℝ => num t * (-(Complex.I))) (Set.Icc a r) :=
      hcont_num.mul continuousOn_const
    have h4 : ContinuousOn (fun t : ℝ => (den t) ^ 2) (Set.Icc a r) :=
      hcont_den.pow 2
    have h4ne : ∀ t ∈ Set.Icc a r, (den t) ^ 2 ≠ 0 := by
      intro t ht
      exact pow_ne_zero 2 (hden_ne_icc t ht)
    dsimp [qderiv]
    exact (h2.sub h3).div h4 h4ne
  have hcont_qdexp : ContinuousOn
      (fun t : ℝ => qderiv t * Complex.exp (H t)) (Set.Icc a r) :=
    hcont_qderiv.mul hcont_H.cexp
  have hcont_wsrot : ContinuousOn
      (fun t : ℝ => w0 ^ s *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Icc a r) := continuousOn_const.mul hcont_rot
  have hcont_deriv : ContinuousOn
      (fun t : ℝ => qderiv t * Complex.exp (H t) +
        w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.Icc a r) := hcont_qdexp.add hcont_wsrot
  have hQderiv : ∀ t ∈ Set.Ioo a r,
      HasDerivAt F (qderiv t * Complex.exp (H t) +
        w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) t := by
    intro t ht
    have htpos : 0 < t := lt_trans ha ht.1
    have hden_t : den t ≠ 0 := hden_ne_icc t (Set.Ioo_subset_Icc_self ht)
    have hq0 := hasDerivAt_q_m8x4 δ s w0 t htpos hden_t
    have hq' : HasDerivAt q (qderiv t) t := by
      dsimp [q, qderiv, num, den]
      exact hq0
    have hHd := hasDerivAt_H_m8x4 δ w0 hw0sq t
    have hprod := hq'.mul hHd.cexp
    have hqden : q t * den t = num t := by
      dsimp [q]
      field_simp [hden_t] <;> ring
    have hsecond : q t * (den t * Complex.exp (H t)) =
        w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t := by
      calc
        q t * (den t * Complex.exp (H t)) = (q t * den t) * Complex.exp (H t) := by ring
        _ = num t * Complex.exp (H t) := by rw [hqden]
        _ = w0 ^ s * ((t : ℂ) ^ (s - 1) * Complex.exp (H t)) := by dsimp [num]; ring
        _ = w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t := by
          rw [hrot_eq t htpos]
    have hprod' : HasDerivAt F (qderiv t * Complex.exp (H t) +
        q t * (Complex.exp (H t) * den t)) t := hprod
    rw [show q t * (Complex.exp (H t) * den t) =
        q t * (den t * Complex.exp (H t)) by ring, hsecond] at hprod'
    exact hprod'
  have hcont_deriv_u : ContinuousOn
      (fun t : ℝ => qderiv t * Complex.exp (H t) +
        w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
      (Set.uIcc a r) := by
    rwa [Set.uIcc_of_le har.le]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le har.le hcont_F
      hQderiv hcont_deriv_u.intervalIntegrable
  have hFTC_ioc : (∫ t : ℝ in Set.Ioc a r,
      (qderiv t * Complex.exp (H t) +
        w0 ^ s * LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)) =
      F r - F a := by
    rw [← intervalIntegral.integral_of_le har.le]
    exact hFTC
  have hint_qdexp : MeasureTheory.IntegrableOn
      (fun t : ℝ => qderiv t * Complex.exp (H t)) (Set.Ioc a r) :=
    hcont_qdexp.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hint_wsrot : MeasureTheory.IntegrableOn
      (fun t : ℝ => w0 ^ s *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) (Set.Ioc a r) :=
    hcont_wsrot.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hft : (∫ t : ℝ in Set.Ioc a r, w0 ^ s *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) =
      (F r - F a) - ∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t) := by
    have h := hFTC_ioc
    have hsplit := MeasureTheory.integral_add hint_qdexp hint_wsrot
    rw [hsplit] at h
    linear_combination h
  have hsum_norm : ‖∫ t : ℝ in Set.Ioc a r, w0 ^ s *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t‖ ≤
      ‖F r‖ + ‖F a‖ + ‖∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t)‖ := by
    rw [hft]
    have h1 := norm_sub_le (F r - F a) (∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t))
    have h2 := norm_sub_le (F r) (F a)
    linarith [norm_nonneg (∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t))]
  have hFr : ‖F r‖ ≤ (1 / 50 : ℝ) * s.im ^ (s.re / 2) *
      Real.exp (-0.4798 * s.im) := by
    have hdenr := hden_lb r (le_of_lt har)
    have hqr_norm : ‖q r‖ ≤ 2 * Real.exp (-(π / 4) * s.im) * r ^ (s.re - 2) := by
      have hdenpos : 0 < ‖den r‖ := by linarith
      have hnum_norm : ‖num r‖ = Real.exp (-(π / 4) * s.im) * r ^ (s.re - 1) := by
        dsimp [num]
        rw [norm_mul, hw0pow, Complex.norm_cpow_eq_rpow_re_of_pos hrpos (s - 1)]
        have hrexp : (s - 1).re = s.re - 1 := by simp
        rw [hrexp]
      have hinv : 1 / ‖den r‖ ≤ 2 / r := by
        rw [div_le_div_iff₀ hdenpos hrpos]
        linarith
      rw [show q r = num r / den r by rfl, norm_div, hnum_norm]
      calc
        Real.exp (-(π / 4) * s.im) * r ^ (s.re - 1) / ‖den r‖ =
            Real.exp (-(π / 4) * s.im) * (r ^ (s.re - 1) / ‖den r‖) := by ring
        _ ≤ Real.exp (-(π / 4) * s.im) * (r ^ (s.re - 1) * (2 / r)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have hmul := mul_le_mul_of_nonneg_left hinv (rpow_nonneg hrpos.le (s.re - 1))
          have hEq : r ^ (s.re - 1) / ‖den r‖ =
              r ^ (s.re - 1) * (1 / ‖den r‖) := by simp [div_eq_mul_inv]
          rw [hEq]
          exact hmul
        _ = 2 * Real.exp (-(π / 4) * s.im) * r ^ (s.re - 2) := by
          have hpowdiv : r ^ (s.re - 1) / r = r ^ (s.re - 2) := by
            simpa [show s.re - 1 - 1 = s.re - 2 by ring]
              using (rpow_sub_one_eq_m8x4 hrpos (y := s.re - 1)).symm
          calc
            Real.exp (-(π / 4) * s.im) * (r ^ (s.re - 1) * (2 / r)) =
                2 * Real.exp (-(π / 4) * s.im) * (r ^ (s.re - 1) / r) := by ring
            _ = 2 * Real.exp (-(π / 4) * s.im) * r ^ (s.re - 2) := by rw [hpowdiv]
    have hpow_le : r ^ (s.re - 2) ≤ s.im ^ (s.re / 2 - 1) :=
      r_rpow_sub_two_le_m8x4 hσ0 hσ1 hτpos hrs
    have hdivtau : s.im ^ (s.re / 2 - 1) = s.im ^ (s.re / 2) / s.im :=
      rpow_sub_one_eq_m8x4 hτpos (y := s.re / 2)
    have h2tau : (2 : ℝ) / s.im ≤ 1 / 50 := by
      rw [div_le_iff₀ hτpos]
      nlinarith [ht]
    calc
      ‖F r‖ = ‖q r‖ * ‖Complex.exp (H r)‖ := by dsimp [F]; rw [norm_mul]
      _ ≤ (2 * Real.exp (-(π / 4) * s.im) * r ^ (s.re - 2)) *
          Real.exp (C * r) := by
        exact mul_le_mul hqr_norm (le_of_eq (hHnorm r hrpos)) (norm_nonneg _) (by positivity)
      _ = 2 * Real.exp (-(π / 4) * s.im + C * r) * r ^ (s.re - 2) := by
        calc
          2 * Real.exp (-(π / 4) * s.im) * r ^ (s.re - 2) * Real.exp (C * r) =
              2 * (Real.exp (-(π / 4) * s.im) * Real.exp (C * r)) *
                r ^ (s.re - 2) := by ring
          _ = 2 * Real.exp (-(π / 4) * s.im + C * r) * r ^ (s.re - 2) := by
            rw [Real.exp_add]
      _ ≤ 2 * Real.exp (-0.4798 * s.im) * r ^ (s.re - 2) := by
        have hle : -(π / 4) * s.im + C * r ≤ -0.4798 * s.im := by linarith [hCphase]
        have he := Real.exp_le_exp.mpr hle
        have hrp : 0 ≤ r ^ (s.re - 2) := rpow_nonneg hrpos.le _
        calc
          2 * Real.exp (-(π / 4) * s.im + C * r) * r ^ (s.re - 2) =
              2 * (Real.exp (-(π / 4) * s.im + C * r) * r ^ (s.re - 2)) := by ring
          _ ≤ 2 * (Real.exp (-0.4798 * s.im) * r ^ (s.re - 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hrp) (by norm_num)
          _ = 2 * Real.exp (-0.4798 * s.im) * r ^ (s.re - 2) := by ring
      _ ≤ 2 * Real.exp (-0.4798 * s.im) * s.im ^ (s.re / 2 - 1) := by
        exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 / s.im) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
        rw [hdivtau]
        field_simp [hτpos.ne'] <;> ring
      _ ≤ (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
        have hposE : 0 ≤ s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by positivity
        calc
          (2 / s.im) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) =
              (2 / s.im) * (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) := by ring
          _ ≤ (1 / 50 : ℝ) *
                (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) :=
            mul_le_mul_of_nonneg_right h2tau hposE
          _ = (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by ring
  have hFa : ‖F a‖ ≤ (1 / 50 : ℝ) * s.im ^ (s.re / 2) *
      Real.exp (-0.4798 * s.im) := by
    have hdena := hden_lb a le_rfl
    have hqa_norm : ‖q a‖ ≤ 2 * Real.exp (-(π / 4) * s.im) * a ^ (s.re - 2) := by
      have hdenpos : 0 < ‖den a‖ := by linarith
      have hnum_norm : ‖num a‖ = Real.exp (-(π / 4) * s.im) * a ^ (s.re - 1) := by
        dsimp [num]
        rw [norm_mul, hw0pow, Complex.norm_cpow_eq_rpow_re_of_pos ha (s - 1)]
        have hrexp : (s - 1).re = s.re - 1 := by simp
        rw [hrexp]
      have hinv : 1 / ‖den a‖ ≤ 2 / a := by
        rw [div_le_div_iff₀ hdenpos ha]
        linarith
      rw [show q a = num a / den a by rfl, norm_div, hnum_norm]
      calc
        Real.exp (-(π / 4) * s.im) * a ^ (s.re - 1) / ‖den a‖ =
            Real.exp (-(π / 4) * s.im) * (a ^ (s.re - 1) / ‖den a‖) := by ring
        _ ≤ Real.exp (-(π / 4) * s.im) * (a ^ (s.re - 1) * (2 / a)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          have hmul := mul_le_mul_of_nonneg_left hinv (rpow_nonneg ha.le (s.re - 1))
          have hEq : a ^ (s.re - 1) / ‖den a‖ =
              a ^ (s.re - 1) * (1 / ‖den a‖) := by simp [div_eq_mul_inv]
          rw [hEq]
          exact hmul
        _ = 2 * Real.exp (-(π / 4) * s.im) * a ^ (s.re - 2) := by
          have hpowdiv : a ^ (s.re - 1) / a = a ^ (s.re - 2) := by
            simpa [show s.re - 1 - 1 = s.re - 2 by ring]
              using (rpow_sub_one_eq_m8x4 ha (y := s.re - 1)).symm
          calc
            Real.exp (-(π / 4) * s.im) * (a ^ (s.re - 1) * (2 / a)) =
                2 * Real.exp (-(π / 4) * s.im) * (a ^ (s.re - 1) / a) := by ring
            _ = 2 * Real.exp (-(π / 4) * s.im) * a ^ (s.re - 2) := by rw [hpowdiv]
    have ha_le : a ≤ (19 / 20 : ℝ) * r := by
      dsimp [a]
      nlinarith [hrs.le]
    have hCa_le : C * a ≤ (19 / 20 : ℝ) * ((π / 4 - 0.4798) * s.im) := by
      have h1 := mul_le_mul_of_nonneg_left ha_le hCpos.le
      have h2 : (19 / 20 : ℝ) * (C * r) ≤ (19 / 20 : ℝ) * ((π / 4 - 0.4798) * s.im) :=
        mul_le_mul_of_nonneg_left hCphase (by norm_num)
      calc
        C * a ≤ C * ((19 / 20 : ℝ) * r) := h1
        _ = (19 / 20 : ℝ) * (C * r) := by ring
        _ ≤ _ := h2
    have hbeta_gt : (3 / 10 : ℝ) < π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
    have hsave : (3 / 2 : ℝ) ≤ (π / 4 - 0.4798) * s.im / 20 := by
      have hβ0 : 0 ≤ π / 4 - 0.4798 := hbeta_pos.le
      have hmul0 := mul_le_mul hbeta_gt.le ht (by norm_num) hβ0
      norm_num at hmul0
      have hmul : (π / 4 - 0.4798) * s.im ≥ (3 / 10 : ℝ) * 100 := by linarith
      linarith
    have hexpa : Real.exp (-(π / 4) * s.im + C * a) ≤
        Real.exp (-0.4798 * s.im) * (1 / 3) := by
      have hle : -(π / 4) * s.im + C * a ≤
          -0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20 := by
        have hβpos : 0 ≤ π / 4 - 0.4798 := hbeta_pos.le
        have hCa_le' : C * a ≤ (19 / 20 : ℝ) * ((π / 4 - 0.4798) * s.im) := hCa_le
        linarith [hCa_le']
      have h1 := Real.exp_le_exp.mpr hle
      have h2 : Real.exp (-0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20) =
          Real.exp (-0.4798 * s.im) *
            Real.exp (-((π / 4 - 0.4798) * s.im / 20)) := by
        rw [← Real.exp_add]
        congr 1
      have h3 : Real.exp (-((π / 4 - 0.4798) * s.im / 20)) ≤ 1 / 3 := by
        exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_three_halves_le_m8x4
      calc
        Real.exp (-(π / 4) * s.im + C * a) ≤
            Real.exp (-0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20) := h1
        _ = Real.exp (-0.4798 * s.im) *
            Real.exp (-((π / 4 - 0.4798) * s.im / 20)) := h2
        _ ≤ Real.exp (-0.4798 * s.im) * (1 / 3) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    have ha_pow_le := a_rpow_sub_two_le_m8x4 hσ0 hσ1 hτpos
    have hcoef_final : 2 * (1 / 3 : ℝ) * (4 / 3) / s.im ≤ 1 / 50 := by
      rw [div_le_iff₀ hτpos]
      norm_num
      nlinarith [ht]
    calc
      ‖F a‖ = ‖q a‖ * ‖Complex.exp (H a)‖ := by dsimp [F]; rw [norm_mul]
      _ ≤ (2 * Real.exp (-(π / 4) * s.im) * a ^ (s.re - 2)) *
          Real.exp (C * a) := by
        exact mul_le_mul hqa_norm (le_of_eq (hHnorm a ha)) (norm_nonneg _) (by positivity)
      _ = 2 * Real.exp (-(π / 4) * s.im + C * a) * a ^ (s.re - 2) := by
        calc
          2 * Real.exp (-(π / 4) * s.im) * a ^ (s.re - 2) * Real.exp (C * a) =
              2 * (Real.exp (-(π / 4) * s.im) * Real.exp (C * a)) *
                a ^ (s.re - 2) := by ring
          _ = 2 * Real.exp (-(π / 4) * s.im + C * a) * a ^ (s.re - 2) := by
            rw [Real.exp_add]
      _ ≤ 2 * (Real.exp (-0.4798 * s.im) * (1 / 3)) * a ^ (s.re - 2) := by
        have hstep : Real.exp (-(π / 4) * s.im + C * a) * a ^ (s.re - 2) ≤
            (Real.exp (-0.4798 * s.im) * (1 / 3)) * a ^ (s.re - 2) :=
          mul_le_mul_of_nonneg_right hexpa (rpow_nonneg ha.le _)
        calc
          2 * Real.exp (-(π / 4) * s.im + C * a) * a ^ (s.re - 2) =
              2 * (Real.exp (-(π / 4) * s.im + C * a) * a ^ (s.re - 2)) := by ring
          _ ≤ 2 * ((Real.exp (-0.4798 * s.im) * (1 / 3)) * a ^ (s.re - 2)) :=
            mul_le_mul_of_nonneg_left hstep (by norm_num)
          _ = 2 * (Real.exp (-0.4798 * s.im) * (1 / 3)) * a ^ (s.re - 2) := by ring
      _ ≤ 2 * (Real.exp (-0.4798 * s.im) * (1 / 3)) *
          ((4 / 3 : ℝ) * s.im ^ (s.re / 2 - 1)) :=
        mul_le_mul_of_nonneg_left ha_pow_le (by positivity)
      _ = (2 * (1 / 3 : ℝ) * (4 / 3) / s.im) * s.im ^ (s.re / 2) *
          Real.exp (-0.4798 * s.im) := by
        have hdiv : s.im ^ (s.re / 2 - 1) = s.im ^ (s.re / 2) / s.im :=
          rpow_sub_one_eq_m8x4 hτpos (y := s.re / 2)
        rw [hdiv]
        field_simp [hτpos.ne'] <;> ring
      _ ≤ (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
        have hposE : 0 ≤ s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by positivity
        calc
          (2 * (1 / 3 : ℝ) * (4 / 3) / s.im) * s.im ^ (s.re / 2) *
              Real.exp (-0.4798 * s.im) =
              (2 * (1 / 3 : ℝ) * (4 / 3) / s.im) *
                (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) := by ring
          _ ≤ (1 / 50 : ℝ) *
                (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) :=
            mul_le_mul_of_nonneg_right hcoef_final hposE
          _ = (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by ring
  have hnorm_sm1 : ‖s - 1‖ ≤ s.im + 1 :=
    norm_sub_one_le_m8x4 s hσ0 hσ1 (by linarith)
  have hcoef_bound : 2 * ‖s - 1‖ + 4 ≤ 3 * s.im := by
    linarith [hnorm_sm1]
  have hInt : ‖∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t)‖ ≤
      (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hg_int : MeasureTheory.IntegrableOn (fun t : ℝ =>
        Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
          (t ^ (s.re - 3) * Real.exp (C * t))) (Set.Ioo a r) := by
      have hp3 : ContinuousOn (fun t : ℝ => t ^ (s.re - 3)) (Set.Icc a r) := by
        intro t ht
        have htpos : 0 < t := lt_of_lt_of_le ha ht.1
        exact (Real.continuousAt_rpow_const t (s.re - 3) (Or.inl htpos.ne')).continuousWithinAt
      have hexp_cont : ContinuousOn (fun t : ℝ => Real.exp (C * t)) (Set.Icc a r) := by
        fun_prop
      have hprod_cont : ContinuousOn (fun t : ℝ =>
          t ^ (s.re - 3) * Real.exp (C * t)) (Set.Icc a r) := hp3.mul hexp_cont
      exact ((continuousOn_const.mul continuousOn_const).mul hprod_cont).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    have hpoint : ∀ᵐ t : ℝ ∂MeasureTheory.volume.restrict (Set.Ioo a r),
        ‖qderiv t * Complex.exp (H t)‖ ≤
          Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
            (t ^ (s.re - 3) * Real.exp (C * t)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with t ht
      have htpos : 0 < t := lt_trans ha ht.1
      have hlb := hden_lb t (le_of_lt ht.1)
      have hqdn := qderiv_norm_le_m8x4 δ s w0 t htpos hw0pow hlb
      rw [norm_mul, hHnorm t htpos]
      calc
        ‖qderiv t‖ * Real.exp (C * t) ≤
            (Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
              t ^ (s.re - 3)) * Real.exp (C * t) :=
          mul_le_mul_of_nonneg_right hqdn (Real.exp_pos _).le
        _ = Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
              (t ^ (s.re - 3) * Real.exp (C * t)) := by ring
    have hnorm_int := MeasureTheory.norm_integral_le_of_norm_le hg_int hpoint
    have hconst : (∫ t : ℝ in Set.Ioo a r,
        Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
          (t ^ (s.re - 3) * Real.exp (C * t))) =
        Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
          ∫ t : ℝ in Set.Ioo a r, t ^ (s.re - 3) * Real.exp (C * t) := by
      rw [MeasureTheory.integral_const_mul]
    rw [hconst] at hnorm_int
    have hIooIoc : (∫ t : ℝ in Set.Ioo a r, t ^ (s.re - 3) * Real.exp (C * t)) =
        ∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t) :=
      (MeasureTheory.integral_Ioc_eq_integral_Ioo).symm
    rw [hIooIoc] at hnorm_int
    by_cases hK15 : 15 ≤ C * r
    · have hhard := power_exp_tail_hard_m8x4 s.re C a r hσ0 hσ1 hCpos ha har hK15
      have hpref : 0 ≤ Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) := by positivity
      have hbound1 := hnorm_int.trans (mul_le_mul_of_nonneg_left hhard hpref)
      have htermA : 3 * s.im * Real.exp (-(π / 4) * s.im) *
          ((64 / 27 : ℝ) * r ^ (s.re - 2) * Real.exp (C * r) / (C * r)) ≤
          (64 / 135 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
        have hpow_le : r ^ (s.re - 2) ≤ s.im ^ (s.re / 2 - 1) :=
          r_rpow_sub_two_le_m8x4 hσ0 hσ1 hτpos hrs
        have hKpos : 0 < C * r := by linarith
        have hdiv : r ^ (s.re - 2) / (C * r) ≤ s.im ^ (s.re / 2 - 1) / 15 := by
          rw [div_le_div_iff₀ hKpos (by norm_num)]
          exact mul_le_mul hpow_le hK15 (by norm_num) (rpow_nonneg hτpos.le _)
        have hexp_le : Real.exp (-(π / 4) * s.im) * Real.exp (C * r) ≤
            Real.exp (-0.4798 * s.im) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          linarith [hCphase]
        have hcoefpos : 0 ≤ 3 * s.im * (64 / 27 : ℝ) := by positivity
        have hstep1 : (3 * s.im * (64 / 27 : ℝ)) * (r ^ (s.re - 2) / (C * r)) *
              (Real.exp (-(π / 4) * s.im) * Real.exp (C * r)) ≤
            (3 * s.im * (64 / 27 : ℝ)) * (s.im ^ (s.re / 2 - 1) / 15) *
              Real.exp (-0.4798 * s.im) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hdiv hcoefpos
          · exact hexp_le
          · positivity
          · positivity
        calc
          3 * s.im * Real.exp (-(π / 4) * s.im) *
              ((64 / 27 : ℝ) * r ^ (s.re - 2) * Real.exp (C * r) / (C * r)) =
              (3 * s.im * (64 / 27 : ℝ)) * (r ^ (s.re - 2) / (C * r)) *
                (Real.exp (-(π / 4) * s.im) * Real.exp (C * r)) := by ring
          _ ≤ (3 * s.im * (64 / 27 : ℝ)) * (s.im ^ (s.re / 2 - 1) / 15) *
                Real.exp (-0.4798 * s.im) := hstep1
          _ = (64 / 135 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
            have hdivtau : s.im ^ (s.re / 2 - 1) = s.im ^ (s.re / 2) / s.im :=
              rpow_sub_one_eq_m8x4 hτpos (y := s.re / 2)
            rw [hdivtau]
            field_simp [hτpos.ne'] <;> ring
      have htermB : 3 * s.im * Real.exp (-(π / 4) * s.im) *
          (Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (s.re - 2)) ≤
          (1 / 32 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
        have ha_pow_le := a_rpow_sub_two_le_m8x4 hσ0 hσ1 hτpos
        have hsave : Real.exp (-(π / 4) * s.im + (3 / 4 : ℝ) * (C * r)) ≤
            Real.exp (-0.4798 * s.im) * (1 / 128) := by
          have hbeta_gt : (3 / 10 : ℝ) < π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
          have hcr : (3 / 4 : ℝ) * (C * r) ≤ (3 / 4 : ℝ) * ((π / 4 - 0.4798) * s.im) :=
            mul_le_mul_of_nonneg_left hCphase (by norm_num)
          have hβτ : (15 / 2 : ℝ) ≤ (π / 4 - 0.4798) * s.im / 4 := by
            have hβ0 : 0 ≤ π / 4 - 0.4798 := hbeta_pos.le
            have hmul0 : (3 / 10 : ℝ) * 100 ≤ (π / 4 - 0.4798) * s.im :=
              mul_le_mul hbeta_gt.le ht (by norm_num : (0 : ℝ) ≤ 100) hβ0
            norm_num at hmul0
            linarith only [hmul0]
          have hle : -(π / 4) * s.im + (3 / 4 : ℝ) * (C * r) ≤
              -0.4798 * s.im - 15 / 2 := by
            linarith only [hβτ, hcr]
          have h1 := Real.exp_le_exp.mpr hle
          have h2 : Real.exp (-0.4798 * s.im - 15 / 2) =
              Real.exp (-0.4798 * s.im) * Real.exp (-(15 / 2 : ℝ)) := by
            rw [← Real.exp_add]
            congr 1
          rw [h2] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left exp_neg_seven_half_le_m8x4
            (Real.exp_pos _).le)
        calc
          3 * s.im * Real.exp (-(π / 4) * s.im) *
              (Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (s.re - 2)) =
              3 * s.im * Real.exp (-(π / 4) * s.im + (3 / 4 : ℝ) * (C * r)) *
                a ^ (s.re - 2) := by
            calc
              3 * s.im * Real.exp (-(π / 4) * s.im) *
                  (Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (s.re - 2)) =
                  3 * s.im * (Real.exp (-(π / 4) * s.im) *
                    Real.exp ((3 / 4 : ℝ) * (C * r))) * a ^ (s.re - 2) := by ring
              _ = 3 * s.im * Real.exp (-(π / 4) * s.im + (3 / 4 : ℝ) * (C * r)) *
                    a ^ (s.re - 2) := by rw [Real.exp_add]
          _ ≤ 3 * s.im * (Real.exp (-0.4798 * s.im) * (1 / 128)) *
                ((4 / 3 : ℝ) * s.im ^ (s.re / 2 - 1)) := by
            have hcoef : 0 ≤ 3 * s.im := by positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left hsave hcoef) ha_pow_le
              (rpow_nonneg ha.le _) (by positivity)
          _ = (1 / 32 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
            have hdivtau : s.im ^ (s.re / 2 - 1) = s.im ^ (s.re / 2) / s.im :=
              rpow_sub_one_eq_m8x4 hτpos (y := s.re / 2)
            rw [hdivtau]
            field_simp [hτpos.ne'] <;> ring
      have hcombine : (64 / 135 : ℝ) + 1 / 32 ≤ 13 / 25 := by norm_num
      calc
        ‖∫ t : ℝ in Set.Ioo a r, qderiv t * Complex.exp (H t)‖ ≤
            Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
              (∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t)) := hnorm_int
        _ = Real.exp (-(π / 4) * s.im) * ((2 * ‖s - 1‖ + 4) *
              ∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t)) := by ring
        _ ≤ Real.exp (-(π / 4) * s.im) * ((3 * s.im) *
              ∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t)) := by
          have hint_nonneg : 0 ≤ ∫ t : ℝ in Set.Ioc a r,
              t ^ (s.re - 3) * Real.exp (C * t) := by
            apply MeasureTheory.integral_nonneg_of_ae
            filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
            have htpos : 0 < t := lt_trans ha ht.1
            exact mul_nonneg (rpow_nonneg htpos.le _) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoef_bound hint_nonneg) (by positivity)
        _ ≤ 3 * s.im * Real.exp (-(π / 4) * s.im) *
              ((64 / 27 : ℝ) * r ^ (s.re - 2) * Real.exp (C * r) / (C * r) +
                Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (s.re - 2)) := by
          have h3 : Real.exp (-(π / 4) * s.im) * (3 * s.im *
              ∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t)) =
              (3 * s.im * Real.exp (-(π / 4) * s.im)) *
              (∫ t : ℝ in Set.Ioc a r, t ^ (s.re - 3) * Real.exp (C * t)) := by ring
          rw [h3]
          exact mul_le_mul_of_nonneg_left hhard (by positivity)
        _ = 3 * s.im * Real.exp (-(π / 4) * s.im) *
              ((64 / 27 : ℝ) * r ^ (s.re - 2) * Real.exp (C * r) / (C * r)) +
            3 * s.im * Real.exp (-(π / 4) * s.im) *
              (Real.exp ((3 / 4 : ℝ) * (C * r)) * a ^ (s.re - 2)) := by ring
        _ ≤ (64 / 135 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
            (1 / 32 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) :=
          add_le_add htermA htermB
        _ ≤ (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
          have hposE : 0 ≤ s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by positivity
          calc
            (64 / 135 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
                (1 / 32 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) =
                ((64 / 135 : ℝ) + 1 / 32) *
                  (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) := by ring
            _ ≤ (13 / 25 : ℝ) *
                  (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) :=
              mul_le_mul_of_nonneg_right hcombine hposE
            _ = (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by ring
    · have hKlt : C * r < 15 := lt_of_not_ge hK15
      have heasy := power_exp_tail_easy_m8x4 s.re C a r hσ0 hσ1 hCpos ha har
      have hbound1 : ‖∫ t : ℝ in Set.Ioo a r, qderiv t * Complex.exp (H t)‖ ≤
          Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
            (Real.exp (C * r) * a ^ (s.re - 2)) :=
        hnorm_int.trans (mul_le_mul_of_nonneg_left heasy (by positivity))
      have hsave1 : Real.exp (-(π / 4) * s.im) * Real.exp (C * r) ≤
          Real.exp (-0.4798 * s.im) * (1 / 16) := by
        have hbeta_gt : (3 / 10 : ℝ) < π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
        have hβ0 : 0 ≤ π / 4 - 0.4798 := hbeta_pos.le
        have hmul0 : (3 / 10 : ℝ) * 100 ≤ (π / 4 - 0.4798) * s.im :=
          mul_le_mul hbeta_gt.le ht (by norm_num : (0 : ℝ) ≤ 100) hβ0
        norm_num at hmul0
        have hle : -(π / 4) * s.im + C * r ≤ -0.4798 * s.im - 15 := by
          linarith only [hmul0, hKlt]
        have h1 := Real.exp_le_exp.mpr hle
        have h2 : Real.exp (-0.4798 * s.im - 15) =
            Real.exp (-0.4798 * s.im) * Real.exp (-(15 : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
        rw [h2] at h1
        have hprod : Real.exp (-(π / 4) * s.im) * Real.exp (C * r) =
            Real.exp (-(π / 4) * s.im + C * r) := (Real.exp_add _ _).symm
        rw [hprod]
        exact h1.trans (mul_le_mul_of_nonneg_left exp_neg_fifteen_le_m8x4
          (Real.exp_pos _).le)
      have ha_pow_le := a_rpow_sub_two_le_m8x4 hσ0 hσ1 hτpos
      have hfinalstep : ‖∫ t : ℝ in Set.Ioo a r, qderiv t * Complex.exp (H t)‖ ≤
          (3 * s.im) * (Real.exp (-0.4798 * s.im) * (1 / 16)) *
            ((4 / 3 : ℝ) * s.im ^ (s.re / 2 - 1)) := by
        calc
          ‖∫ t : ℝ in Set.Ioo a r, qderiv t * Complex.exp (H t)‖ ≤
              Real.exp (-(π / 4) * s.im) * (2 * ‖s - 1‖ + 4) *
                (Real.exp (C * r) * a ^ (s.re - 2)) := hbound1
          _ = (2 * ‖s - 1‖ + 4) * (Real.exp (-(π / 4) * s.im) * Real.exp (C * r)) *
                a ^ (s.re - 2) := by ring
          _ ≤ (3 * s.im) * (Real.exp (-0.4798 * s.im) * (1 / 16)) *
                ((4 / 3 : ℝ) * s.im ^ (s.re / 2 - 1)) := by
            have hA : 2 * ‖s - 1‖ + 4 ≤ 3 * s.im := hcoef_bound
            have hAS : (2 * ‖s - 1‖ + 4) *
                (Real.exp (-(π / 4) * s.im) * Real.exp (C * r)) ≤
                (3 * s.im) * (Real.exp (-0.4798 * s.im) * (1 / 16)) :=
              mul_le_mul hA hsave1 (by positivity) (by positivity)
            exact mul_le_mul hAS ha_pow_le (rpow_nonneg ha.le _) (by positivity)
      calc
        ‖∫ t : ℝ in Set.Ioo a r, qderiv t * Complex.exp (H t)‖ ≤
            (3 * s.im) * (Real.exp (-0.4798 * s.im) * (1 / 16)) *
              ((4 / 3 : ℝ) * s.im ^ (s.re / 2 - 1)) := hfinalstep
        _ = (1 / 4 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
          have hdivtau : s.im ^ (s.re / 2 - 1) = s.im ^ (s.re / 2) / s.im :=
            rpow_sub_one_eq_m8x4 hτpos (y := s.re / 2)
          rw [hdivtau]
          field_simp [hτpos.ne'] <;> ring
        _ ≤ (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
          have hposE : 0 ≤ s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by positivity
          calc
            (1 / 4 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) =
                (1 / 4 : ℝ) * (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) := by ring
            _ ≤ (13 / 25 : ℝ) *
                  (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) :=
              mul_le_mul_of_nonneg_right (by norm_num : (1 / 4 : ℝ) ≤ 13 / 25) hposE
            _ = (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by ring
  calc
    ‖∫ t : ℝ in Set.Ioc a r, w0 ^ s *
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t‖ ≤
        ‖F r‖ + ‖F a‖ +
          ‖∫ t : ℝ in Set.Ioc a r, qderiv t * Complex.exp (H t)‖ := hsum_norm
    _ ≤ (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
        (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
        (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) :=
      add_le_add (add_le_add hFr hFa) hInt
    _ ≤ (3 / 5 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by
      have hposE : 0 ≤ s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by positivity
      have hcomb : (1 / 50 : ℝ) + 1 / 50 + 13 / 25 ≤ 3 / 5 := by norm_num
      calc
        (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
            (1 / 50 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) +
            (13 / 25 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) =
            ((1 / 50 : ℝ) + 1 / 50 + 13 / 25) *
              (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) := by ring
        _ ≤ (3 / 5 : ℝ) *
              (s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im)) :=
          mul_le_mul_of_nonneg_right hcomb hposE
        _ = (3 / 5 : ℝ) * s.im ^ (s.re / 2) * Real.exp (-0.4798 * s.im) := by ring

/-- LEAF: P0014 pages 24 to 25, the case `0 ≤ σ < 1` of the first contour piece,
the integration by parts before display 3.63, display 3.63 itself and the
conclusion after it.  The boundary term is at most `r ^ σ / τ` times the
exponential, the remaining integral at most `(r ^ (σ + 2) + sqrt 2 * r ^ σ) / τ`
times it, and `r ≤ sqrt |im s|`, display 3.61, turns the sum into
`(1 + (1 + sqrt 2) / τ) * τ ^ (σ / 2)`.  HARD. -/
theorem leaf_ray_short_sigma_lt_one (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re < 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      firstCoefficient s.re |s.im| * exp (-0.4798 * |s.im|) := by
  have hτpos : 0 < s.im := hspos
  have hδ : δ < 0 := by
    by_contra h
    push_neg at h
    have hpos : 0 ≤ δ * s.im := mul_nonneg h hspos.le
    linarith
  have h_abs : |s.im| = s.im := abs_of_pos hspos
  have hrs' : r ≤ Real.sqrt s.im := by simpa [h_abs] using hrs
  have hexp' : 0.4798 * s.im + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * s.im := by
    simpa [h_abs] using hexp
  have hbound := ray_ibp_short_bound_m8x4 δ s r hσ0 (le_of_lt hσ1) hτpos hδ hr hrs'
  have hexp_le : Real.exp (2 * π * |δ| * r / Real.sqrt 2 - π / 4 * s.im) ≤
      Real.exp (-0.4798 * s.im) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hcoef : (r ^ (s.re + 2) + (1 + Real.sqrt 2) * r ^ s.re) / s.im ≤
      firstCoefficient s.re s.im :=
    LeanLab.HelfgottMajor.Decomp639Contour.initial_radius_prefactor
      s.re s.im r hσ0.le hτpos hr hrs'
  rw [abs_of_pos hspos]
  calc
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
        (r ^ (s.re + 2) + (1 + Real.sqrt 2) * r ^ s.re) / s.im *
          Real.exp (2 * π * |δ| * r / Real.sqrt 2 - π / 4 * s.im) := hbound
    _ ≤ (r ^ (s.re + 2) + (1 + Real.sqrt 2) * r ^ s.re) / s.im *
          Real.exp (-0.4798 * s.im) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) :=
      mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

/-- LEAF: the long segment case `sqrt |im s| < r`, outside the paper, whose
segment length obeys display 3.61 of P0014 page 24 and so never reaches this case.
Past the saddle `x = sqrt τ` of the phase `τ log x - x ^ 2 / 2`, an integration by
parts at the far endpoint, as in display 3.63, bounds the extra stretch by
`r ^ (σ - 2) * exp (-0.4798 τ)` up to constants; this leaf records that the parent
leaf as stated needs it.  HARD. -/
theorem leaf_ray_long_segment (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) (hrs : sqrt |s.im| < r)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      firstCoefficient s.re |s.im| * exp (-0.4798 * |s.im|) := by
  have hτpos : 0 < s.im := hspos
  have hδ : δ < 0 := by
    by_contra h
    push_neg at h
    have hpos : 0 ≤ δ * s.im := mul_nonneg h hspos.le
    linarith
  have h_abs : |s.im| = s.im := abs_of_pos hspos
  have ht' : (100 : ℝ) ≤ s.im := by simpa [h_abs] using ht
  have hrs' : Real.sqrt s.im < r := by simpa [h_abs] using hrs
  have hexp' : 0.4798 * s.im + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * s.im := by
    simpa [h_abs] using hexp
  rw [abs_of_pos hspos]
  let a : ℝ := (19 / 20 : ℝ) * Real.sqrt s.im
  have hsqrtpos : 0 < Real.sqrt s.im := Real.sqrt_pos.mpr hτpos
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_sqrt : a ≤ Real.sqrt s.im := by dsimp [a]; nlinarith
  have ha_lt_sqrt : a < Real.sqrt s.im := by dsimp [a]; nlinarith
  have har : a < r := lt_trans ha_lt_sqrt hrs'
  have hr : 0 < r := lt_trans ha har
  have hsplit_norm : ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
      (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) a,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ +
      ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc a r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ := by
    have hint_r := rotatedKernel_integrableOn_Ioc_m8x4 δ s r hσ0 hτpos hr
    have hint_0a : MeasureTheory.IntegrableOn (fun t : ℝ =>
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
        (Set.Ioc (0 : ℝ) a) :=
      hint_r.mono_set (by
        intro t ht
        exact ⟨ht.1, le_trans ht.2 har.le⟩)
    have hint_ar : MeasureTheory.IntegrableOn (fun t : ℝ =>
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)
        (Set.Ioc a r) :=
      hint_r.mono_set (by
        intro t ht
        exact ⟨lt_trans ha ht.1, ht.2⟩)
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a r) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    have hunion : Set.Ioc (0 : ℝ) r = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a r :=
      (Set.Ioc_union_Ioc_eq_Ioc ha.le har.le).symm
    have hsplit : (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) =
        (∫ t : ℝ in Set.Ioc (0 : ℝ) a,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) +
        (∫ t : ℝ in Set.Ioc a r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) := by
      rw [hunion]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint_0a hint_ar
    rw [hsplit, mul_add]
    exact norm_add_le _ _
  have hleft := ray_ibp_short_bound_m8x4 δ s a hσ0 hσ1 hτpos hδ ha ha_sqrt
  have hleft_bound : ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) a,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      (1 / 3 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) := by
    have hcoef : (a ^ (s.re + 2) + (1 + Real.sqrt 2) * a ^ s.re) / s.im ≤
        firstCoefficient s.re s.im :=
      LeanLab.HelfgottMajor.Decomp639Contour.initial_radius_prefactor
        s.re s.im a hσ0.le hτpos ha ha_sqrt
    have hC_le : 2 * π * |δ| * a / Real.sqrt 2 ≤
        (19 / 20 : ℝ) * ((π / 4 - 0.4798) * s.im) := by
      have hC0 : 0 ≤ 2 * π * |δ| / Real.sqrt 2 := by positivity
      have h1 : a ≤ (19 / 20 : ℝ) * r := by
        dsimp [a]
        nlinarith [hrs'.le]
      have h2 := mul_le_mul_of_nonneg_left h1 hC0
      have h3 : (2 * π * |δ| / Real.sqrt 2) * r ≤ (π / 4 - 0.4798) * s.im := by
        linarith [show 2 * π * |δ| * r / Real.sqrt 2 =
          (2 * π * |δ| / Real.sqrt 2) * r by ring, hexp']
      calc
        2 * π * |δ| * a / Real.sqrt 2 =
            (2 * π * |δ| / Real.sqrt 2) * a := by ring
        _ ≤ (2 * π * |δ| / Real.sqrt 2) * ((19 / 20 : ℝ) * r) := h2
        _ = (19 / 20 : ℝ) * ((2 * π * |δ| / Real.sqrt 2) * r) := by ring
        _ ≤ (19 / 20 : ℝ) * ((π / 4 - 0.4798) * s.im) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
    have hsave : Real.exp (2 * π * |δ| * a / Real.sqrt 2 - π / 4 * s.im) ≤
        Real.exp (-0.4798 * s.im) * (1 / 3) := by
      have hbeta_gt : (3 / 10 : ℝ) < π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
      have hβτ : (3 / 2 : ℝ) ≤ (π / 4 - 0.4798) * s.im / 20 := by
        have hβ0 : 0 ≤ π / 4 - 0.4798 := by linarith [Real.pi_gt_d2]
        have hmul0 := mul_le_mul hbeta_gt.le ht' (by norm_num : (0 : ℝ) ≤ 100) hβ0
        norm_num at hmul0
        linarith
      have hle : 2 * π * |δ| * a / Real.sqrt 2 - π / 4 * s.im ≤
          -0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20 := by
        linarith [hC_le]
      have h1 := Real.exp_le_exp.mpr hle
      have h2 : Real.exp (-0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20) =
          Real.exp (-0.4798 * s.im) *
            Real.exp (-((π / 4 - 0.4798) * s.im / 20)) := by
        rw [← Real.exp_add]
        congr 1
      have h3 : Real.exp (-((π / 4 - 0.4798) * s.im / 20)) ≤ 1 / 3 := by
        exact (Real.exp_le_exp.mpr (by linarith)).trans exp_neg_three_halves_le_m8x4
      calc
        Real.exp (2 * π * |δ| * a / Real.sqrt 2 - π / 4 * s.im) ≤
            Real.exp (-0.4798 * s.im - (π / 4 - 0.4798) * s.im / 20) := h1
        _ = Real.exp (-0.4798 * s.im) *
            Real.exp (-((π / 4 - 0.4798) * s.im / 20)) := h2
        _ ≤ Real.exp (-0.4798 * s.im) * (1 / 3) :=
          mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    calc
      ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
          (∫ t : ℝ in Set.Ioc (0 : ℝ) a,
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
          (a ^ (s.re + 2) + (1 + Real.sqrt 2) * a ^ s.re) / s.im *
            Real.exp (2 * π * |δ| * a / Real.sqrt 2 - π / 4 * s.im) := hleft
      _ ≤ (a ^ (s.re + 2) + (1 + Real.sqrt 2) * a ^ s.re) / s.im *
            (Real.exp (-0.4798 * s.im) * (1 / 3)) :=
        mul_le_mul_of_nonneg_left hsave (by positivity)
      _ ≤ firstCoefficient s.re s.im * (Real.exp (-0.4798 * s.im) * (1 / 3)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (1 / 3 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) := by ring
  have htail := ray_tail_bound_m8x4 δ s r hσ0 hσ1 ht' hδ hrs' hexp'
  have htail_bound : ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc a r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      (3 / 5 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) := by
    have hfc : s.im ^ (s.re / 2) ≤ firstCoefficient s.re s.im := by
      unfold firstCoefficient
      have hpow : 0 ≤ s.im ^ (s.re / 2) := rpow_nonneg hτpos.le _
      have hpos : (1 : ℝ) ≤ 1 + (1 + Real.sqrt 2) / s.im := by
        have hnonneg : 0 ≤ (1 + Real.sqrt 2) / s.im := by positivity
        linarith
      calc
        s.im ^ (s.re / 2) = 1 * s.im ^ (s.re / 2) := by ring
        _ ≤ (1 + (1 + Real.sqrt 2) / s.im) * s.im ^ (s.re / 2) :=
          mul_le_mul_of_nonneg_right hpos hpow
    have hstep := mul_le_mul_of_nonneg_left hfc (by norm_num : (0 : ℝ) ≤ 3 / 5)
    exact htail.trans (mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le)
  calc
    ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
        ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
          (∫ t : ℝ in Set.Ioc (0 : ℝ) a,
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ +
        ‖((((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ)) ^ s) *
          (∫ t : ℝ in Set.Ioc a r,
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ := hsplit_norm
    _ ≤ (1 / 3 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) +
        (3 / 5 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) :=
      add_le_add hleft_bound htail_bound
    _ = (14 / 15 : ℝ) * firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) := by ring
    _ ≤ firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) := by
      have hfc_nn : 0 ≤ firstCoefficient s.re s.im := by
        unfold firstCoefficient
        exact mul_nonneg (by positivity) (rpow_nonneg hτpos.le _)
      have hpos : 0 ≤ firstCoefficient s.re s.im * Real.exp (-0.4798 * s.im) :=
        mul_nonneg hfc_nn (Real.exp_pos _).le
      nlinarith [hpos]

/-- Assembly of `leaf_initial_segment_ray_bound` from the three leaves, by cases on
`r ≤ sqrt |im s|` and on `s.re = 1`.  Exactly the parent statement. -/
theorem leaf_initial_segment_ray_bound_split (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) (hr : 0 < r)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      firstCoefficient s.re |s.im| * exp (-0.4798 * |s.im|) := by
  rcases le_or_gt r (sqrt |s.im|) with hrs | hrs
  · rcases eq_or_lt_of_le hσ1 with h1 | h1
    · exact leaf_ray_short_sigma_one δ s r h1 ht hsign hspos hr hrs hexp
    · exact leaf_ray_short_sigma_lt_one δ s r hσ0 h1 ht hsign hspos hr hrs hexp
  · exact leaf_ray_long_segment δ s r hσ0 hσ1 ht hsign hspos hrs hexp

end LeanLab.HelfgottMajor.Decomp511a
