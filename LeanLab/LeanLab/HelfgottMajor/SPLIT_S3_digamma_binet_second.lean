import Mathlib
import LeanLab.HelfgottMajor.SPLIT_S3_binetJ_real_add_one

/-!
Split of `BinetS3.digamma_binet_second` in
`LeanLab.HelfgottMajor.SPLIT_S3_digamma_binet_three_halves_le`, burst 20261127 S3, unit S3-08p2.

Binet's second formula, OLBC10 5.9.15: for `ℜ z > 0`,
`ψ(z) = log z - 1/(2z) - 2 ∫₀^∞ t dt / ((t² + z²)(e^{2πt} - 1))`.

Route, the classical uniqueness proof, compare Whittaker and Watson 12.32 and 12.33:
write `J(z)` for the integral and `f(z) = ψ(z) - (log z - 1/(2z) - 2 J(z))`.
* on the real half line `x > 0`, `f(x + 1) = f(x)`: from `ψ(x+1) = ψ(x) + 1/x`, PROVED in Mathlib
  as `Complex.digamma_apply_add_one`, and the difference equation of `J`, LEAF
  `binetJ_real_add_one`;
* `f(x + n) → 0` as `n → ∞`: from `J(x+n) → 0`, PROVED `binetJ_real_tendsto_zero`, and the real
  Stirling asymptotic `ψ(y) - log y + 1/(2y) → 0`, LEAF `digamma_real_stirling_tendsto`;
* so `f = 0` on `(0, ∞)`; `f` is holomorphic on `ℜ z > 0`, by `differentiableOn_digamma_re_pos`,
  PROVED, and `differentiableOn_binetJ`, PROVED in unit S3-08p3, and the identity principle
  `eq_zero_of_real_pos_eq_zero`, PROVED, extends `f = 0` to the half plane.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp457b
namespace SqShortLeftLeaves
namespace BinetS3
namespace BinetSecondSplit
open Complex MeasureTheory Set Filter Topology
open scoped Real

/-- The Binet integral of OLBC10 5.9.15,
`J(z) = ∫₀^∞ t dt / ((t² + z²)(e^{2πt} - 1))`, the integral in display 4.10 of Helfgott
1305.2897 page 34. -/
noncomputable def binetJ (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))

/-- PROVED: convergence of the Binet kernel integral, display 4.10 of Helfgott 1305.2897 page 34:
`t / (e^{2πt} - 1)` is integrable on `(0, ∞)`, a copy for this file of
`BinetS3.integrableOn_t_div_exp_two_pi_sub_one`. -/
theorem binetKernel_integrableOn :
    IntegrableOn (fun t : ℝ => t / (Real.exp (2 * π * t) - 1)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => (1 / (2 * π)) * Real.exp (-π * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 Real.pi_pos).const_mul _
  refine hdom.mono' ?_ ?_
  · exact (measurable_id.div ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).measurable.sub_const 1)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    set x : ℝ := π * t with hx
    have hx0 : 0 < x := by positivity
    have hsinh : x ≤ Real.sinh x := Real.self_le_sinh_iff.mpr hx0.le
    have hexp2 : Real.exp (2 * π * t) = Real.exp x * Real.exp x := by
      rw [← Real.exp_add]; congr 1; rw [hx]; ring
    have hinv : Real.exp (-π * t) * Real.exp x = 1 := by
      rw [← Real.exp_add, hx]; simp
    have hkey : 2 * x * Real.exp x ≤ Real.exp (2 * π * t) - 1 := by
      rw [hexp2]
      have hs : Real.sinh x = (Real.exp x - Real.exp (-x)) / 2 := Real.sinh_eq x
      have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      have hp : 0 < Real.exp x := Real.exp_pos x
      nlinarith
    have he : 0 < Real.exp (2 * π * t) - 1 := by
      have : 0 < 2 * x * Real.exp x := by positivity
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (div_pos ht0 he), div_le_iff₀ he]
    have hpe : 0 < Real.exp (-π * t) := Real.exp_pos _
    have hpi : 0 < π := Real.pi_pos
    have h2 : 1 / (2 * π) * Real.exp (-π * t) * (2 * x * Real.exp x) = t := by
      have e : 1 / (2 * π) * Real.exp (-π * t) * (2 * x * Real.exp x) =
          (Real.exp (-π * t) * Real.exp x) * (x / π) := by ring
      rw [e, hinv, one_mul, hx]
      field_simp
    have h3 : 1 / (2 * π) * Real.exp (-π * t) * (2 * x * Real.exp x) ≤
        1 / (2 * π) * Real.exp (-π * t) * (Real.exp (2 * π * t) - 1) :=
      mul_le_mul_of_nonneg_left hkey (by positivity)
    linarith

/-- PROVED: for real `y > 0`, `‖J(y)‖ ≤ y⁻² ∫₀^∞ t dt/(e^{2πt}-1)`, from `t² + y² ≥ y²`,
the bound of Whittaker and Watson 12.32 behind `J(y) → 0`. -/
theorem norm_binetJ_real_le (y : ℝ) (hy : 0 < y) :
    ‖binetJ (y : ℂ)‖ ≤ 1 / y ^ 2 * ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * π * t) - 1) := by
  have hbound : ∀ t ∈ Ioi (0 : ℝ),
      ‖(t : ℂ) / (((t : ℂ) ^ 2 + (y : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1))‖ ≤
        1 / y ^ 2 * (t / (Real.exp (2 * π * t) - 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have he : 0 < Real.exp (2 * π * t) - 1 := by
      have : 1 < Real.exp (2 * π * t) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hc : (t : ℂ) / (((t : ℂ) ^ 2 + (y : ℂ) ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1)) =
        ((t / ((t ^ 2 + y ^ 2) * (Real.exp (2 * π * t) - 1)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hy2 : 0 < y ^ 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have e1 : 1 / y ^ 2 * (t / (Real.exp (2 * π * t) - 1)) *
        ((t ^ 2 + y ^ 2) * (Real.exp (2 * π * t) - 1)) = t * ((t ^ 2 + y ^ 2) / y ^ 2) := by
      generalize Real.exp (2 * π * t) - 1 = E at he ⊢
      have := he.ne'
      have := hy2.ne'
      field_simp
    rw [e1]
    have : 1 ≤ (t ^ 2 + y ^ 2) / y ^ 2 := by
      rw [le_div_iff₀ hy2]; nlinarith
    nlinarith
  have hg : Integrable (fun t : ℝ => 1 / y ^ 2 * (t / (Real.exp (2 * π * t) - 1)))
      (volume.restrict (Ioi 0)) :=
    binetKernel_integrableOn.const_mul (1 / y ^ 2)
  have hI := norm_integral_le_of_norm_le hg
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound))
  rw [integral_const_mul] at hI
  exact hI

/-- SPLIT in unit S3-08p5 into `SPLIT_S3_binetJ_real_add_one`, formerly a LEAF: the difference equation of the Binet integral on the real half line, the step of
Whittaker and Watson 12.32 that makes `log z - 1/(2z) - 2J(z)` satisfy the digamma recurrence:
for real `x > 0`,
`2 (J(x+1) - J(x)) = log(x+1) - log x - 1/(2(x+1)) - 1/(2x)`.
Class HARD: it follows from the Abel-Plana summation formula or from
`2t/(t²+x²) = 2 ∫₀^∞ e^{-xu} sin(tu) du` and `∫₀^∞ sin(tu)/(e^{2πt}-1) dt = (coth(u/2)/4 - 1/(2u))`,
OLBC10 5.9.13 to 5.9.15. -/
theorem binetJ_real_add_one (x : ℝ) (hx : 0 < x) :
    2 * (binetJ ((x : ℂ) + 1) - binetJ (x : ℂ)) =
      Complex.log ((x : ℂ) + 1) - Complex.log (x : ℂ) - 1 / (2 * ((x : ℂ) + 1)) -
        1 / (2 * (x : ℂ)) :=
  BinetAddOneSplit.binetJ_real_add_one x hx

/-- PROVED, unit S3-08p3, formerly a LEAF: the Binet integral tends to zero along `x + n`, the step of Whittaker and Watson 12.32
used to fix the periodic difference: for real `x > 0`, `J(x + n) → 0` as `n → ∞`.
Was class EASY: `|J(y)| ≤ y⁻² ∫₀^∞ t dt/(e^{2πt}-1) = 1/(24 y²)` for real `y > 0`. -/
theorem binetJ_real_tendsto_zero (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => binetJ ((x : ℂ) + n)) atTop (𝓝 0) := by
  set C : ℝ := ∫ t in Ioi (0 : ℝ), t / (Real.exp (2 * π * t) - 1) with hC
  have hxn : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ => (x + (n : ℝ)) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hxn
  have hinv : Tendsto (fun n : ℕ => 1 / (x + (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := hsq.inv_tendsto_atTop
    refine h.congr (fun n => ?_)
    simp [one_div]
  have hlim : Tendsto (fun n : ℕ => 1 / (x + (n : ℝ)) ^ 2 * C) atTop (𝓝 0) := by
    simpa using hinv.mul_const C
  refine squeeze_zero_norm (fun n => ?_) hlim
  have hpos : 0 < x + (n : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h := norm_binetJ_real_le (x + n) hpos
  push_cast at h
  exact h

/-- PROVED in unit S3-08p4, was LEAF class MEDIUM: the real Stirling asymptotic of the digamma
function, OLBC10 5.11.2 to first order: for real `x > 0`,
`ψ(x + n) - log(x + n) + 1/(2(x + n)) → 0` as `n → ∞`.
Proof: log convexity of `Γ`, Mathlib `Real.convexOn_log_Gamma`, Bohr and Mollerup, with
`log Γ(y+1) = log Γ(y) + log y` gives `log(y - 1) ≤ ψ(y) ≤ log y` for `y > 1`, so the error is at
most `2/(y - 1)`. -/
theorem digamma_real_stirling_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => digamma ((x : ℂ) + n) - Complex.log ((x : ℂ) + n) +
      1 / (2 * ((x : ℂ) + n))) atTop (𝓝 0) := by
  -- the real log Gamma, convex by Bohr and Mollerup
  let f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hRdiff {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ Real.Gamma y :=
    Real.differentiableAt_Gamma (fun m => ne_of_gt (by
      have := Nat.cast_nonneg (α := ℝ) m; linarith))
  have hder {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y :=
    (hRdiff hy).log (Real.Gamma_pos_of_pos hy).ne'
  have hderiv_f {y : ℝ} (hy : 0 < y) :
      deriv f y = deriv Real.Gamma y / Real.Gamma y := by
    simp only [f]
    rw [Function.comp_def, deriv.log (hRdiff hy) (Real.Gamma_pos_of_pos hy).ne']
  -- the complex digamma at a real point is the real log derivative
  have hdig {y : ℝ} (hy : 0 < y) :
      digamma (y : ℂ) = ((deriv f y : ℝ) : ℂ) := by
    have hpole : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
      intro m h
      have := congrArg Complex.re h
      simp at this
      have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hC := (Complex.differentiableAt_Gamma (y : ℂ) hpole).hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (y : ℂ)) y :=
      hC.comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ))
        ((deriv Real.Gamma y : ℝ) : ℂ) y := (hRdiff hy).hasDerivAt.ofReal_comp
    have h1' : HasDerivAt (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ))
        (deriv Complex.Gamma (y : ℂ)) y := by
      simpa only [Complex.Gamma_ofReal] using h1
    have hD := h1'.unique h2
    rw [digamma_def, logDeriv_apply, hD, Complex.Gamma_ofReal, hderiv_f hy]
    push_cast
    rfl
  -- slope bounds from convexity, `log (y - 1) ≤ ψ(y) ≤ log y` for `y > 1`
  have hLB {y : ℝ} (hy : 1 < y) : Real.log (y - 1) ≤ deriv f y := by
    have hy1 : 0 < y - 1 := by linarith
    refine (le_of_eq ?_).trans <| hc.slope_le_deriv (mem_Ioi.mpr hy1)
      (by linarith : (0 : ℝ) < y) (by linarith) (hder (by linarith))
    rw [slope_def_field, show y - (y - 1) = (1 : ℝ) by ring, div_one,
      show y = (y - 1) + 1 by ring, h_rec (y - 1) hy1]
    ring_nf
  have hUB {y : ℝ} (hy : 0 < y) : deriv f y ≤ Real.log y := by
    refine (hc.deriv_le_slope hy (by linarith : (0 : ℝ) < y + 1)
        (by linarith) (hder hy)).trans (le_of_eq ?_)
    rw [slope_def_field, show y + 1 - y = (1 : ℝ) by ring, div_one, h_rec y hy]
    ring
  -- the real error is at most `2 / (y - 1)`
  have hbound {y : ℝ} (hy : 1 < y) :
      ‖digamma (y : ℂ) - Complex.log (y : ℂ) + 1 / (2 * (y : ℂ))‖ ≤ 2 / (y - 1) := by
    have hy0 : 0 < y := by linarith
    have hy1 : 0 < y - 1 := by linarith
    have hexpr : digamma (y : ℂ) - Complex.log (y : ℂ) + 1 / (2 * (y : ℂ)) =
        ((deriv f y - Real.log y + 1 / (2 * y) : ℝ) : ℂ) := by
      rw [hdig hy0, ← Complex.ofReal_log hy0.le]
      push_cast
      ring
    rw [hexpr, Complex.norm_real, Real.norm_eq_abs]
    have hl : Real.log y - Real.log (y - 1) ≤ 1 / (y - 1) := by
      rw [← Real.log_div hy0.ne' hy1.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hy0 hy1)
      have he : y / (y - 1) - 1 = 1 / (y - 1) := by field_simp; ring
      linarith
    have h2y : 1 / (2 * y) ≤ 1 / (y - 1) := by
      apply one_div_le_one_div_of_le hy1; linarith
    have h2y0 : 0 < 1 / (2 * y) := by positivity
    have hA := hLB hy
    have hB := hUB hy0
    rw [abs_le]
    constructor
    · have : 2 / (y - 1) = 1 / (y - 1) + 1 / (y - 1) := by ring
      linarith
    · have : 2 / (y - 1) = 1 / (y - 1) + 1 / (y - 1) := by ring
      linarith
  -- squeeze by `4 / n`
  have hlim : Tendsto (fun n : ℕ => (4 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hy : 1 < x + (n : ℝ) := by linarith
  have h := hbound hy
  push_cast at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- PROVED: the digamma function `Γ'/Γ` is holomorphic on the right half plane, where `Γ` is
holomorphic and zero free, from Mathlib `Complex.differentiableAt_Gamma` and
`Complex.Gamma_ne_zero`, with analyticity of `Γ` for its derivative. -/
theorem differentiableOn_digamma_re_pos :
    DifferentiableOn ℂ digamma {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hpole : ∀ w : ℂ, 0 < w.re → ∀ m : ℕ, w ≠ -(m : ℂ) := by
    intro w hw m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun w hw =>
    (differentiableAt_Gamma w (hpole w hw)).differentiableWithinAt
  have hGa : AnalyticOnNhd ℂ Gamma {z : ℂ | 0 < z.re} := hG.analyticOnNhd hopen
  have hdG : DifferentiableAt ℂ (deriv Gamma) z :=
    ((hGa z hz).deriv).differentiableAt
  have hne : Gamma z ≠ 0 := Gamma_ne_zero (hpole z hz)
  rw [digamma_def]
  have : logDeriv Gamma = fun w => deriv Gamma w / Gamma w := rfl
  rw [this]
  exact (hdG.div (differentiableAt_Gamma z (hpole z hz)) hne).differentiableWithinAt

/-- PROVED: for real `t` and `ℜ z ≥ b ≥ 0`, `|t² + z²| ≥ b²`, from `t² + z² = (z + it)(z - it)`,
the lower bound behind the domination in Whittaker and Watson 12.32. -/
theorem norm_sq_add_sq_ge_of_re (z : ℂ) (b : ℝ) (hb : 0 ≤ b) (hz : b ≤ z.re) (t : ℝ) :
    b ^ 2 ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
  have hfac : (t : ℂ) ^ 2 + z ^ 2 = (z + t * I) * (z - t * I) := by
    ring_nf; rw [I_sq]; ring
  have h1 : b ≤ ‖z + t * I‖ := by
    have := Complex.abs_re_le_norm (z + t * I)
    simp at this
    exact le_trans hz (le_trans (le_abs_self _) this)
  have h2 : b ≤ ‖z - t * I‖ := by
    have := Complex.abs_re_le_norm (z - t * I)
    simp at this
    exact le_trans hz (le_trans (le_abs_self _) this)
  rw [hfac, norm_mul]
  nlinarith

/-- PROVED, unit S3-08p3, formerly a LEAF: the Binet integral `J` is holomorphic on the right half plane, the step of
Whittaker and Watson 12.32 that the integral defines an analytic function there.
Was class MEDIUM: differentiation under the integral sign, the integrand being dominated near any
`z₀` with `ℜ z₀ > 0` by a multiple of `t/(e^{2πt}-1)` since `|t² + z²| ≥ (ℜ z)²`. -/
theorem differentiableOn_binetJ :
    DifferentiableOn ℂ binetJ {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have ha : 0 < z₀.re := hz₀
  set a : ℝ := z₀.re with hadef
  set ε : ℝ := a / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hre : ∀ z ∈ Metric.ball z₀ ε, ε ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - z₀)
    rw [Complex.sub_re] at h1
    have h2 := neg_abs_le (z.re - z₀.re)
    linarith
  set E : ℝ → ℝ := fun t => Real.exp (2 * π * t) - 1 with hE
  have hEpos : ∀ t : ℝ, 0 < t → 0 < E t := by
    intro t ht
    have : 1 < Real.exp (2 * π * t) := Real.one_lt_exp_iff.mpr (by positivity)
    simp only [hE]; linarith
  set F : ℂ → ℝ → ℂ := fun z t =>
    (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1)) with hF
  set F' : ℂ → ℝ → ℂ := fun z t =>
    (-2 * z) / ((t : ℂ) ^ 2 + z ^ 2) ^ 2 * ((t / E t : ℝ) : ℂ) with hF'
  have hEc : ∀ t : ℝ, ((Real.exp (2 * π * t) : ℂ) - 1) = ((E t : ℝ) : ℂ) := by
    intro t; simp only [hE]; push_cast; ring
  have hnz : ∀ z : ℂ, 0 < z.re → ∀ t : ℝ, (t : ℂ) ^ 2 + z ^ 2 ≠ 0 := by
    intro z hz t h
    have := norm_sq_add_sq_ge_of_re z z.re hz.le le_rfl t
    rw [h, norm_zero] at this
    nlinarith
  have hmeas : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Ioi (0 : ℝ))) := by
    intro z
    exact (by fun_prop : Measurable (F z)).aestronglyMeasurable
  have hboundF : ∀ t ∈ Ioi (0 : ℝ), ‖F z₀ t‖ ≤ 1 / a ^ 2 * (t / E t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have he := hEpos t ht0
    have hn := norm_sq_add_sq_ge_of_re z₀ a ha.le le_rfl t
    simp only [hF]
    rw [hEc t, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos he]
    have hnpos : 0 < ‖(t : ℂ) ^ 2 + z₀ ^ 2‖ := lt_of_lt_of_le (pow_pos ha 2) hn
    rw [div_le_iff₀ (mul_pos hnpos he)]
    have e1 : 1 / a ^ 2 * (t / E t) * (‖(t : ℂ) ^ 2 + z₀ ^ 2‖ * E t) =
        t * (‖(t : ℂ) ^ 2 + z₀ ^ 2‖ / a ^ 2) := by
      have := he.ne'
      have := (pow_pos ha 2).ne'
      field_simp
    rw [e1]
    have : 1 ≤ ‖(t : ℂ) ^ 2 + z₀ ^ 2‖ / a ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith
  have hint : Integrable (F z₀) (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.mono' (binetKernel_integrableOn.const_mul (1 / a ^ 2)) (hmeas z₀) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hboundF)
  set M : ℝ := 2 * (‖z₀‖ + ε) / (ε ^ 2) ^ 2 with hM
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ ε,
      ‖F' z t‖ ≤ M * (t / (Real.exp (2 * π * t) - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht z hz
    have ht0 : (0 : ℝ) < t := ht
    have he := hEpos t ht0
    have hzr := hre z hz
    have hn := norm_sq_add_sq_ge_of_re z ε hε0.le hzr t
    have hzn : ‖z‖ ≤ ‖z₀‖ + ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have := norm_le_insert' z z₀
      linarith
    simp only [hF']
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos ht0 he), norm_mul, norm_neg, Complex.norm_two]
    have hq : 0 < t / E t := div_pos ht0 he
    have hden : (ε ^ 2) ^ 2 ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ 2 := by
      have : 0 ≤ ε ^ 2 := by positivity
      exact pow_le_pow_left₀ this hn 2
    have hfrac : 2 * ‖z‖ / ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ 2 ≤ M := by
      rw [hM]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden
    have : t / (Real.exp (2 * π * t) - 1) = t / E t := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_right hfrac hq.le
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ ε,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht z hz
    have ht0 : (0 : ℝ) < t := ht
    have he := hEpos t ht0
    have hzr : 0 < z.re := lt_of_lt_of_le hε0 (hre z hz)
    have hq0 := hnz z hzr t
    have hEne : ((E t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    have hq : HasDerivAt (fun w : ℂ => ((t : ℂ) ^ 2 + w ^ 2) * ((E t : ℝ) : ℂ))
        (2 * z * ((E t : ℝ) : ℂ)) z := by
      have := ((hasDerivAt_pow 2 z).const_add ((t : ℂ) ^ 2)).mul_const ((E t : ℝ) : ℂ)
      convert this using 1
      push_cast; ring
    have hd := (hasDerivAt_const z (t : ℂ)).div hq (mul_ne_zero hq0 hEne)
    have hfun : (fun w => F w t) = fun w : ℂ => (t : ℂ) / (((t : ℂ) ^ 2 + w ^ 2) * ((E t : ℝ) : ℂ)) := by
      funext w; simp only [hF]; rw [hEc t]
    rw [hfun]
    convert hd using 1
    simp only [hF']
    push_cast
    field_simp
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hε0)
    (Filter.Eventually.of_forall hmeas) hint
    ((by fun_prop : Measurable (F' z₀)).aestronglyMeasurable) hbound
    (binetKernel_integrableOn.const_mul M) hdiff
  have hJ : binetJ = fun z => ∫ t in Ioi (0 : ℝ), F z t := by
    funext z; rfl
  rw [hJ]
  exact hmain.2.differentiableAt.differentiableWithinAt

/-- PROVED: the identity principle on the right half plane: a function holomorphic on `ℜ z > 0`
that vanishes on the positive real axis vanishes on the half plane, from Mathlib
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`, the half plane being convex
and open and `1` an accumulation point of `(0, ∞)`. -/
theorem eq_zero_of_real_pos_eq_zero (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.re})
    (h0 : ∀ x : ℝ, 0 < x → f (x : ℂ) = 0) (z : ℂ) (hz : 0 < z.re) : f z = 0 := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have han : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} := hf.analyticOnNhd hopen
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := convex_halfSpace_re_gt 0
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  refine han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected h1 ?_ hz
  have hreal : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds |>.trans (by simp)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), f (x : ℂ) = 0 := by
    have hp : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds one_pos
    exact (eventually_nhdsWithin_of_eventually_nhds hp).mono fun x hx => h0 x hx
  exact (hreal.frequently hev.frequently)

/-- PROVED from the leaves: Binet's second formula on the positive real axis. -/
theorem digamma_binet_second_real (x : ℝ) (hx : 0 < x) :
    digamma (x : ℂ) = Complex.log (x : ℂ) - 1 / (2 * (x : ℂ)) - 2 * binetJ (x : ℂ) := by
  set f : ℝ → ℂ := fun y => digamma (y : ℂ) -
    (Complex.log (y : ℂ) - 1 / (2 * (y : ℂ)) - 2 * binetJ (y : ℂ)) with hfdef
  have hstep : ∀ y : ℝ, 0 < y → f (y + 1) = f y := by
    intro y hy
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hy1 : (y : ℂ) + 1 ≠ 0 := by
      have : (0 : ℝ) < y + 1 := by linarith
      exact_mod_cast this.ne'
    have hpole : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := by
      intro m h
      have h' : y = -(m : ℝ) := by exact_mod_cast h
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hd := digamma_apply_add_one (y : ℂ) hpole
    have hJ := binetJ_real_add_one y hy
    simp only [hfdef]
    push_cast
    rw [hd]
    linear_combination hJ
  have hiter : ∀ n : ℕ, f (x + n) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hxn : 0 < x + n := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [Nat.cast_succ, ← add_assoc, hstep _ hxn, ih]
  have hlim : Tendsto (fun n : ℕ => f (x + n)) atTop (𝓝 0) := by
    have h1 := digamma_real_stirling_tendsto x hx
    have h2 := (binetJ_real_tendsto_zero x hx).const_mul 2
    rw [mul_zero] at h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr (fun n => ?_)
    simp only [hfdef]
    push_cast
    ring
  have hconst : Tendsto (fun n : ℕ => f (x + n)) atTop (𝓝 (f x)) := by
    simp only [hiter]; exact tendsto_const_nhds
  have hfx : f x = 0 := tendsto_nhds_unique hconst hlim
  have := hfx
  simp only [hfdef] at this
  exact sub_eq_zero.mp this

/-- Assembly: Binet's second formula, OLBC10 5.9.15, with the exact statement of
`BinetS3.digamma_binet_second`. -/
theorem digamma_binet_second_split (z : ℂ) (hz : 0 < z.re) :
    digamma z = Complex.log z - 1 / (2 * z) -
      2 * ∫ t in Ioi (0 : ℝ),
        (t : ℂ) / (((t : ℂ) ^ 2 + z ^ 2) * ((Real.exp (2 * π * t) : ℂ) - 1)) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  set F : ℂ → ℂ := fun w => digamma w - (Complex.log w - 1 / (2 * w) - 2 * binetJ w) with hF
  have hlog : DifferentiableOn ℂ Complex.log U := by
    intro w hw
    exact (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).differentiableWithinAt
  have hinv : DifferentiableOn ℂ (fun w : ℂ => 1 / (2 * w)) U := by
    intro w hw
    have hw0 : w ≠ 0 := by
      have hw' : 0 < w.re := hw
      intro h; rw [h] at hw'; simp at hw'
    refine (DifferentiableAt.div (differentiableAt_const _)
      ((differentiableAt_const _).mul differentiableAt_id) ?_).differentiableWithinAt
    simpa using hw0
  have hFd : DifferentiableOn ℂ F U :=
    differentiableOn_digamma_re_pos.sub
      ((hlog.sub hinv).sub (differentiableOn_binetJ.const_mul 2))
  have hF0 : ∀ x : ℝ, 0 < x → F (x : ℂ) = 0 := by
    intro x hx
    simp only [hF]
    rw [digamma_binet_second_real x hx]
    ring
  have h := eq_zero_of_real_pos_eq_zero F hFd hF0 z hz
  simp only [hF] at h
  exact sub_eq_zero.mp h

end BinetSecondSplit
end BinetS3
end SqShortLeftLeaves
end LeanLab.HelfgottMajor.Decomp457b

#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.binetKernel_integrableOn
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.norm_binetJ_real_le
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.binetJ_real_tendsto_zero
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.digamma_real_stirling_tendsto
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.differentiableOn_digamma_re_pos
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.norm_sq_add_sq_ge_of_re
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.differentiableOn_binetJ
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.eq_zero_of_real_pos_eq_zero
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.digamma_binet_second_real
#print axioms LeanLab.HelfgottMajor.Decomp457b.SqShortLeftLeaves.BinetS3.BinetSecondSplit.digamma_binet_second_split
