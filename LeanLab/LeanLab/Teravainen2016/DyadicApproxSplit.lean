/-
Split of `paper_dyadic_approximation_input`, the Section 11 estimate of Teravainen 2016,
arXiv 1611.08585v2, pages 44 and 45. Two LEAF lemmas follow the printed reduction: the
Vinogradov cutoff `χ₀` quoted before display (11.1), and the lower bound (11.1) for the sum of
`χ₀ (ξ p + κ)` over primes `p ∈ 𝒫`, `p ∼ N`. The assembly
`paper_dyadic_approximation_input_of_leaves` restates the sealed statement and deduces it with
no `sorry` of its own: a positive sum has a prime with `χ₀ (ξ p + κ) ≠ 0`, and the support of
`χ₀` forces `‖ξ p + κ‖ ≤ η / 2`. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputs

namespace LeanLab.Teravainen2016

open Finset Complex
open scoped Classical

/-! ## Helpers for the Vinogradov smoothing of Section 11 (leaf 1) -/

open MeasureTheory
open scoped FourierTransform

private lemma ind1_apply (x : ℝ) :
    (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) x := by
  rw [Set.indicator_apply]
  congr 1
  simp only [Set.mem_Icc, abs_le]

private lemma ind1_nonneg (x : ℝ) : 0 ≤ (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := by
  split <;> norm_num

private lemma ind1_support {x : ℝ} (h : (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) ≠ 0) : |x| ≤ 1 / 2 := by
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

private lemma ind1_integrable :
    Integrable (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0)) volume := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact ind1_apply x
  rw [hfun]
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (by rw [Real.volume_Icc]; simp)

private lemma ind1_integral : ∫ x : ℝ, (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) = 1 := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact ind1_apply x
  rw [hfun, integral_indicator_const (1 : ℝ) measurableSet_Icc, measureReal_def, Real.volume_Icc]
  norm_num

private lemma ind2_apply (x : ℝ) :
    (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) x := by
  rw [Set.indicator_apply]
  congr 1
  simp only [Set.mem_Icc, abs_le]

private lemma ind2_nonneg (x : ℝ) : 0 ≤ (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) := by
  split <;> norm_num

private lemma ind2_le_one (x : ℝ) : (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) ≤ 1 := by
  split <;> norm_num

private lemma ind2_support {x : ℝ} (h : (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) ≠ 0) : |x| ≤ 1 / 4 := by
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

private lemma ind2_integrable :
    Integrable (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0)) volume := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact ind2_apply x
  rw [hfun]
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (by rw [Real.volume_Icc]; simp)

private lemma ind2_integral : ∫ x : ℝ, (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) = 1 / 2 := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact ind2_apply x
  rw [hfun, integral_indicator_const (1 : ℝ) measurableSet_Icc, measureReal_def, Real.volume_Icc]
  norm_num

/-! ### Fourier transform of an interval indicator -/

private lemma exp_neg_two_pi_mul_I (u : ℝ) :
    Complex.exp (((-(2 * Real.pi * u)) : ℝ) * Complex.I) =
      (Real.cos (2 * Real.pi * u) : ℂ) - (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

private lemma exp_two_pi_mul_I (u : ℝ) :
    Complex.exp (((2 * Real.pi * u) : ℝ) * Complex.I) =
      (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma cosine_pair (a y : ℝ) (ha : 0 < a) (hy : y ≠ 0) :
    ((Real.cos (2 * Real.pi * (a * y)) : ℂ) - (Real.sin (2 * Real.pi * (a * y)) : ℂ) * Complex.I
        - ((Real.cos (2 * Real.pi * (a * y)) : ℂ)
            + (Real.sin (2 * Real.pi * (a * y)) : ℂ) * Complex.I))
      / (((-(2 * Real.pi * y)) : ℝ) * Complex.I)
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero h2 hpi
  have h2pia : (2 * Real.pi * a : ℝ) ≠ 0 := mul_ne_zero h2pi (ne_of_gt ha)
  have hay : (2 * Real.pi * a * y : ℝ) ≠ 0 := mul_ne_zero h2pia hy
  have hpiy : (2 * Real.pi * y : ℝ) ≠ 0 := mul_ne_zero h2pi hy
  have harg : (2 * Real.pi * (a * y) : ℝ) = 2 * Real.pi * a * y := by ring
  have hs : Real.sin (2 * Real.pi * (a * y))
      = Real.sinc (2 * Real.pi * a * y) * (2 * Real.pi * (a * y)) := by
    rw [harg, Real.sinc_of_ne_zero hay]; field_simp
  have key : ((Real.sin (2 * Real.pi * (a * y)) : ℝ) : ℂ)
      = (Real.sinc (2 * Real.pi * a * y) : ℂ) * ((2 * Real.pi * (a * y) : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring
  have hden : (((-(2 * Real.pi * y)) : ℝ) : ℂ) * Complex.I
      = -(↑(2 * Real.pi * y) * Complex.I) := by push_cast; ring
  rw [key, hden]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hq : ((2 * Real.pi * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpiy
  have harg' : (((2 * Real.pi * (a * y)) : ℝ) : ℂ) = ((2 * Real.pi * a * y : ℝ) : ℂ) := by
    rw [harg]
  have hsplit : (((2 * Real.pi * a * y) : ℝ) : ℂ)
      = ((2 * Real.pi * y : ℝ) : ℂ) * ((a : ℝ) : ℂ) := by push_cast; ring
  rw [harg', hsplit]
  push_cast
  have hyc : ((y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp
  ring

private lemma integral_cexp_interval (a : ℝ) (ha : 0 < a) (y : ℝ) :
    ∫ v in (-a : ℝ)..a, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_const, Real.sinc_zero, Complex.real_smul]
    push_cast
    ring
  · have h2 : (2 * Real.pi * y : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    have h : ((-(2 * Real.pi * y)) : ℝ) ≠ 0 := by
      simpa [neg_eq_zero] using h2
    have hc : (((-(2 * Real.pi * y)) : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have hcongr : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
        = Complex.exp ((((-(2 * Real.pi * y)) : ℝ) * Complex.I) * ↑v) := by
      intro v; congr 1; push_cast; ring
    simp only [hcongr]
    rw [integral_exp_mul_complex (a := (-a : ℝ)) (b := a) hc]
    rw [show (((-(2 * Real.pi * y)) : ℝ) * Complex.I) * ((a : ℝ) : ℂ)
        = (((-(2 * Real.pi * (a * y))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show (((-(2 * Real.pi * y)) : ℝ) * Complex.I) * (((-a : ℝ)) : ℂ)
        = (((2 * Real.pi * (a * y))) : ℝ) * Complex.I by push_cast; ring]
    rw [exp_neg_two_pi_mul_I (a * y), exp_two_pi_mul_I (a * y)]
    exact cosine_pair a y ha hy

private lemma fourier_indicator_Icc (a : ℝ) (ha : 0 < a) (y : ℝ) :
    𝓕 (fun x : ℝ => ((if |x| ≤ a then (1 : ℝ) else 0) : ℂ)) y
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
      • ((if |v| ≤ a then (1 : ℝ) else 0) : ℂ)
      = (Set.Icc (-a) a).indicator
          (fun v => Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)) v := by
    intro v
    by_cases hv : |v| ≤ a
    · have hv' : v ∈ Set.Icc (-a) a := by
        rw [Set.mem_Icc]; exact abs_le.mp hv
      rw [if_pos hv, Set.indicator_of_mem hv']
      simp
    · have hv' : v ∉ Set.Icc (-a) a := by
        rw [Set.mem_Icc]; exact fun h => hv (abs_le.mpr h)
      rw [if_neg hv, Set.indicator_of_notMem hv']
      simp
  simp only [hpt]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (-a : ℝ) ≤ a)]
  exact integral_cexp_interval a ha y

/-! ### Real B-splines and their Fourier transforms -/

private lemma conv_real_coe (f g : ℝ → ℝ) (x : ℝ) :
    ((MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ)
      = MeasureTheory.convolution (fun t => ((f t : ℝ) : ℂ)) (fun t => ((g t : ℝ) : ℂ))
          (ContinuousLinearMap.mul ℂ ℂ) volume x := by
  simp only [MeasureTheory.convolution]
  have h := integral_ofReal (𝕜 := ℂ) (μ := volume)
    (f := fun t => ((ContinuousLinearMap.mul ℝ ℝ) (f t)) (g (x - t)))
  refine h.symm.trans ?_
  congr 1 with t
  rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply']
  push_cast
  rfl

private lemma spline_data :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ n, Integrable (u n) volume) ∧
      (∀ n, (∫ x, u n x) = 1) ∧
      (∀ n x, 0 ≤ u n x) ∧
      (∀ n x, u n x ≠ 0 → |x| ≤ ((n : ℝ) + 1) / 2) ∧
      (∀ n y, 𝓕 (fun x => Complex.ofReal (u n x)) y = (Real.sinc (Real.pi * y) : ℂ) ^ (n + 1)) := by
  classical
  let J : ℝ → ℝ := fun x => if |x| ≤ 1 / 2 then (1 : ℝ) else 0
  let u : ℕ → ℝ → ℝ := fun n =>
    Nat.rec J (fun _ prev => MeasureTheory.convolution prev J (ContinuousLinearMap.mul ℝ ℝ) volume) n
  have h0 : u 0 = J := rfl
  have hstep : ∀ k : ℕ, u (k + 1)
      = MeasureTheory.convolution (u k) J (ContinuousLinearMap.mul ℝ ℝ) volume := fun k => rfl
  have hJ : Integrable J volume := ind1_integrable
  have hInt : ∀ n, Integrable (u n) volume := by
    intro n
    induction n with
    | zero => rw [h0]; exact hJ
    | succ k ih => rw [hstep]; exact ih.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hJ
  have hIJ : ∀ n, (∫ x, u n x) = 1 := by
    intro n
    induction n with
    | zero => rw [h0]; exact ind1_integral
    | succ k ih =>
      rw [hstep, MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
        (f := u k) (g := J) (μ := volume) (ν := volume) (hInt k) hJ]
      have hJint : (∫ x, J x) = 1 := ind1_integral
      rw [ih, hJint]
      norm_num
  refine ⟨u, hInt, hIJ, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => intro x; rw [h0]; exact ind1_nonneg x
    | succ k ih =>
      intro x
      rw [hstep]
      exact integral_nonneg (fun t => mul_nonneg (ih t) (ind1_nonneg (x - t)))
  · intro n
    induction n with
    | zero =>
      intro x hx
      rw [h0] at hx
      have h := ind1_support hx
      push_cast
      linarith
    | succ k ih =>
      intro x hx
      rw [hstep] at hx
      have hne : ∃ t, u k t * J (x - t) ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hx ?_
        show (∫ t, ((ContinuousLinearMap.mul ℝ ℝ) (u k t)) (J (x - t))) = 0
        have hzero : (fun t => ((ContinuousLinearMap.mul ℝ ℝ) (u k t)) (J (x - t)))
            = fun _ => (0 : ℝ) := by
          funext t
          rw [ContinuousLinearMap.mul_apply']
          exact hc t
        rw [hzero]; simp
      obtain ⟨t, ht⟩ := hne
      have h1 : u k t ≠ 0 := fun hz => ht (by rw [hz, zero_mul])
      have h2 : J (x - t) ≠ 0 := fun hz => ht (by rw [hz, mul_zero])
      have hk := ih t h1
      have hj := ind1_support h2
      have h3 : |x| ≤ |t| + |x - t| := by
        calc |x| = |t + (x - t)| := by ring_nf
          _ ≤ |t| + |x - t| := abs_add_le _ _
      push_cast at hk ⊢
      linarith
  · intro n
    induction n with
    | zero =>
      intro y
      have h1 : (fun x => Complex.ofReal (u 0 x))
          = fun x => ((if |x| ≤ 1 / 2 then (1 : ℝ) else 0) : ℂ) := by
        funext x
        have hux : u 0 x = (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := by rw [h0]
        rw [hux]
        by_cases hx : |x| ≤ 1 / 2
        · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
        · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
      rw [h1, fourier_indicator_Icc (1 / 2) (by norm_num)]
      have harg : (2 * (1 / 2 : ℝ) * Real.sinc (2 * Real.pi * (1 / 2) * y) : ℝ)
          = Real.sinc (Real.pi * y) := by
        norm_num
        congr 1
        ring
      rw [harg, pow_one]
    | succ k ih =>
      intro y
      have hcoe : (fun x => ((u (k + 1) x : ℝ) : ℂ))
          = MeasureTheory.convolution (fun t => Complex.ofReal (u k t))
              (fun t => Complex.ofReal (J t)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
        rw [hstep]
        funext x
        exact conv_real_coe (u k) J x
      have hJc : (fun t => Complex.ofReal (J t))
          = fun x => ((if |x| ≤ 1 / 2 then (1 : ℝ) else 0) : ℂ) := by
        funext x
        have hJx : J x = (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := rfl
        rw [hJx]
        by_cases hx : |x| ≤ 1 / 2
        · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
        · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
      rw [hcoe, Real.fourier_mul_convolution_eq (f₁ := fun t => Complex.ofReal (u k t))
        (f₂ := fun t => Complex.ofReal (J t)) (hInt k).ofReal (hJ.ofReal) y, ih y,
        hJc, fourier_indicator_Icc (1 / 2) (by norm_num)]
      have harg : (2 * (1 / 2 : ℝ) * Real.sinc (2 * Real.pi * (1 / 2) * y) : ℝ)
          = Real.sinc (Real.pi * y) := by
        norm_num
        congr 1
        ring
      rw [harg, ← pow_succ]

/-! ### The flat bump and its Fourier transform -/

private lemma fourier_spline_scaled (u : ℝ → ℝ) (d : ℕ) (hd : 0 < d) (y : ℝ) :
    𝓕 (fun x : ℝ => Complex.ofReal ((2 * d : ℝ) * u (2 * d * x))) y
      = 𝓕 (fun x : ℝ => Complex.ofReal (u x)) (y / (2 * d)) := by
  have hc : (0 : ℝ) < 2 * d := by positivity
  have hdne : ((2 * d : ℝ)) ≠ 0 := ne_of_gt hc
  have hreal : ∀ (r : ℝ) (z : ℂ), r • z = (r : ℂ) * z := fun r z => rfl
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
        • Complex.ofReal ((2 * d : ℝ) * u (2 * d * x))
      = ((2 * d : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
          * Complex.ofReal (u (2 * d * x))) := by
    intro x
    rw [smul_eq_mul]
    push_cast
    ring
  simp only [hpt, integral_const_mul]
  have hsub : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
        * Complex.ofReal (u (2 * d * x)))
      = ((2 * d : ℝ)⁻¹ : ℂ) * ∫ v : ℝ,
          Complex.exp (↑(-2 * Real.pi * v * (y / (2 * d))) * Complex.I) * Complex.ofReal (u v) := by
    have key : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
          * Complex.ofReal (u (2 * d * x)))
        = fun x : ℝ => (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * (s / (2 * d)) * y) * Complex.I)
            * Complex.ofReal (u s)) (2 * d * x) := by
      funext x
      have h1 : (2 * d * x / (2 * d) : ℝ) = x := by field_simp
      simp only [h1]
    rw [key]
    refine (MeasureTheory.Measure.integral_comp_mul_left
      (g := fun s : ℝ => Complex.exp (↑(-2 * Real.pi * (s / (2 * d)) * y) * Complex.I)
        * Complex.ofReal (u s)) (a := 2 * d)).trans ?_
    rw [abs_of_pos (inv_pos.mpr hc), hreal, Complex.ofReal_inv]
    congr 1
    apply integral_congr_ae
    filter_upwards with v
    have harg : (-2 * Real.pi * (v / (2 * d)) * y) = (-2 * Real.pi * v * (y / (2 * d))) := by
      ring
    rw [harg]
  rw [hsub]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hdne), one_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul]

/-! ### A unit kernel supported in a quarter interval -/

private lemma scaled_spline_data (u : ℕ → ℝ → ℝ)
    (hInt : ∀ n, Integrable (u n) volume) (hIJ : ∀ n, (∫ x, u n x) = 1)
    (hnonneg : ∀ n x, 0 ≤ u n x)
    (hsupp : ∀ n x, u n x ≠ 0 → |x| ≤ ((n : ℝ) + 1) / 2)
    (hF : ∀ n y, 𝓕 (fun x => Complex.ofReal (u n x)) y =
      (Real.sinc (Real.pi * y) : ℂ) ^ (n + 1)) (n : ℕ) :
    ∃ κ : ℝ → ℝ, Integrable κ volume ∧ (∫ x, κ x) = 1 ∧
      (∀ x, 0 ≤ κ x) ∧ (∀ x, κ x ≠ 0 → |x| ≤ 1 / 4) ∧
      (∀ y, 𝓕 (fun x => Complex.ofReal (κ x)) y =
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hD : (0 : ℝ) < 2 * (n + 1) := by positivity
  refine ⟨fun x => (2 * (n + 1) : ℝ) * u n ((2 * (n + 1) : ℝ) * x), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hInt n).comp_mul_left' hD.ne').const_mul _
  · rw [integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hD), hIJ n]
    simp only [smul_eq_mul, mul_one]
    field_simp
  · intro x
    exact mul_nonneg hD.le (hnonneg n _)
  · intro x hx
    have hu : u n ((2 * (n + 1) : ℝ) * x) ≠ 0 := by
      intro h
      apply hx
      dsimp
      rw [h, mul_zero]
    have hb := hsupp n _ hu
    calc
      |x| = |(2 * (n + 1) : ℝ) * x| / (2 * (n + 1) : ℝ) := by
        rw [abs_mul, abs_of_pos hD]
        field_simp
      _ ≤ (((n : ℝ) + 1) / 2) / (2 * (n + 1) : ℝ) :=
        div_le_div_of_nonneg_right hb hD.le
      _ = 1 / 4 := by field_simp; ring
  · intro y
    have hf := fourier_spline_scaled (u n) (n + 1) (Nat.succ_pos n) y
    simp only [Nat.cast_add, Nat.cast_one] at hf
    change 𝓕 (fun x => Complex.ofReal ((2 * (n + 1 : ℝ)) * u n ((2 * (n + 1 : ℝ)) * x))) y = _
    rw [hf, hF n]
    congr 2
    ring

/-! ### The flat bump and its exact Fourier transform -/

private lemma convolution_ind2_apply (κ : ℝ → ℝ) (x : ℝ) :
    MeasureTheory.convolution κ (fun x => if |x| ≤ 1 / 4 then (1 : ℝ) else 0)
        (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ t in (x - 1 / 4)..(x + 1 / 4), κ t := by
  have hpt : ∀ t : ℝ, κ t * (if |x - t| ≤ 1 / 4 then (1 : ℝ) else 0) =
      (Set.Icc (x - 1 / 4) (x + 1 / 4)).indicator κ t := by
    intro t
    by_cases ht : |x - t| ≤ 1 / 4
    · have ht' : t ∈ Set.Icc (x - 1 / 4) (x + 1 / 4) := by
        rw [Set.mem_Icc]
        have h := abs_le.mp ht
        constructor <;> linarith
      rw [if_pos ht, Set.indicator_of_mem ht', mul_one]
    · have ht' : t ∉ Set.Icc (x - 1 / 4) (x + 1 / 4) := by
        intro h
        apply ht
        rw [abs_le]
        rw [Set.mem_Icc] at h
        constructor <;> linarith
      rw [if_neg ht, Set.indicator_of_notMem ht', mul_zero]
  change (∫ t, κ t * (if |x - t| ≤ 1 / 4 then (1 : ℝ) else 0)) = _
  simp only [hpt]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 / 4 ≤ x + 1 / 4)]

private lemma convolution_ind2_continuous (κ : ℝ → ℝ) (hκ : Integrable κ volume) :
    Continuous (MeasureTheory.convolution κ (fun x => if |x| ≤ 1 / 4 then (1 : ℝ) else 0)
      (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  have hprimitive := hκ.continuous_primitive (μ := volume) 0
  have hc : Continuous (fun x : ℝ => (∫ t in (0 : ℝ)..(x + 1 / 4), κ t) -
      ∫ t in (0 : ℝ)..(x - 1 / 4), κ t) :=
    (hprimitive.comp (continuous_id.add continuous_const)).sub
      (hprimitive.comp (continuous_id.sub continuous_const))
  apply hc.congr
  intro x
  rw [intervalIntegral.integral_interval_sub_left hκ.intervalIntegrable hκ.intervalIntegrable]
  exact (convolution_ind2_apply κ x).symm

private lemma bump_data (n : ℕ) :
    ∃ W : ℝ → ℝ, Continuous W ∧ Integrable W volume ∧ (∫ x, W x) = 1 / 2 ∧
      (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ 1) ∧
      (∀ x, W x ≠ 0 → |x| ≤ 1 / 2) ∧
      (∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
        ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
          (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1)) := by
  obtain ⟨u, hInt, hIJ, hnonneg, hsupp, hF⟩ := spline_data
  obtain ⟨κ, hκInt, hκint, hκnonneg, hκsupp, hκF⟩ :=
    scaled_spline_data u hInt hIJ hnonneg hsupp hF n
  let J : ℝ → ℝ := fun x => if |x| ≤ 1 / 4 then 1 else 0
  let W : ℝ → ℝ := MeasureTheory.convolution κ J (ContinuousLinearMap.mul ℝ ℝ) volume
  have hJint : Integrable J volume := ind2_integrable
  have hJ0 : ∀ x, 0 ≤ J x := ind2_nonneg
  have hJ1 : ∀ x, J x ≤ 1 := ind2_le_one
  have hJsupp : ∀ x, J x ≠ 0 → |x| ≤ 1 / 4 := fun x => ind2_support
  refine ⟨W, ?_, hκInt.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hJint,
    ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [W, J]
    exact convolution_ind2_continuous κ hκInt
  · dsimp [W]
    rw [MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      (f := κ) (g := J) (μ := volume) (ν := volume) hκInt hJint]
    rw [hκint]
    change 1 * (∫ x, J x) = 1 / 2
    rw [show (∫ x, J x) = 1 / 2 from ind2_integral]
    norm_num
  · intro x
    dsimp [W]
    exact integral_nonneg (fun t => mul_nonneg (hκnonneg t) (hJ0 (x - t)))
  · intro x
    dsimp [W]
    change (∫ t, κ t * J (x - t)) ≤ 1
    calc
      (∫ t, κ t * J (x - t)) ≤ ∫ t, κ t := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun t => mul_nonneg (hκnonneg t) (hJ0 (x - t)))
        · exact hκInt
        · exact Filter.Eventually.of_forall (fun t => mul_le_of_le_one_right (hκnonneg t) (hJ1 (x - t)))
      _ = 1 := hκint
  · intro x hx
    dsimp [W] at hx
    change (∫ t, κ t * J (x - t)) ≠ 0 at hx
    have hex : ∃ t, κ t * J (x - t) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx
      have hzero : (fun t => κ t * J (x - t)) = fun _ => (0 : ℝ) := by
        funext t
        exact hc t
      rw [hzero]
      exact integral_zero ℝ ℝ
    obtain ⟨t, ht⟩ := hex
    have hκ : κ t ≠ 0 := fun hz => ht (by rw [hz, zero_mul])
    have hJ : J (x - t) ≠ 0 := fun hz => ht (by rw [hz, mul_zero])
    have h1 := hκsupp t hκ
    have h2 := hJsupp (x - t) hJ
    calc
      |x| = |t + (x - t)| := by ring_nf
      _ ≤ |t| + |x - t| := abs_add_le _ _
      _ ≤ 1 / 2 := by linarith
  · intro y
    have hcoe : (fun x => Complex.ofReal (W x)) =
        MeasureTheory.convolution (fun t => Complex.ofReal (κ t))
          (fun t => Complex.ofReal (J t)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x
      exact conv_real_coe κ J x
    rw [hcoe, Real.fourier_mul_convolution_eq (f₁ := fun t => Complex.ofReal (κ t))
      (f₂ := fun t => Complex.ofReal (J t)) hκInt.ofReal hJint.ofReal y, hκF y]
    have hJcoe : (fun t => Complex.ofReal (J t)) =
        fun x => ((if |x| ≤ 1 / 4 then (1 : ℝ) else 0) : ℂ) := by
      funext x
      dsimp [J]
      split_ifs <;> simp
    rw [hJcoe, fourier_indicator_Icc (1 / 4) (by norm_num)]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) * y = Real.pi * y / 2 := by ring
    rw [harg]
    push_cast
    ring

private lemma fourier_comp_div_real (W : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (y : ℝ) :
    𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) y =
      (η : ℂ) * 𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hkey : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I) *
        Complex.ofReal (W (x / η))) = fun x : ℝ =>
      (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * (η * y)) * Complex.I) *
        Complex.ofReal (W s)) (η⁻¹ * x) := by
    funext x
    have hw : η⁻¹ * x = x / η := by field_simp
    rw [hw]
    congr 1
    push_cast
    field_simp [hη.ne']
  rw [hkey]
  refine (MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * (η * y)) * Complex.I) *
      Complex.ofReal (W s)) (a := η⁻¹)).trans ?_
  rw [inv_inv, abs_of_pos hη, Complex.real_smul]

private lemma abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hx)).2
  rw [inv_mul_cancel₀ (abs_ne_zero.mpr hx)]
  exact Real.abs_sin_le_one x

private lemma bump_fourier_norm_le (W : ℝ → ℝ) (n : ℕ)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {y : ℝ} (hy : y ≠ 0) :
    ‖𝓕 (fun x => Complex.ofReal (W x)) y‖ ≤
      (2 * (n + 1) : ℝ) ^ (n + 1) / (Real.pi ^ (n + 2) * |y| ^ (n + 2)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hA : Real.pi * y / 2 ≠ 0 := by positivity
  have hB : Real.pi * y / (2 * (n + 1)) ≠ 0 := by positivity
  rw [hWF y, norm_mul, norm_pow]
  calc
    ‖((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ)‖ *
        ‖(Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ)‖ ^ (n + 1) =
        (1 / 2 * |Real.sinc (Real.pi * y / 2)|) *
          |Real.sinc (Real.pi * y / (2 * (n + 1)))| ^ (n + 1) := by
            simp [abs_mul]
    _ ≤ (1 / 2 * |Real.pi * y / 2|⁻¹) *
          |Real.pi * y / (2 * (n + 1))|⁻¹ ^ (n + 1) := by
            gcongr
            · exact abs_sinc_le_inv_abs hA
            · exact abs_sinc_le_inv_abs hB
    _ = (2 * (n + 1) : ℝ) ^ (n + 1) / (Real.pi ^ (n + 2) * |y| ^ (n + 2)) := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn]
      norm_num
      simp only [div_pow, mul_pow]
      field_simp [hy, Real.pi_ne_zero, abs_ne_zero.mpr hy]
      ring

private lemma scaled_fourier_bounds (W : ℝ → ℝ) (n : ℕ)
    (hWInt : Integrable W volume) (hWint : (∫ x, W x) = 1 / 2)
    (hW0 : ∀ x, 0 ≤ W x)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {η : ℝ} (hη : 0 < η) {r : ℤ} (hr : r ≠ 0) :
    ‖𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) (r : ℝ)‖ ≤
        (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) ∧
      ‖𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) (r : ℝ)‖ ≤ η / 2 := by
  have hrc : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hnorm : ∀ x : ℝ, ‖Complex.ofReal (W x)‖ = W x := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 x)]
  constructor
  · rw [fourier_comp_div_real W hη, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη]
    calc
      η * ‖𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * (r : ℝ))‖ ≤
          η * ((2 * (n + 1) : ℝ) ^ (n + 1) /
            (Real.pi ^ (n + 2) * |η * (r : ℝ)| ^ (n + 2))) := by
              gcongr
              exact bump_fourier_norm_le W n hWF (mul_ne_zero hη.ne' hrc)
      _ = (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
            (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) := by
              rw [abs_mul, abs_of_pos hη, mul_pow]
              field_simp [hη.ne', Real.pi_ne_zero, hrc]
              ring
  · rw [fourier_comp_div_real W hη, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη]
    calc
      η * ‖𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * (r : ℝ))‖ ≤
          η * ∫ x : ℝ, ‖Complex.ofReal (W x)‖ := by
            gcongr
            exact Real.norm_fourier_le_integral_norm _ _
      _ = η * (1 / 2) := by simp_rw [hnorm]; rw [hWint]
      _ = η / 2 := by ring

private lemma fourier_unit_apply (m : ℤ) (t : ℝ) :
    fourier m (t : UnitAddCircle) = exp (2 * Real.pi * I * m * t) := by
  rw [fourier_coe_apply]
  norm_num

private lemma cutoff_except_tail (W : ℝ → ℝ) (n : ℕ)
    (hWcont : Continuous W) (hWInt : Integrable W volume)
    (hWint : (∫ x, W x) = 1 / 2) (hW0 : ∀ x, 0 ≤ W x)
    (hWsupp : ∀ x, W x ≠ 0 → |x| ≤ 1 / 2)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ c : ℤ → ℂ, c 0 = 0 ∧ Summable (fun r => ‖c r‖) ∧
      (∀ t : ℝ, (W ((t - round t) / η) : ℂ) = ((η / 2 : ℝ) : ℂ) +
        ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) ∧
      (∀ r, ‖c r‖ ≤ η / 2) ∧
      (∀ {r : ℤ}, r ≠ 0 → ‖c r‖ ≤
        (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2))) := by
  let f : ℝ → ℂ := fun x => Complex.ofReal (W (x / η))
  let c : ℤ → ℂ := fun r => if r = 0 then 0 else 𝓕 f (r : ℝ)
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
    (Real.pi ^ (n + 2) * η ^ (n + 2))
  have hbase : Summable (fun r : ℤ => 1 / |(r : ℝ)| ^ (n + 2)) := by
    have hb : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hs := Real.summable_abs_int_rpow hb
    have heq : (fun r : ℤ => |(r : ℝ)| ^ (-((n + 2 : ℕ) : ℝ))) =
        fun r : ℤ => 1 / |(r : ℝ)| ^ (n + 2) := by
      funext r
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, one_div]
    exact heq ▸ hs
  have hpow : Summable (fun r : ℤ => K * (1 / |(r : ℝ)| ^ (n + 2))) :=
    hbase.mul_left K
  have hbound : ∀ {r : ℤ}, r ≠ 0 → ‖𝓕 f (r : ℝ)‖ ≤ K * (1 / |(r : ℝ)| ^ (n + 2)) := by
    intro r hr
    have hrc : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    calc
      ‖𝓕 f (r : ℝ)‖ ≤ (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) := by
            simpa [f, norm_norm] using
              (scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).1
      _ = K * (1 / |(r : ℝ)| ^ (n + 2)) := by
        dsimp [K]
        field_simp [hη.ne', hrc, Real.pi_ne_zero]
  have hFf : Summable (fun r : ℤ => 𝓕 f (r : ℝ)) := by
    apply hpow.of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne 0] with r hr
    simpa using hbound hr
  have hcnorm : Summable (fun r : ℤ => ‖c r‖) := by
    apply Summable.of_nonneg_of_le (fun r => norm_nonneg (c r)) _ hpow
    intro r
    by_cases hr : r = 0
    · subst r
      simp [c]
    · simpa [c, hr] using hbound hr
  have hcont : Continuous f := by
    exact Complex.continuous_ofReal.comp (hWcont.comp (continuous_id.div_const η))
  have hzero_of_abs : ∀ {x : ℝ}, η / 2 < |x| → f x = 0 := by
    intro x hx
    have hw : W (x / η) = 0 := by
      by_contra hne
      have hb := hWsupp _ hne
      rw [abs_div, abs_of_pos hη] at hb
      have hle := (div_le_iff₀ hη).mp hb
      linarith
    simp [f, hw]
  have hfO : f =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound'
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_lt_atBot (-(η / 2))] with x hx
      have hxa : η / 2 < |x| := by
        rw [abs_of_neg (by linarith : x < 0)]
        linarith
      rw [hzero_of_abs hxa]
      simpa using norm_nonneg (|x| ^ (-2 : ℝ))
    · filter_upwards [Filter.eventually_gt_atTop (η / 2)] with x hx
      have hxa : η / 2 < |x| := by
        rw [abs_of_pos (by linarith : 0 < x)]
        exact hx
      rw [hzero_of_abs hxa]
      simpa using norm_nonneg (|x| ^ (-2 : ℝ))
  have hFzero : 𝓕 f 0 = ((η / 2 : ℝ) : ℂ) := by
    rw [fourier_comp_div_real W hη]
    have hWzero : 𝓕 (fun x : ℝ => Complex.ofReal (W x)) 0 = ((1 / 2 : ℝ) : ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      have hcast : (∫ v : ℝ, (W v : ℂ)) = ((∫ v : ℝ, W v : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := volume) (f := W)
      rw [hcast, hWint]
    rw [mul_zero, hWzero]
    push_cast
    ring
  refine ⟨c, by simp [c], hcnorm, ?_, ?_, ?_⟩
  · intro t
    have hleft : ∑' m : ℤ, f (t + m) = f (t - round t) := by
      rw [tsum_eq_single (-round t)]
      · congr 2
        push_cast
        ring
      · intro m hm
        by_contra hne
        have hw : W ((t + (m : ℝ)) / η) ≠ 0 := by
          simpa [f] using hne
        have hb := hWsupp _ hw
        rw [abs_div, abs_of_pos hη] at hb
        have hle := (div_le_iff₀ hη).mp hb
        have hsmall : |t + (m : ℝ)| < 1 / 2 := by linarith
        have hcenter : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
        have hdiff : ((m + round t : ℤ) : ℝ) =
            (t + (m : ℝ)) - (t - (round t : ℝ)) := by
          push_cast
          ring
        have hlt : |((m + round t : ℤ) : ℝ)| < 1 := by
          rw [hdiff]
          calc
            |(t + (m : ℝ)) - (t - (round t : ℝ))| ≤
                |t + (m : ℝ)| + |t - (round t : ℝ)| := by
              rw [sub_eq_add_neg]
              calc
                |(t + (m : ℝ)) + -(t - (round t : ℝ))| ≤
                    |t + (m : ℝ)| + |-(t - (round t : ℝ))| := abs_add_le _ _
                _ = |t + (m : ℝ)| + |t - (round t : ℝ)| := by rw [abs_neg]
            _ < 1 := by linarith
        have hz : m + round t = 0 := by
          have hzabs : |m + round t| < 1 := by exact_mod_cast hlt
          have hzrange := abs_lt.mp hzabs
          omega
        exact hm (by omega)
    have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
      hcont (by norm_num : (1 : ℝ) < 2) hfO hFf t
    calc
      (W ((t - round t) / η) : ℂ) = f (t - round t) := rfl
      _ = ∑' m : ℤ, f (t + m) := hleft.symm
      _ = ∑' m : ℤ, 𝓕 f m * fourier m (t : UnitAddCircle) := hpois
      _ = 𝓕 f 0 + ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * t) := by
        have hfour : Summable (fun m : ℤ => 𝓕 f m * fourier m (t : UnitAddCircle)) := by
          apply hpow.of_norm_bounded_eventually
          filter_upwards [Filter.eventually_cofinite_ne 0] with m hm
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          simpa using hbound hm
        rw [hfour.tsum_eq_add_tsum_ite 0]
        congr 1
        · simp [fourier_unit_apply]
        · apply tsum_congr
          intro m
          by_cases hm : m = 0
          · subst m
            simp [c, fourier_unit_apply]
          · simp [c, hm, fourier_unit_apply]
      _ = ((η / 2 : ℝ) : ℂ) + ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * t) := by
        rw [hFzero]
  · intro r
    by_cases hr : r = 0
    · subst r
      simp [c]
      positivity
    · simpa [c, hr] using (scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).2
  · intro r hr
    simpa [c, hr] using (scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).1

/-! ### An integer power-series tail -/

private lemma int_rpow_tail_le {p R : ℝ} (hp : 1 < p) (hR : 0 ≤ R) :
    (∑' r : ℤ, if R < |(r : ℝ)| then |(r : ℝ)| ^ (-p) else 0) ≤
      (2 + 2 / (p - 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - p) := by
  let g : ℤ → ℝ := fun r => if R < |(r : ℝ)| then |(r : ℝ)| ^ (-p) else 0
  have hfull : Summable (fun r : ℤ => |(r : ℝ)| ^ (-p)) := Real.summable_abs_int_rpow hp
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hfull
    · dsimp [g]
      split_ifs <;> positivity
    · dsimp [g]
      split_ifs
      · exact le_rfl
      · positivity
  have hgNat : Summable (fun n : ℕ => g n) := hg.comp_injective Nat.cast_injective
  have hgNeg : Summable (fun n : ℕ => g (-(n + 1))) := by
    apply hg.comp_injective
    intro a b hab
    have hc : (a : ℤ) = b := by linarith
    exact_mod_cast hc
  have hg0 : g 0 = 0 := by simp [g, hR]
  have hneg_sum : (∑' n : ℕ, g (-(n + 1))) = ∑' n : ℕ, g (n + 1) := by
    apply tsum_congr
    intro n
    dsimp [g]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_one, abs_neg]
  have hneg_full : (∑' n : ℕ, g (-(n + 1))) = ∑' n : ℕ, g n := by
    rw [hneg_sum]
    have hg1 : Summable (fun n : ℕ => g (n + 1)) :=
      (hgNat.comp_injective Nat.succ_injective)
    have h := hgNat.tsum_eq_zero_add
    convert h.symm using 1 <;> simp [hg0]
  have hsign : (∑' r : ℤ, g r) = 2 * ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hgNat hgNeg, hneg_full]
    ring
  have hg_of_le {n : ℕ} {N : ℕ} (hn : n < N + 1) (hNR : (N : ℝ) ≤ (⌊R⌋₊ : ℝ)) :
      g n = 0 := by
    have hnf : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    have hnc : (n : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp hn)
    have hnR : ¬ R < (n : ℝ) := by linarith
    simp [g, hnR]
  have htail (N : ℕ) (hNR : (N : ℝ) ≤ (⌊R⌋₊ : ℝ)) :
      (∑' n : ℕ, g n) = ∑' n : ℕ, g (n + N + 1) := by
    have h := hgNat.sum_add_tsum_nat_add (N + 1)
    have hz : ∑ n ∈ Finset.range (N + 1), g n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact hg_of_le (Finset.mem_range.mp hn) hNR
    rw [hz, zero_add] at h
    exact h.symm
  have hIntegral (N : ℕ) (hN : 0 < N) (hRN : R < (N : ℝ) + 1) :
      (∑' n : ℕ, g (n + N + 1)) ≤ ((N : ℝ)) ^ (1 - p) / (p - 1) := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Ici (N : ℝ)) := by
      exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
        (fun x hx => lt_of_lt_of_le hNr hx)
    have hint : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hNr
    have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ t ^ (-p) := by
      intro t ht
      have ht' : (N : ℝ) < t := ht
      exact Real.rpow_nonneg (hNr.trans ht').le _
    calc
      (∑' n : ℕ, g (n + N + 1)) =
          ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
            apply tsum_congr
            intro n
            have hn : R < ((n + N + 1 : ℕ) : ℝ) := by
              have hnn : ((N : ℝ) + 1) ≤ ((n + N + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : N + 1 ≤ n + N + 1)
              exact hRN.trans_le hnn
            let m : ℤ := (n + N + 1 : ℕ)
            have hm : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
            have hRm : R < (m : ℝ) := hn
            change g m = (m : ℝ) ^ (-p)
            dsimp [g]
            rw [abs_of_pos hm, if_pos hRm]
      _ ≤ ∫ x in Set.Ioi (N : ℝ), x ^ (-p) :=
        hanti.tsum_comp_add_le_integral N hint hnonneg
      _ = ((N : ℝ)) ^ (1 - p) / (p - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hNr]
        have he : -p + 1 = 1 - p := by ring
        rw [he]
        field_simp [show p - 1 ≠ 0 by linarith, show 1 - p ≠ 0 by linarith]
        ring
  change (∑' r : ℤ, g r) ≤ _
  rw [hsign]
  by_cases hR1 : R < 1
  · have hN0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR1
    have htail1 : (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := hgNat.tsum_eq_zero_add
    have hg1 : Summable (fun n : ℕ => g (n + 1)) :=
      (hgNat.comp_injective Nat.succ_injective)
    have htail2 : (∑' n : ℕ, g (n + 1)) = g 1 + ∑' n : ℕ, g (n + 2) := by
      have h := hg1.tsum_eq_zero_add
      convert h using 1 <;> simp [add_assoc]
    have hg1le : g 1 ≤ 1 := by
      dsimp [g]
      split_ifs <;> simp
    have hint1 : (∑' n : ℕ, g (n + 2)) ≤ 1 / (p - 1) := by
        have hh := hIntegral 1 (by norm_num) (by norm_num; linarith)
        calc
          (∑' n : ℕ, g (n + 2)) = ∑' n : ℕ, g ((n : ℤ) + (1 : ℕ) + 1) := by
            apply tsum_congr
            intro n
            exact congrArg g (by push_cast; ring)
          _ ≤ 1 / (p - 1) := by simpa using hh
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = 1 := by rw [hN0]; norm_num
    rw [hmax, Real.one_rpow, mul_one]
    calc
      2 * ∑' n : ℕ, g n = 2 * (0 + (g 1 + ∑' n : ℕ, g (n + 2))) := by
        rw [htail1, htail2, hg0]
      _ ≤ 2 * (0 + (1 + 1 / (p - 1))) := by gcongr
      _ = 2 + 2 / (p - 1) := by ring
  · have hRge : 1 ≤ R := le_of_not_gt hR1
    have hN : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hRge
    have hNR : (⌊R⌋₊ : ℝ) ≤ (⌊R⌋₊ : ℝ) := le_rfl
    have hRN : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = (⌊R⌋₊ : ℝ) := max_eq_right (by exact_mod_cast hN)
    rw [hmax, htail ⌊R⌋₊ hNR]
    have hi := hIntegral ⌊R⌋₊ hN hRN
    calc
      2 * ∑' n : ℕ, g (↑n + ↑⌊R⌋₊ + 1) ≤
          2 * ((⌊R⌋₊ : ℝ) ^ (1 - p) / (p - 1)) :=
        mul_le_mul_of_nonneg_left hi (by norm_num)
      _ ≤ (2 + 2 / (p - 1)) * (⌊R⌋₊ : ℝ) ^ (1 - p) := by
        have hA : 0 ≤ (⌊R⌋₊ : ℝ) ^ (1 - p) := by positivity
        have hq : 0 < p - 1 := by linarith
        rw [show (2 + 2 / (p - 1)) * (⌊R⌋₊ : ℝ) ^ (1 - p) =
          2 * ((⌊R⌋₊ : ℝ) ^ (1 - p) / (p - 1)) + 2 * (⌊R⌋₊ : ℝ) ^ (1 - p) by ring]
        nlinarith [hA]

private lemma integer_tail_bound_of_coefficients {K R : ℝ} {n : ℕ} {c : ℤ → ℂ}
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hc : ∀ r : ℤ, r ≠ 0 → ‖c r‖ ≤ K / |(r : ℝ)| ^ (n + 2)) :
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
      K * (2 + 2 / ((n : ℝ) + 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
  let a : ℤ → ℝ := fun r => if R < |(r : ℝ)| then |(r : ℝ)| ^ (-((n : ℝ) + 2)) else 0
  let b : ℤ → ℝ := fun r => if R < |(r : ℝ)| then ‖c r‖ else 0
  have hfull : Summable (fun r : ℤ => |(r : ℝ)| ^ (-((n : ℝ) + 2))) := by
    have hb : (1 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
    exact Real.summable_abs_int_rpow hb
  have hpoint : ∀ r, b r ≤ K * a r := by
    intro r
    dsimp [a, b]
    by_cases hrR : R < |(r : ℝ)|
    · have hr : r ≠ 0 := by
        intro hr
        subst r
        simp at hrR
        linarith
      rw [if_pos hrR, if_pos hrR]
      have h := hc r hr
      calc
        ‖c r‖ ≤ K / |(r : ℝ)| ^ (n + 2) := h
        _ = K * (|(r : ℝ)| ^ ((n : ℝ) + 2))⁻¹ := by
          rw [div_eq_mul_inv]
          congr 2
          rw [← Real.rpow_natCast]
          congr 3
          push_cast
          ring
        _ = K * |(r : ℝ)| ^ (-((n : ℝ) + 2)) := by
          rw [Real.rpow_neg (abs_nonneg _)]
    · rw [if_neg hrR, if_neg hrR]
      positivity
  have ha0 : Summable a := by
    apply Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hfull
    · dsimp [a]
      split_ifs <;> positivity
    · dsimp [a]
      split_ifs
      · exact le_rfl
      · positivity
  have ha : Summable (fun r => K * a r) := ha0.mul_left K
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le (fun r => ?_) hpoint ha
    dsimp [b]
    positivity
  calc
    (∑' r : ℤ, b r) ≤ ∑' r : ℤ, K * a r := hb.tsum_le_tsum hpoint ha
    _ = K * ∑' r : ℤ, a r := tsum_mul_left
    _ ≤ K * ((2 + 2 / (((n : ℝ) + 2) - 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^
        (1 - ((n : ℝ) + 2))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact int_rpow_tail_le (by exact_mod_cast (by omega : 1 < n + 2)) hR
    _ = K * (2 + 2 / ((n : ℝ) + 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
      ring

private lemma large_tail_envelope (C s L η : ℝ) (hC : 2 ≤ C) (hs : 32 ≤ s)
    (hL : L = s ^ C) (hη : η = Real.exp (-s)) :
    let d := Nat.ceil s + 3
    (2 + 2 / (d : ℝ)) / Real.pi * (4 * (d : ℝ) / (Real.pi * L)) ^ d * L / η ≤
      32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
  let d := Nat.ceil s + 3
  let U : ℝ := 2 + 2 / (d : ℝ)
  let q : ℝ := 4 * (d : ℝ) / (Real.pi * L)
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hLge : s ^ 2 ≤ L := by
    calc
      s ^ 2 = s ^ (2 : ℝ) := (Real.rpow_two s).symm
      _ ≤ s ^ C := Real.rpow_le_rpow_of_exponent_le hs1 hC
      _ = L := hL.symm
  have hdpos : (0 : ℝ) < d := by dsimp [d]; positivity
  have hds : (d : ℝ) ≤ 2 * s := by
    have hc : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
    dsimp [d]
    push_cast
    linarith
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hU : U ≤ 4 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega)
    have hq : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hdpos).2
      nlinarith
    dsimp [U]
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hb0 : 0 < 8 / (Real.pi * s) := by positivity
  have hb1 : 0 < 4 / s := by positivity
  have hq : q ≤ 8 / (Real.pi * s) := by
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * L)
      (by positivity : 0 < Real.pi * s)).2
    calc
      (4 * (d : ℝ)) * (Real.pi * s) ≤ (8 * s) * (Real.pi * s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [hds]
      _ = 8 * (Real.pi * s ^ 2) := by ring
      _ ≤ 8 * (Real.pi * L) := by gcongr
  have hb01 : 8 / (Real.pi * s) < 1 := by
    have hb14 : 4 / s < 1 := (div_lt_one hs0).2 (by norm_num; linarith)
    apply lt_of_le_of_lt _ hb14
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * s) hs0).2
    nlinarith [Real.pi_gt_three, hs0]
  have hb_le : 8 / (Real.pi * s) ≤ 4 / s := by
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * s) hs0).2
    nlinarith [Real.pi_gt_three, hs0]
  have h14 : (4 : ℝ) / s ≤ 1 / 4 := by
    apply (div_le_iff₀ hs0).2
    norm_num
    linarith
  have hb1one : (4 : ℝ) / s < 1 := (div_lt_one hs0).2 (by norm_num; linarith)
  have hqL : q * L = 4 * (d : ℝ) / Real.pi := by
    dsimp [q]
    field_simp [hLpos.ne']
  have hqpow : q ^ d * L = q ^ (d - 1) * (q * L) := by
    calc
      q ^ d * L = q ^ (d - 1) * q * L := by
        rw [show d = d - 1 + 1 by omega, pow_succ]
        congr 1
      _ = q ^ (d - 1) * (q * L) := by ring
  have hceil : Nat.ceil s ≤ d - 1 := by dsimp [d]; omega
  have hp0 : (8 / (Real.pi * s)) ^ (d - 1) ≤ (8 / (Real.pi * s)) ^ Nat.ceil s :=
    pow_le_pow_of_le_one hb0.le hb01.le hceil
  have hp1 : (8 / (Real.pi * s)) ^ Nat.ceil s ≤ (4 / s) ^ Nat.ceil s := by gcongr
  have hp2 : (4 / s) ^ Nat.ceil s ≤ (4 / s) ^ s := by
    calc
      (4 / s) ^ Nat.ceil s = (4 / s) ^ ((Nat.ceil s : ℝ)) :=
        (Real.rpow_natCast (4 / s) (Nat.ceil s)).symm
      _ ≤ (4 / s) ^ s := Real.rpow_le_rpow_of_exponent_ge hb1 hb1one.le (Nat.le_ceil s)
  have hp3 : (4 / s) ^ s ≤ (1 / 4 : ℝ) ^ s :=
    Real.rpow_le_rpow hb1.le h14 hs0.le
  have heta : L / η = L * Real.exp s := by
    rw [hη, Real.exp_neg]
    field_simp [Real.exp_ne_zero s]
  change U / Real.pi * q ^ d * L / η ≤ _
  calc
    U / Real.pi * q ^ d * L / η = U / Real.pi * (q ^ (d - 1) * (q * L)) / η := by
      rw [← hqpow]
      ring
    _ = U / Real.pi * q ^ (d - 1) * (4 * (d : ℝ) / Real.pi) / η := by
      rw [hqL]
      ring
    _ ≤ 4 / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) / η := by
      apply div_le_div_of_nonneg_right _ hηpos.le
      calc
        U / Real.pi * q ^ (d - 1) * (4 * (d : ℝ) / Real.pi) ≤
            U / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) := by
              have hqpow' : q ^ (d - 1) ≤ (8 / (Real.pi * s)) ^ (d - 1) := by gcongr
              have hd : 4 * (d : ℝ) / Real.pi ≤ 8 * s / Real.pi := by
                apply div_le_div_of_nonneg_right _ Real.pi_pos.le
                nlinarith [hds]
              gcongr
        _ ≤ 4 / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) := by
              gcongr
    _ = 32 / Real.pi ^ 2 * s * (8 / (Real.pi * s)) ^ (d - 1) / η := by
      field_simp [Real.pi_ne_zero, hηpos.ne']
      ring
    _ ≤ 32 / Real.pi ^ 2 * s * (8 / (Real.pi * s)) ^ Nat.ceil s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (4 / s) ^ Nat.ceil s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (4 / s) ^ s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s / η := by gcongr
    _ = 32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
      rw [hη, Real.exp_neg]
      field_simp [Real.exp_ne_zero s]

private lemma cutoff_tail_simplified {n : ℕ} {η L R : ℝ} {c : ℤ → ℂ}
    (hη : 0 < η) (hL : 0 < L) (hR : 1 ≤ R) (hRL : R = η⁻¹ * L)
    (hc : ∀ r : ℤ, r ≠ 0 → ‖c r‖ ≤
      (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
        (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2))) :
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
      (2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1) := by
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) / (Real.pi ^ (n + 2) * η ^ (n + 2))
  let U : ℝ := 2 + 2 / (n + 1 : ℝ)
  let q : ℝ := 4 * (n + 1 : ℝ) / (Real.pi * L)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hN : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hR
  have hNpos : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hN
  have hNle : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
  have hRN : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
  have hRtwo : R ≤ 2 * (⌊R⌋₊ : ℝ) := by
    have hN1 : (1 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hN
    nlinarith
  have hpow : (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) ≤
      (2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1)) := by
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = (⌊R⌋₊ : ℝ) :=
      max_eq_right (by exact_mod_cast hN)
    rw [hmax]
    have hexp : 1 - ((n : ℝ) + 2) = -((n : ℝ) + 1) := by ring
    rw [hexp]
    have hanti : (⌊R⌋₊ : ℝ) ^ (-((n : ℝ) + 1)) ≤ (R / 2) ^ (-((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    calc
      (⌊R⌋₊ : ℝ) ^ (-((n : ℝ) + 1)) ≤ (R / 2) ^ (-((n : ℝ) + 1)) := hanti
      _ = (2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1)) := by
        rw [Real.div_rpow hR0.le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ)) by push_cast; ring,
          Real.rpow_natCast, div_eq_mul_inv, inv_inv]
        ring
  have htail := integer_tail_bound_of_coefficients (K := K) (R := R) (n := n)
    (c := c) (by dsimp [K]; positivity) hR0.le (by simpa [K, div_div] using hc)
  calc
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
        K * U * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
          simpa [U] using htail
    _ ≤ K * U * ((2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1))) := by
      have hK0 : 0 ≤ K * U := by dsimp [K, U]; positivity
      exact mul_le_mul_of_nonneg_left hpow hK0
    _ = U / Real.pi * q ^ (n + 1) := by
      rw [show -((n : ℝ) + 1) = -(((n + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hR0.le, Real.rpow_natCast]
      dsimp [K, U, q]
      rw [hRL]
      simp only [div_pow, mul_pow, inv_pow]
      field_simp [hη.ne', hL.ne', Real.pi_ne_zero]
      have hp : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 ^ (n + 1) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      rw [hp]
      ring

private lemma finite_tail_envelope (C s L η S : ℝ) (hC : 2 ≤ C) (hs1 : 1 ≤ s)
    (hsS : s ≤ S) (hS : 32 ≤ S) (hL : L = s ^ C) (hη : η = Real.exp (-s)) :
    let d := Nat.ceil s + 3
    (2 + 2 / (d : ℝ)) / Real.pi * (4 * (d : ℝ) / (Real.pi * L)) ^ d * L / η ≤
      4 / Real.pi * (4 * ((Nat.ceil S : ℝ) + 3) / Real.pi) ^ (Nat.ceil S + 3) *
        S ^ C * Real.exp S := by
  let d := Nat.ceil s + 3
  let D := Nat.ceil S + 3
  let U : ℝ := 2 + 2 / (d : ℝ)
  let q : ℝ := 4 * (d : ℝ) / (Real.pi * L)
  let B : ℝ := 4 * ((Nat.ceil S : ℝ) + 3) / Real.pi
  have hs0 : 0 < s := by linarith
  have hS0 : 0 < S := by linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hLge : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_rpow hs1 (show 0 ≤ C by linarith)
  have hLle : L ≤ S ^ C := by
    rw [hL]
    exact Real.rpow_le_rpow (by linarith) hsS (by linarith)
  have hcs : Nat.ceil s ≤ Nat.ceil S := Nat.ceil_le.2 (hsS.trans (Nat.le_ceil S))
  have hdD : d ≤ D := by dsimp [d, D]; omega
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hU : U ≤ 4 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega)
    have hq : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ (by dsimp [d] at hd1 ⊢; positivity)).2
      nlinarith
    dsimp [U]
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 4 * (d : ℝ) / Real.pi := by
    dsimp [q]
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * L) Real.pi_pos).2
    have hmul := mul_le_mul_of_nonneg_left hLge
      (show 0 ≤ 4 * (d : ℝ) * Real.pi by positivity)
    nlinarith
  have hbase : 4 * (d : ℝ) / Real.pi ≤ B := by
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
    dsimp [d, D] at hdD' ⊢
    push_cast at hdD' ⊢
    exact mul_le_mul_of_nonneg_left hdD' (by norm_num : (0 : ℝ) ≤ 4)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [show (0 : ℝ) ≤ Nat.ceil S from Nat.cast_nonneg _, Real.pi_lt_d2]
  have heta : L / η = L * Real.exp s := by
    rw [hη, Real.exp_neg]
    field_simp [Real.exp_ne_zero s]
  change U / Real.pi * q ^ d * L / η ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp S
  calc
    U / Real.pi * q ^ d * L / η = U / Real.pi * q ^ d * L * Real.exp s := by
      rw [hη, Real.exp_neg]
      field_simp [Real.exp_ne_zero s]
    _ ≤ 4 / Real.pi * q ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * (4 * (d : ℝ) / Real.pi) ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp S := by gcongr

/-- LEAF: page 44, the cutoff `χ₀` chosen before display (11.1) as in the cited reference [14],
going back to Vinogradov. For each constant `C ≥ 2` there is `A₀ > 0` such that for every
`0 < η < 1` some `χ₀` satisfies `0 ≤ χ₀ ≤ 1`, `χ₀ (t) = 0` when `‖t‖ > η / 2`,
`χ₀ (t) = η / 2 + ∑_{r ≠ 0} c(r) e(r t)` with `c(r) ≪ η`, and
`∑_{|r| > R} |c(r)| ≪ R⁻¹` for `R = η⁻¹ (log η⁻¹)^C`. Class MEDIUM: a Vinogradov smoothing
with smoothness order of size `log η⁻¹`. -/
theorem leaf_vinogradov_cutoff_S11 (C : ℝ) (hC : 2 ≤ C) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (χ₀ : ℝ → ℝ) (c : ℤ → ℂ),
        (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) ∧
        (∀ t, η / 2 < distInt t → χ₀ t = 0) ∧
        c 0 = 0 ∧ Summable (fun r => ‖c r‖) ∧
        (∀ t, (χ₀ t : ℂ) = ((η / 2 : ℝ) : ℂ) + ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) ∧
        (∀ r, ‖c r‖ ≤ A₀ * η) ∧
        (∑' r : ℤ, (if η⁻¹ * Real.log η⁻¹ ^ C < |(r : ℝ)| then ‖c r‖ else 0)) ≤
          A₀ / (η⁻¹ * Real.log η⁻¹ ^ C) := by
  have hlog₄ : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hb : 0 < Real.log 4 - 1 := by linarith
  have hg : Filter.Tendsto (fun s : ℝ => s * ((1 / 4 : ℝ) ^ s) * Real.exp s)
      Filter.atTop (nhds 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := (1 : ℝ))
      (b := Real.log 4 - 1) hb
    apply ht.congr'
    filter_upwards with s
    have hbase : ((1 / 4 : ℝ) ^ s) = Real.exp (-Real.log 4 * s) := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (1 / 4 : ℝ)),
        show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
    change s ^ (1 : ℝ) * Real.exp (-(Real.log 4 - 1) * s) =
      s * ((1 / 4 : ℝ) ^ s) * Real.exp s
    calc
      s ^ (1 : ℝ) * Real.exp (-(Real.log 4 - 1) * s) =
          s ^ (1 : ℝ) * Real.exp ((-Real.log 4 * s) + s) := by congr 1; ring
      _ = s ^ (1 : ℝ) * (Real.exp (-Real.log 4 * s) * Real.exp s) := by rw [Real.exp_add]
      _ = s * ((1 / 4 : ℝ) ^ s) * Real.exp s := by rw [← hbase]; simp [Real.rpow_one, mul_comm, mul_assoc]
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 (hg.eventually (Iio_mem_nhds zero_lt_one))
  let T : ℝ := max 32 S
  let AF : ℝ := 4 / Real.pi * (4 * ((Nat.ceil T : ℝ) + 3) / Real.pi) ^ (Nat.ceil T + 3) *
    T ^ C * Real.exp T
  let A₀ : ℝ := 1000000 + 32 / Real.pi ^ 2 + AF
  have hT32 : 32 ≤ T := le_max_left _ _
  have hTS : S ≤ T := le_max_right _ _
  have hgT : ∀ s : ℝ, T ≤ s → s * ((1 / 4 : ℝ) ^ s) * Real.exp s ≤ 1 := by
    intro s hs
    exact (hS s (hTS.trans hs)).le
  have hA0pos : 0 < A₀ := by dsimp [A₀, AF]; positivity
  have hA100 : (100000 : ℝ) ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 32 / Real.pi ^ 2 + AF by dsimp [AF]; positivity]
  have hAconst : 32 / Real.pi ^ 2 ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 1000000 + AF by dsimp [AF]; positivity]
  have hAAF : AF ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 1000000 + 32 / Real.pi ^ 2 by positivity]
  have hAmillion : (1000000 : ℝ) ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 32 / Real.pi ^ 2 + AF by dsimp [AF]; positivity]
  refine ⟨A₀, hA0pos, ?_⟩
  intro η hη hη1
  let s : ℝ := Real.log η⁻¹
  let L : ℝ := s ^ C
  let R : ℝ := η⁻¹ * L
  let n : ℕ := Nat.ceil s + 2
  have hn : (n : ℝ) + 1 = (Nat.ceil s : ℝ) + 3 := by dsimp [n]; push_cast; ring
  have hnNat : (n + 1 : ℕ) = Nat.ceil s + 3 := by dsimp [n]
  have hs0 : 0 < s := by
    dsimp [s]
    exact Real.log_pos ((one_lt_inv₀ hη).2 hη1)
  have hηinv : η⁻¹ = Real.exp s := by
    dsimp [s]
    exact (Real.exp_log (inv_pos.mpr hη)).symm
  have hηe : η = Real.exp (-s) := by
    calc
      η = (η⁻¹)⁻¹ := by rw [inv_inv]
      _ = (Real.exp s)⁻¹ := by rw [hηinv]
      _ = Real.exp (-s) := by rw [Real.exp_neg]
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hηinv1 : 1 < η⁻¹ := (one_lt_inv₀ hη).2 hη1
  obtain ⟨W, hWcont, hWInt, hWint, hW0, hW1, hWsupp, hWF⟩ := bump_data n
  obtain ⟨c, hc0, hcsum, hexp, hcη, hc⟩ := cutoff_except_tail W n hWcont hWInt hWint hW0
    hWsupp hWF hη hη1
  let χ₀ : ℝ → ℝ := fun t => W ((t - round t) / η)
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) / (Real.pi ^ (n + 2) * η ^ (n + 2))
  let U : ℝ := 2 + 2 / (n + 1 : ℝ)
  refine ⟨χ₀, c, ?_, ?_, hc0, hcsum, hexp, ?_, ?_⟩
  · intro t
    exact ⟨hW0 _, hW1 _⟩
  · intro t ht
    have hw : W ((t - round t) / η) = 0 := by
      by_contra hne
      have hb := hWsupp _ hne
      rw [abs_div, abs_of_pos hη] at hb
      have hle := (div_le_iff₀ hη).mp hb
      change η / 2 < |t - (round t : ℝ)| at ht
      linarith
    exact hw
  · intro r
    apply (hcη r).trans
    calc
      η / 2 = (1 / 2 : ℝ) * η := by ring
      _ ≤ A₀ * η := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ A₀ by linarith [hA100]) hη.le
  · change (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤ A₀ / R
    by_cases hR1 : R < 1
    · have hs1 : s < 1 := by
        by_contra hn
        have hs1' : 1 ≤ s := le_of_not_gt hn
        have hLge : 1 ≤ L := by
          dsimp [L]
          exact Real.one_le_rpow hs1' (by linarith)
        have hRge : 1 ≤ R := by
          change 1 ≤ η⁻¹ * L
          calc
            1 ≤ η⁻¹ := hηinv1.le
            _ = η⁻¹ * 1 := (mul_one _).symm
            _ ≤ η⁻¹ * L := mul_le_mul_of_nonneg_left hLge (inv_pos.mpr hη).le
        exact hn (by linarith)
      have hcs : Nat.ceil s = 1 := by
        rw [Nat.ceil_eq_iff one_ne_zero]
        norm_num
        exact ⟨hs0, hs1.le⟩
      have hn3 : n = 3 := by dsimp [n]; rw [hcs]
      have hN0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR1
      have htail := integer_tail_bound_of_coefficients (K := K) (R := R) (n := n)
        (c := c) (by dsimp [K]; positivity) hRpos.le (by
          intro r hr
          dsimp [K]
          rw [div_div]
          exact hc hr)
      have htsimple : (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤ K * U := by
        rw [hN0] at htail
        simpa [U] using htail
      have hKeq : K = 8 ^ 4 / (Real.pi ^ 5 * η ^ 4) := by
        dsimp [K]
        rw [hn3]
        norm_num
        field_simp [hη.ne', Real.pi_ne_zero]
      have heta : Real.exp (-1) ≤ η := by
        rw [hηe]
        exact Real.exp_le_exp.mpr (by linarith)
      have heta3 : 1 / 3 ≤ η := by
        have he := Real.exp_neg_one_gt_d9
        nlinarith
      have hden : 3 ≤ Real.pi ^ 5 * η ^ 4 := by
        have hpi : (3 : ℝ) ^ 5 ≤ Real.pi ^ 5 :=
          pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le _
        have he : (1 / 3 : ℝ) ^ 4 ≤ η ^ 4 := by gcongr
        calc
          3 = 3 ^ 5 * (1 / 3 : ℝ) ^ 4 := by norm_num
          _ ≤ Real.pi ^ 5 * η ^ 4 := mul_le_mul hpi he (by positivity) (by positivity)
      have hKbig : K ≤ 10000 := by
        rw [hKeq]
        apply (div_le_iff₀ (by positivity : 0 < Real.pi ^ 5 * η ^ 4)).2
        nlinarith [hden]
      have hU3 : U ≤ 3 := by dsimp [U]; rw [hn3]; norm_num
      have hK0 : 0 ≤ K := by dsimp [K]; positivity
      have hU0 : 0 ≤ U := by dsimp [U]; positivity
      have hprod : K * U ≤ 30000 := by
        calc
          K * U ≤ 10000 * 3 := mul_le_mul hKbig hU3 hU0 (by norm_num)
          _ = 30000 := by norm_num
      have hAR : A₀ ≤ A₀ / R := by
        apply (le_div_iff₀ hRpos).2
        nlinarith [hA0pos, hR1]
      exact htsimple.trans (hprod.trans (show (30000 : ℝ) ≤ A₀ / R by linarith [hA100, hAR]))
    · have hRge : 1 ≤ R := le_of_not_gt hR1
      apply (le_div_iff₀ hRpos).2
      have ht := cutoff_tail_simplified (n := n) (η := η) (L := L) (R := R) (c := c)
        hη hLpos hRge rfl (fun r => @hc r)
      have hLdiv : η⁻¹ * L = L / η := by field_simp [hη.ne']
      calc
        (∑' r : ℤ, (if η⁻¹ * L < |(r : ℝ)| then ‖c r‖ else 0)) * (η⁻¹ * L) ≤
            ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
              (η⁻¹ * L) := by
            simpa [R, hηinv] using mul_le_mul_of_nonneg_right ht hRpos.le
        _ ≤ A₀ := by
          by_cases hsT : T ≤ s
          · have henv := large_tail_envelope C s L η hC (hT32.trans hsT) rfl hηe
            calc
              ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
                  (η⁻¹ * L) ≤
                32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
                  rw [hLdiv]
                  simpa only [mul_div_assoc, hn, hnNat, Nat.cast_add, Nat.cast_ofNat] using henv
              _ ≤ 32 / Real.pi ^ 2 := by
                have hg := hgT s hsT
                have hconst : 0 ≤ 32 / Real.pi ^ 2 := by positivity
                calc
                  32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s =
                      32 / Real.pi ^ 2 * (s * (1 / 4 : ℝ) ^ s * Real.exp s) := by ring
                  _ ≤ 32 / Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hg hconst
                  _ = 32 / Real.pi ^ 2 := by ring
              _ ≤ A₀ := hAconst
          · have hsT' : s ≤ T := le_of_not_ge hsT
            by_cases hs1 : 1 ≤ s
            · have henv := finite_tail_envelope C s L η T hC hs1 hsT' hT32 rfl hηe
              calc
                ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
                    (η⁻¹ * L) ≤ AF := by
                      rw [hLdiv]
                      simpa only [AF, mul_div_assoc, hn, hnNat, Nat.cast_add, Nat.cast_ofNat] using henv
                _ ≤ A₀ := hAAF
            · have hs0lt : s < 1 := lt_of_not_ge hs1
              have hn3 : n = 3 := by
                have hcs : Nat.ceil s = 1 := by
                  rw [Nat.ceil_eq_iff one_ne_zero]
                  norm_num
                  exact ⟨hs0, hs0lt.le⟩
                dsimp [n]; rw [hcs]
              have heq : 4 * (n + 1 : ℝ) = 16 := by rw [hn3]; norm_num
              have hn4 : n + 1 = 4 := by rw [hn3]
              have hnr4 : (n : ℝ) + 1 = 4 := by rw [hn3]; norm_num
              have heta : Real.exp (-1) ≤ η := by
                rw [hηe]
                exact Real.exp_le_exp.mpr (by linarith)
              have heta3 : 1 / 3 ≤ η := by
                have he := Real.exp_neg_one_gt_d9
                nlinarith
              have hLge : η ≤ L := by
                have hdiv : 1 ≤ L / η := by rw [← hLdiv]; exact hRge
                simpa only [one_mul] using (le_div_iff₀ hη).mp hdiv
              have hLle : L ≤ 1 := by
                dsimp [L]
                calc
                  s ^ C ≤ s ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs0lt.le (by linarith)
                  _ = 1 := Real.rpow_zero s
              have hmul : η⁻¹ * L ≤ 3 := by
                calc
                  η⁻¹ * L ≤ η⁻¹ * 1 := mul_le_mul_of_nonneg_left hLle (inv_pos.mpr hη).le
                  _ = Real.exp s := by rw [hηinv, mul_one]
                  _ ≤ 3 := by
                    have he : Real.exp s < Real.exp 1 := Real.exp_lt_exp.mpr hs0lt
                    linarith [Real.exp_one_lt_d9]
              have hden : 1 ≤ Real.pi * L := by
                have hL13 : 1 / 3 ≤ L := heta3.trans hLge
                calc
                  1 = 3 * (1 / 3 : ℝ) := by norm_num
                  _ ≤ Real.pi * L := mul_le_mul Real.pi_gt_three.le hL13 (by norm_num) Real.pi_pos.le
              have hq : 4 * (n + 1 : ℝ) / (Real.pi * L) ≤ 16 := by
                rw [hn3]
                apply (div_le_iff₀ (by positivity : 0 < Real.pi * L)).2
                norm_num
                exact hden
              rw [heq] at hq
              calc
                (2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1) *
                    (η⁻¹ * L) = (2 + 2 / (4 : ℝ)) / Real.pi *
                      (16 / (Real.pi * L)) ^ (n + 1) * (η⁻¹ * L) := by
                      rw [heq, hn4, hnr4]
                _ ≤ 3 / Real.pi * 16 ^ (n + 1) * 3 := by
                  have h1 : (2 + 2 / (4 : ℝ)) / Real.pi ≤ 3 / Real.pi := by
                    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
                    norm_num
                  have h2 : (16 / (Real.pi * L)) ^ (n + 1) ≤ 16 ^ (n + 1) := by
                    simpa only [hn4] using pow_le_pow_left₀ (by positivity) hq _
                  gcongr
                _ ≤ A₀ := by
                  have hkey : 3 / Real.pi * 16 ^ (4 : ℕ) * 3 ≤ 1000000 := by
                    have hpi : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).2 Real.pi_gt_three
                    have ha : 3 / Real.pi * 16 ^ 4 ≤ 1 * 16 ^ 4 :=
                      mul_le_mul_of_nonneg_right hpi.le (by norm_num)
                    have hb : (1 * 65536 : ℝ) * 3 ≤ (1 * 65536 : ℝ) * 3 := le_rfl
                    calc
                      3 / Real.pi * 16 ^ 4 * 3 ≤ (1 * 16 ^ 4 : ℝ) * 3 := by
                        exact mul_le_mul_of_nonneg_right ha (by norm_num)
                      _ = 196608 := by norm_num
                      _ ≤ 1000000 := by norm_num
                  simpa only [hn4] using hkey.trans hAmillion

/-- LEAF: page 45, display (11.1), equivalently (11.3), proved on pages 45 to 47 from
Theorem 6.5 applied to `L(n) = 64 n + 5` and Hypothesis 6.4 with `η = N^(-θ)` and the choices
(11.2). For a positive irrational `ξ`, real `κ` and `0 < θ < 1/80` there is a large constant
`C` such that for every `A₀ > 0` some `δ₀ > 0` gives, for infinitely many `N`, and every cutoff
`χ₀` with the properties of the previous leaf for `η = N^(-θ)`,
`∑_{p ∼ N, p ∈ 𝒫} χ₀ (ξ p + κ) ≥ δ₀ η N / (log N)^(3/2)`. Class HARD: this is the Section 11
prime approximation estimate, a type I and type II sieve argument. -/
theorem leaf_lower_bound_11_1 (ξ : ℝ) (hξ : Irrational ξ) (hξ0 : 0 < ξ)
    (κ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 80) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ X : ℕ, ∃ N : ℕ, max 2 X ≤ N ∧
        ∀ (χ₀ : ℝ → ℝ) (c : ℤ → ℂ),
          (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) →
          (∀ t, (N : ℝ) ^ (-θ) / 2 < distInt t → χ₀ t = 0) →
          c 0 = 0 → Summable (fun r => ‖c r‖) →
          (∀ t, (χ₀ t : ℂ) = (((N : ℝ) ^ (-θ) / 2 : ℝ) : ℂ) +
            ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) →
          (∀ r, ‖c r‖ ≤ A₀ * (N : ℝ) ^ (-θ)) →
          (∑' r : ℤ, (if ((N : ℝ) ^ (-θ))⁻¹ * Real.log ((N : ℝ) ^ (-θ))⁻¹ ^ C < |(r : ℝ)|
              then ‖c r‖ else 0)) ≤
            A₀ / (((N : ℝ) ^ (-θ))⁻¹ * Real.log ((N : ℝ) ^ (-θ))⁻¹ ^ C) →
          δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) ≤
            ∑ p ∈ (Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ) := by
  sorry

/-- The sealed Section 11 input, assembled from the two LEAF steps above.
CONDITIONAL ON those leaves. -/
theorem paper_dyadic_approximation_input_of_leaves (ξ : ℝ) (hξ : Irrational ξ) (hξ0 : 0 < ξ)
    (κ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 80) :
    ∀ X : ℕ, ∃ N p : ℕ, max 1 X ≤ N ∧ N ≤ p ∧ p ≤ 2 * N ∧
      InP p ∧ distInt (ξ * p + κ) ≤ (N : ℝ) ^ (-θ) / 2 := by
  intro X
  obtain ⟨C, hC, hB⟩ := leaf_lower_bound_11_1 ξ hξ hξ0 κ θ hθ0 hθ1
  obtain ⟨A₀, hA₀, hA⟩ := leaf_vinogradov_cutoff_S11 C hC
  obtain ⟨δ₀, hδ₀, hN⟩ := hB A₀ hA₀
  obtain ⟨N, hXN, hsum⟩ := hN X
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hXN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hη0 : 0 < (N : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : (N : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  obtain ⟨χ₀, c, h01, hsupp, hc0, hsum_c, hexp, hcη, htail⟩ := hA _ hη0 hη1
  have hlow := hsum χ₀ c h01 hsupp hc0 hsum_c hexp hcη htail
  have hpos : 0 < δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) := by
    have hlog : 0 < Real.log N := Real.log_pos hN1
    have : 0 < Real.log N ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
    positivity
  have hne : ∃ p ∈ (Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero hcon] at hlow
    linarith
  obtain ⟨p, hp, hχ⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨N, p, le_trans (max_le_max (by norm_num) le_rfl) hXN, hp.1.1.le, hp.1.2, hp.2, ?_⟩
  by_contra hd
  exact hχ (hsupp _ (lt_of_not_ge hd))

#print axioms paper_dyadic_approximation_input_of_leaves

end LeanLab.Teravainen2016
