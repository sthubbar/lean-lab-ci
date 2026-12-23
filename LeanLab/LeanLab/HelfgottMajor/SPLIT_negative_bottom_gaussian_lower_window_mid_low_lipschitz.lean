import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_low_main_term_norm_lipschitz
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_low
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_main_term_compare

/-!
Split of `negative_bottom_gaussian_lower_window_mid_low_lipschitz` in
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_low`, by mechanism in the
smoothing parameter.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43, the comparison of the Gaussian Mellin transform F_delta at the ordinates of the low
zeros with its value at ordinate minus one; the main term for large parameter is the endpoint term
`Γ(s) (-2 π i δ)^(-s)` of the twisted Gaussian, as in
`SPLIT_negative_bottom_gaussian_lower_window_high_small_delta`.

For `|δ| ≤ 100` the ordinate derivative of F_delta itself is bounded by the reference norm, since
the rotation factor `log (2 π δ)` is still small; the leaf is a Lipschitz bound for the value.
For `|δ| ≥ 100` the value rotates, so the norm is written as the norm of the main term times the
norm of the quotient by the main term. Three leaves: the main term approximation with relative
error one hundredth, a Lipschitz bound one hundredth for the quotient, and the explicit Lipschitz
bound four for the norm of the main term relative to its norm at ordinate minus one. The bound
`‖M(t)‖ ≤ 2 ‖M(-1)‖` comes from the proved `s95_main_term_compare_gen`. The assembly gives the
constant 4.06 times 100 over 99, well under 24.

Numerics, mpmath at thirty digits with the parabolic cylinder closed form checked against
quadrature, seven ordinates on the window, delta in steps of one twentieth up to ten and at 12 to
10000 of both signs: derivative of the value over the reference norm at most 6.13 for `|δ| ≤ 100`;
for `|δ| ≥ 100` relative error of the main term at most 4e-6 and derivative of the quotient at
most 4.4e-6. The derivative of the log of the main term norm is
`-(π/2) tanh (π t) - (π/2) sgn δ`, at most π in modulus.

All four leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b
open MeasureTheory Set Filter Topology
open scoped Topology

private theorem nbglw_rayWeight_data_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let r : ℂ := 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I
    ‖r‖ = Real.sqrt 2 ∧ r.arg = σ * (Real.pi / 4) := by
  intro r
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsq : ‖r‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [r]
    linear_combination hσ2
  have hnorm : ‖r‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨hnorm, ?_⟩
  have hpi4_pos : -(Real.pi) < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4_neg : -(Real.pi) < -(Real.pi / 4) ∧ -(Real.pi / 4) ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases hσ with rfl | rfl
  · have heq : r = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(Real.pi / 4) + Complex.sin ↑(Real.pi / 4) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [r, mul_one, Complex.ofReal_one]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_pos]
    ring
  · have heq : r = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(-(Real.pi / 4)) + Complex.sin ↑(-(Real.pi / 4)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [r, mul_one, Complex.ofReal_neg, Complex.ofReal_one]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_neg]
    ring

private theorem nbglw_log_r_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.log (1 + (σ : ℂ) * Complex.I) =
      ((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
  have hdata := nbglw_rayWeight_data_k7q2 (σ := σ) hσ
  have hnorm : ‖(1 : ℂ) + (σ : ℂ) * Complex.I‖ = Real.sqrt 2 := by
    simpa only [one_mul] using hdata.1
  have harg : Complex.arg ((1 : ℂ) + (σ : ℂ) * Complex.I) = σ * (Real.pi / 4) := by
    simpa only [one_mul] using hdata.2
  rw [Complex.log, hnorm, harg]
  congr 1
  rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

private theorem nbglw_log_half_k7q2 :
    Complex.log ((1 / 2 : ℝ) : ℂ) = -(Real.log 2 : ℂ) := by
  rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num

private theorem nbglw_log_w_k7q2 (δ : ℝ) (hδ0 : δ ≠ 0) :
    Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      (Real.log (2 * Real.pi * |δ|) : ℂ) -
        (((if 0 ≤ δ then 1 else -1 : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  have hσc : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hσ_abs : σ * |δ| = δ := by
    dsimp [σ]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hWpos : 0 < W := by
    dsimp [W]
    have : 0 < |δ| := abs_pos.mpr hδ0
    positivity
  have hσabs : |σ| = 1 := by
    rcases hσc with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hw_eq : -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) =
      (-(σ : ℂ) * Complex.I) * (W : ℂ) := by
    have hδc : (δ : ℂ) = (σ : ℂ) * ((|δ| : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hσ_abs]
    rw [hδc]
    dsimp [W]
    push_cast
    ring
  have hnormw : ‖-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)‖ = W := by
    rw [hw_eq, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, hσabs, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hWpos]
  have hargw : Complex.arg (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      -(σ * (Real.pi / 2)) := by
    rcases hσc with h1 | hm1
    · rw [h1] at hσ_abs ⊢
      simp only [one_mul] at hσ_abs
      have hw' : -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) =
          (W : ℂ) * (-Complex.I) := by
        have hδ : (δ : ℂ) = ((|δ| : ℝ) : ℂ) := by exact_mod_cast hσ_abs.symm
        dsimp [W]; rw [hδ]; push_cast; ring
      rw [hw', Complex.arg_real_mul (-Complex.I) hWpos, Complex.arg_neg_I]
      norm_num
    · rw [hm1] at hσ_abs ⊢
      simp only [neg_one_mul] at hσ_abs
      have hw' : -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) =
          (W : ℂ) * Complex.I := by
        have hδ : (δ : ℂ) = -((|δ| : ℝ) : ℂ) := by exact_mod_cast hσ_abs.symm
        dsimp [W]; rw [hδ]; push_cast; ring
      rw [hw', Complex.arg_real_mul Complex.I hWpos, Complex.arg_I]
      norm_num
  change Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      (Real.log W : ℂ) - ((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I
  rw [Complex.log, hnormw, hargw]
  push_cast
  ring

private theorem nbglw_main_term_eq_k7q2 (δ : ℝ) (hδ0 : δ ≠ 0) (t : ℝ) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let W : ℝ := 2 * Real.pi * |δ|
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s) =
      ((W : ℂ) ^ (-s)) * (1 + ((σ : ℂ) * Complex.I)) ^ s *
        (Complex.Gamma s * (((1 / 2 : ℂ) ^ s) * ((1 + ((σ : ℂ) * Complex.I)) ^ s))) := by
  intro σ W s
  have hσc : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hδne : |δ| ≠ 0 := abs_ne_zero.mpr hδ0
  have hWpos : 0 < W := by
    dsimp [W]; have : 0 < |δ| := abs_pos.mpr hδ0; positivity
  have hrne : (1 + (σ : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hlogr := nbglw_log_r_k7q2 hσc
  have hlogw := nbglw_log_w_k7q2 δ hδ0
  have hWif : W = 2 * Real.pi * |δ| := rfl
  have hσif : σ = (if 0 ≤ δ then 1 else -1) := rfl
  have hlogw' : Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      (Real.log W : ℂ) - ((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    simpa only [hWif, hσif] using hlogw
  have hloghalf := nbglw_log_half_k7q2
  have hhalfEq : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalfEq] at hloghalf
  have hwne : -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) ≠ 0 := by
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0
    have h4 : (2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) hδc) Complex.I_ne_zero
    exact neg_ne_zero.mpr h4
  have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWpos.ne'
  have hhalfne : ((1 / 2 : ℂ)) ≠ 0 := by norm_num
  have hlogW : Complex.log (W : ℂ) = (Real.log W : ℂ) := by
    rw [← Complex.ofReal_log hWpos.le]
  rw [Complex.cpow_def_of_ne_zero hwne, Complex.cpow_def_of_ne_zero hWne,
    Complex.cpow_def_of_ne_zero hrne, Complex.cpow_def_of_ne_zero hhalfne]
  rw [hlogw', hlogr, hlogW, hloghalf]
  have hexp_calc :
      Complex.exp (((Real.log W : ℂ) - ((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (-s)) =
      Complex.exp ((Real.log W : ℂ) * (-s)) *
        (Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s) *
          (Complex.exp (-(Real.log 2 : ℂ) * s) *
            Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s))) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    Complex.Gamma s * Complex.exp (((Real.log W : ℂ) - ((σ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (-s))
        = Complex.Gamma s * (Complex.exp ((Real.log W : ℂ) * (-s)) *
          (Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s) *
            (Complex.exp (-(Real.log 2 : ℂ) * s) *
              Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s)))) := by
          rw [hexp_calc]
    _ = Complex.exp ((Real.log W : ℂ) * (-s)) *
        Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s) *
          (Complex.Gamma s * (Complex.exp (-(Real.log 2 : ℂ) * s) *
            Complex.exp ((((1 / 2 : ℝ) * Real.log 2 : ℝ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) * s))) := by
          ring

private lemma nbglw_exp_neg_34_5_gt_k7q2 : (1 / 1100 : ℝ) < Real.exp (-(34 / 5 : ℝ)) := by
  have he1lt : Real.exp 1 < (2719 / 1000 : ℝ) := by
    have h := Real.exp_one_lt_d9
    norm_num at h ⊢
    linarith
  have he1pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hpow : (Real.exp 1) ^ 7 < (2719 / 1000 : ℝ) ^ 7 :=
    pow_lt_pow_left₀ he1lt he1pos.le (by norm_num)
  have hnum : (2719 / 1000 : ℝ) ^ 7 < 1100 := by norm_num
  have h6 : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
    rw [show (6 : ℝ) = 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
    simp only [Real.exp_add]
    ring
  have h45 : Real.exp (4 / 5 : ℝ) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have h34 : Real.exp (34 / 5 : ℝ) < 1100 := by
    calc Real.exp (34 / 5 : ℝ) = Real.exp 6 * Real.exp (4 / 5) := by
          rw [← Real.exp_add]; norm_num
      _ = (Real.exp 1) ^ 6 * Real.exp (4 / 5) := by rw [h6]
      _ < (Real.exp 1) ^ 6 * Real.exp 1 := by
          exact mul_lt_mul_of_pos_left h45 (by positivity)
      _ = (Real.exp 1) ^ 7 := by ring
      _ < (2719 / 1000 : ℝ) ^ 7 := hpow
      _ < 1100 := hnum
  have hpos : 0 < Real.exp (34 / 5 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg]
  have := one_div_lt_one_div_of_lt hpos h34
  simpa [one_div] using this

private theorem nbglw_normsq_formula_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    let r : ℂ := 1 + (σ : ℂ) * Complex.I
    ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ ^ 2 =
      (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
        (Real.pi / Real.cosh (Real.pi * t)) := by
  intro s r
  have hrdata := nbglw_rayWeight_data_k7q2 (σ := σ) hσ
  have hnorm_r : ‖r‖ = Real.sqrt 2 := by simpa [r] using hrdata.1
  have harg_r : r.arg = σ * (Real.pi / 4) := by simpa [r] using hrdata.2
  have hrne : r ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [r] at this
  have hre_s : s.re = 1 / 2 := by simp [s]
  have him_s : s.im = t := by simp [s]
  have hhr : ‖r ^ s‖ = (Real.sqrt 2) ^ (1 / 2 : ℝ) *
      Real.exp (-(t * (σ * (Real.pi / 4)))) := by
    rw [Complex.norm_cpow_of_ne_zero hrne, hre_s, him_s, hnorm_r, harg_r,
      div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    ring
  have hhr2 : ‖r ^ s‖ ^ 2 = Real.sqrt 2 * Real.exp (-(σ * (Real.pi / 2) * t)) := by
    rw [hhr, mul_pow, ← Real.exp_nat_mul]
    have hsq : ((Real.sqrt 2) ^ (1 / 2 : ℝ)) ^ 2 = Real.sqrt 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg 2)]
      norm_num
    rw [show (2 : ℕ) = (2 : ℝ) by norm_num, hsq]
    congr 1
    push_cast
    ring
  have hhs : ‖((1 / 2 : ℂ) ^ s)‖ = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hre_s]
  have hhs2 : ‖((1 / 2 : ℂ) ^ s)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [hhs, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hΓ2 : ‖Complex.Gamma s‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
    have h := s95_normsq_gamma_half t
    simpa [s] using h
  calc
    ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ ^ 2
        = ‖r ^ s‖ ^ 2 * ‖((1 / 2 : ℂ) ^ s)‖ ^ 2 * ‖Complex.Gamma s‖ ^ 2 := by
          rw [norm_mul, norm_mul]; ring
    _ = (Real.sqrt 2 * Real.exp (-(σ * (Real.pi / 2) * t))) * (1 / 2) *
          (Real.pi / Real.cosh (Real.pi * t)) := by rw [hhr2, hhs2, hΓ2]
    _ = (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
          (Real.pi / Real.cosh (Real.pi * t)) := by ring

private theorem nbglw_J_inf_lower_formula_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ}
    (hlo : -(23 / 16) ≤ t) (hhi : t ≤ -1) :
    (1 / 20 : ℝ) ≤ ‖(1 + (σ : ℂ) * Complex.I) ^ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) *
      (((1 / 2 : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)) *
        Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I))‖ := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let r : ℂ := 1 + (σ : ℂ) * Complex.I
  change (1 / 20 : ℝ) ≤ ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖
  have hns := nbglw_normsq_formula_k7q2 (σ := σ) hσ t
  have hns' : ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ ^ 2 =
      (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
        (Real.pi / Real.cosh (Real.pi * t)) := by
    simpa [s, r] using hns
  have htneg : t < 0 := by linarith
  have hu : |t| = -t := abs_of_neg htneg
  have hu1 : 1 ≤ |t| := by rw [hu]; linarith
  have hu2 : |t| ≤ 23 / 16 := by rw [hu]; linarith
  have hf1 : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hpos : 0 ≤ Real.sqrt 2 / 2 := by positivity
    by_contra hle
    push Not at hle
    nlinarith [sq_nonneg (Real.sqrt 2 / 2)]
  have hx1 : 1 ≤ Real.pi * |t| := by
    nlinarith [Real.pi_gt_d2]
  have hxpos : 0 < Real.pi * |t| := by positivity
  have hexp_ge : (4 : ℝ) ≤ Real.exp (2 * (Real.pi * |t|)) := by
    have h := Real.add_one_le_exp (2 * Real.pi * |t|)
    have h2 : (4 : ℝ) ≤ 1 + 2 * Real.pi * |t| := by nlinarith [Real.pi_gt_d2]
    rw [show 2 * (Real.pi * |t|) = 2 * Real.pi * |t| by ring]
    linarith
  have hratio : Real.exp (-(Real.pi * |t|)) ≤ (1 / 4) * Real.exp (Real.pi * |t|) := by
    have hposx : 0 < Real.exp (Real.pi * |t|) := Real.exp_pos _
    have hmul : Real.exp (2 * (Real.pi * |t|)) = (Real.exp (Real.pi * |t|)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4 : (4 : ℝ) ≤ (Real.exp (Real.pi * |t|)) ^ 2 := by
      rw [← hmul]; exact hexp_ge
    calc Real.exp (-(Real.pi * |t|)) = 1 / Real.exp (Real.pi * |t|) := by
          rw [Real.exp_neg, one_div]
      _ ≤ (1 / 4) * Real.exp (Real.pi * |t|) := by
          rw [div_le_iff₀ hposx]
          nlinarith
  have hcosh_bound : Real.cosh (Real.pi * t) ≤ (5 / 8) * Real.exp (Real.pi * |t|) := by
    have heven : Real.cosh (Real.pi * t) = Real.cosh (Real.pi * |t|) := by
      rw [show Real.pi * t = -(Real.pi * |t|) by rw [hu]; ring, Real.cosh_neg]
    rw [heven, Real.cosh_eq]
    linarith
  have hpi_over_cosh : Real.pi * (8 / 5) * Real.exp (-(Real.pi * |t|)) ≤
      Real.pi / Real.cosh (Real.pi * t) := by
    have hcpos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
    have hbpos : 0 < (5 / 8) * Real.exp (Real.pi * |t|) := by positivity
    have hinv : 1 / ((5 / 8) * Real.exp (Real.pi * |t|)) ≤ 1 / Real.cosh (Real.pi * t) :=
      one_div_le_one_div_of_le hcpos hcosh_bound
    have hmul := mul_le_mul_of_nonneg_left hinv Real.pi_pos.le
    have hleft : Real.pi * (1 / ((5 / 8) * Real.exp (Real.pi * |t|))) =
        Real.pi * (8 / 5) * Real.exp (-(Real.pi * |t|)) := by
      rw [Real.exp_neg, one_div]
      field_simp
    rw [hleft] at hmul
    simpa only [one_div, div_eq_mul_inv, one_mul] using hmul
  have harg : -(Real.pi / 2) * |t| ≤ -(σ * (Real.pi / 2) * t) := by
    rcases hσ with h1 | hm1
    · subst σ
      rw [hu]
      nlinarith [Real.pi_pos]
    · subst σ
      rw [hu]
      ring_nf
      nlinarith [Real.pi_pos]
  have hexp_et : Real.exp (-(Real.pi / 2) * |t|) ≤ Real.exp (-(σ * (Real.pi / 2) * t)) :=
    Real.exp_le_exp.mpr harg
  have hstep : (7 / 10 : ℝ) * ((8 * Real.pi / 5) * Real.exp (-(34 / 5 : ℝ))) ≤
      (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
        (Real.pi / Real.cosh (Real.pi * t)) := by
    have hA : (7 / 10 : ℝ) ≤ Real.sqrt 2 / 2 := hf1
    have hB : (Real.pi * (8 / 5) * Real.exp (-(Real.pi * |t|))) ≤
        Real.pi / Real.cosh (Real.pi * t) := hpi_over_cosh
    have hC : Real.exp (-(Real.pi / 2) * |t|) ≤ Real.exp (-(σ * (Real.pi / 2) * t)) := hexp_et
    have hE : Real.exp (-(34 / 5 : ℝ)) ≤
        Real.exp (-(Real.pi / 2) * |t|) * Real.exp (-(Real.pi * |t|)) := by
      have htot : -(34 / 5 : ℝ) ≤ -(Real.pi / 2) * |t| + -(Real.pi * |t|) := by
        nlinarith [Real.pi_lt_d2, Real.pi_gt_d2, hu2]
      have := Real.exp_le_exp.mpr htot
      rwa [Real.exp_add] at this
    have hprod1 : (7 / 10 : ℝ) * Real.exp (-(34 / 5 : ℝ)) ≤
        (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
          Real.exp (-(Real.pi * |t|)) := by
      calc (7 / 10 : ℝ) * Real.exp (-(34 / 5 : ℝ))
          ≤ (7 / 10 : ℝ) * (Real.exp (-(Real.pi / 2) * |t|) * Real.exp (-(Real.pi * |t|))) :=
            mul_le_mul_of_nonneg_left hE (by norm_num)
        _ ≤ (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) * Real.exp (-(Real.pi * |t|)) := by
            have h1 : (7 / 10 : ℝ) * Real.exp (-(Real.pi / 2) * |t|) ≤
                (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) := by
              exact mul_le_mul hA hC (Real.exp_pos _).le (by positivity)
            calc (7 / 10 : ℝ) * (Real.exp (-(Real.pi / 2) * |t|) * Real.exp (-(Real.pi * |t|)))
                = ((7 / 10 : ℝ) * Real.exp (-(Real.pi / 2) * |t|)) * Real.exp (-(Real.pi * |t|)) := by ring
              _ ≤ ((Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t))) *
                    Real.exp (-(Real.pi * |t|)) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    have hpi85 : (0 : ℝ) ≤ 8 * Real.pi / 5 :=
      div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by norm_num)
    calc (7 / 10 : ℝ) * ((8 * Real.pi / 5) * Real.exp (-(34 / 5 : ℝ)))
        = ((7 / 10 : ℝ) * Real.exp (-(34 / 5 : ℝ))) * (8 * Real.pi / 5) := by ring
      _ ≤ ((Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
            Real.exp (-(Real.pi * |t|))) * (8 * Real.pi / 5) :=
          mul_le_mul_of_nonneg_right hprod1 hpi85
      _ = (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
            (Real.pi * (8 / 5) * Real.exp (-(Real.pi * |t|))) := by ring
      _ ≤ (Real.sqrt 2 / 2) * Real.exp (-(σ * (Real.pi / 2) * t)) *
            (Real.pi / Real.cosh (Real.pi * t)) := by
          exact mul_le_mul_of_nonneg_left hB (by positivity)
  have hlow34 : (1 / 20 : ℝ) ^ 2 ≤ (7 / 10 : ℝ) * ((8 * Real.pi / 5) * Real.exp (-(34 / 5 : ℝ))) := by
    have hexp : (1 / 1100 : ℝ) ≤ Real.exp (-(34 / 5 : ℝ)) :=
      le_of_lt nbglw_exp_neg_34_5_gt_k7q2
    have hcoef : (7 / 10 : ℝ) * (8 * (3.14 : ℝ) / 5) ≤
        (7 / 10 : ℝ) * (8 * Real.pi / 5) := by
      nlinarith [Real.pi_gt_d2]
    have hprod : ((7 / 10 : ℝ) * (8 * (3.14 : ℝ) / 5)) * (1 / 1100 : ℝ) ≤
        ((7 / 10 : ℝ) * (8 * Real.pi / 5)) * Real.exp (-(34 / 5 : ℝ)) := by
      have hposR : (0 : ℝ) ≤ (7 / 10 : ℝ) * (8 * Real.pi / 5) :=
        mul_nonneg (by norm_num)
          (div_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by norm_num))
      exact mul_le_mul hcoef hexp (by norm_num) hposR
    have hnum : (1 / 20 : ℝ) ^ 2 ≤ ((7 / 10 : ℝ) * (8 * (3.14 : ℝ) / 5)) * (1 / 1100 : ℝ) := by
      norm_num
    have hprod2 : (1 / 20 : ℝ) ^ 2 ≤ (7 / 10 : ℝ) * ((8 * Real.pi / 5) * Real.exp (-(34 / 5 : ℝ))) := by
      have := hnum.trans hprod
      nlinarith
    exact hprod2
  have hsq : (1 / 20 : ℝ) ^ 2 ≤
      ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ ^ 2 := by
    rw [hns']
    exact hlow34.trans hstep
  have hN0 : 0 ≤ ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ := norm_nonneg _
  by_contra hlt
  push Not at hlt
  have hpos2 : 0 < (1 / 20 : ℝ) + ‖r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)‖ := by
    linarith
  have hm := mul_lt_mul_of_pos_right hlt hpos2
  nlinarith

private lemma nbglw_integrable_rpow_exp_k7q2 {b : ℝ} (hb : -1 < b) :
    IntegrableOn (fun r : ℝ => r ^ b * Real.exp (-r)) (Ioi 0) := by
  have h0 := Real.GammaIntegral_convergent (by linarith : 0 < b + 1)
  refine h0.congr_fun (fun r _ => ?_) measurableSet_Ioi
  rw [show b + 1 - 1 = b by ring, mul_comm]

set_option maxHeartbeats 8000000 in
private theorem nbglw_log_integral_le_six_k7q2 (β : ℝ) (hβ : β = -(1 / 2) ∨ β = 3 / 2) :
    ∫ v : ℝ in Ioi 0, |Real.log v| * v ^ β * Real.exp (-v) ≤ 6 := by
  let h : ℝ → ℝ := fun v => |Real.log v| * v ^ β * Real.exp (-v)
  have hh_nonneg : ∀ v : ℝ, 0 < v → 0 ≤ h v := by
    intro v hv
    dsimp [h]
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv.le _)) (Real.exp_pos _).le
  have hh_meas : AEStronglyMeasurable h (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    dsimp [h]
    have hlogc : ContinuousOn (fun v : ℝ => |Real.log v|) (Ioi 0) := by
      exact continuous_abs.comp_continuousOn
        (Real.continuousOn_log.mono (fun v hv => ne_of_gt hv))
    have hpowc : ContinuousOn (fun v : ℝ => v ^ β) (Ioi 0) :=
      continuousOn_id.rpow_const (fun v hv => Or.inl (ne_of_gt hv))
    have hexpc : ContinuousOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_id.neg)
    exact (hlogc.mul hpowc).mul hexpc
  have hlog_le_inv : ∀ v : ℝ, 0 < v → -Real.log v ≤ 1 / v - 1 := by
    intro v hv
    have h := Real.log_le_sub_one_of_pos (x := 1 / v) (div_pos zero_lt_one hv)
    have hlog : Real.log (1 / v) = -Real.log v := by
      rw [one_div, Real.log_inv]
    rwa [hlog] at h
  have ht : IntegrableOn (fun v : ℝ => v ^ (1 / 2 : ℝ) * Real.exp (-v)) (Ioi 0) :=
    nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2) (by norm_num)
  have ht2 : IntegrableOn (fun v : ℝ => v ^ (5 / 2 : ℝ) * Real.exp (-v)) (Ioi 0) :=
    nbglw_integrable_rpow_exp_k7q2 (b := 5 / 2) (by norm_num)
  rcases hβ with hb | hb
  · -- beta = -1/2
    subst β
    let g0 : ℝ → ℝ := fun v => 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ))
    let gtail : ℝ → ℝ := fun v => v ^ (1 / 2 : ℝ) * Real.exp (-v)
    have hle0 : ∀ v : ℝ, 0 < v → v ≤ 1 → h v ≤ g0 v := by
      intro v hv hv1
      dsimp [h, g0]
      have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv.le hv1
      have hlogabs : |Real.log v| = -Real.log v := abs_of_nonpos hlogv
      rw [hlogabs]
      have hineq := hlog_le_inv v hv
      have hmain : (-Real.log v) * v ^ (-(1 / 2) : ℝ) ≤ 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by
        have hlog2 : -Real.log v = 12 * Real.log (v ^ (-(1 / 12) : ℝ)) := by
          rw [Real.log_rpow hv]
          ring
        have hstep : Real.log (v ^ (-(1 / 12) : ℝ)) ≤ v ^ (-(1 / 12) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv _)
        have hmul1 : 12 * Real.log (v ^ (-(1 / 12) : ℝ)) ≤ 12 * (v ^ (-(1 / 12) : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
        have hposhalf : 0 ≤ v ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hv.le _
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hposhalf
        have hleft : 12 * Real.log (v ^ (-(1 / 12) : ℝ)) * v ^ (-(1 / 2) : ℝ) =
            (-Real.log v) * v ^ (-(1 / 2) : ℝ) := by
          rw [← hlog2]
        have hright : 12 * (v ^ (-(1 / 12) : ℝ) - 1) * v ^ (-(1 / 2) : ℝ) =
            12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by
          have hv1' : v ^ (-(1 / 12) : ℝ) * v ^ (-(1 / 2) : ℝ) = v ^ (-(7 / 12) : ℝ) := by
            rw [← Real.rpow_add hv]; norm_num
          calc 12 * (v ^ (-(1 / 12) : ℝ) - 1) * v ^ (-(1 / 2) : ℝ)
              = 12 * (v ^ (-(1 / 12) : ℝ) * v ^ (-(1 / 2) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by ring
            _ = 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by rw [hv1']
        rwa [hleft, hright] at hmul2
      -- multiply by exp(-v) ≤ 1
      calc (-Real.log v) * v ^ (-(1 / 2) : ℝ) * Real.exp (-v)
          ≤ (-Real.log v) * v ^ (-(1 / 2) : ℝ) * 1 := by
            have hnn : 0 ≤ (-Real.log v) * v ^ (-(1 / 2) : ℝ) := by
              have : 0 ≤ -Real.log v := neg_nonneg.mpr hlogv
              positivity
            exact mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [hv.le])) hnn
        _ ≤ 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by simpa using hmain
    have hle1 : ∀ v : ℝ, 1 ≤ v → h v ≤ gtail v := by
      intro v hv1
      dsimp [h, gtail]
      have hlogv : 0 ≤ Real.log v := Real.log_nonneg hv1
      have hlogabs : |Real.log v| = Real.log v := abs_of_nonneg hlogv
      rw [hlogabs]
      have hlog_le : Real.log v ≤ v := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < v)
        linarith
      have hvpos : 0 < v := by linarith
      have hpow : v * v ^ (-(1 / 2) : ℝ) = v ^ (1 / 2 : ℝ) := by
        have h := Real.rpow_add hvpos (1 : ℝ) (-(1 / 2 : ℝ))
        rw [show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, Real.rpow_one] at h
        exact h.symm
      calc Real.log v * v ^ (-(1 / 2) : ℝ) * Real.exp (-v)
          ≤ v * v ^ (-(1 / 2) : ℝ) * Real.exp (-v) := by
            have hexpnn : 0 ≤ Real.exp (-v) := Real.exp_pos _ |>.le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hvpos.le _)) hexpnn
        _ = v ^ (1 / 2 : ℝ) * Real.exp (-v) := by rw [hpow]
    -- intervalIntegrable h on 0..1
    have hint01 : IntervalIntegrable h volume 0 1 := by
      have hg_int : IntervalIntegrable g0 volume 0 1 := by
        have hA : IntervalIntegrable (fun v : ℝ => v ^ (-(7 / 12) : ℝ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hB : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hsub : IntervalIntegrable (fun v : ℝ => v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) volume 0 1 :=
          hA.sub hB
        simpa [g0] using hsub.const_mul 12
      have hsub01 : Set.uIoc (0 : ℝ) 1 ⊆ Ioi 0 := by
        intro x hx
        rw [Set.uIoc_of_le zero_le_one] at hx
        exact hx.1
      have hh_meas01 : AEStronglyMeasurable h (volume.restrict (Set.uIoc 0 1)) :=
        hh_meas.mono_set hsub01
      refine IntervalIntegrable.mono_fun' hg_int hh_meas01 ?_
      change ∀ᵐ v ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), ‖h v‖ ≤ g0 v
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards with v hv
      have hv' : v ∈ Set.Ioc (0 : ℝ) 1 := by
        rwa [Set.uIoc_of_le zero_le_one] at hv
      have hv0 : 0 < v := hv'.1
      have hv1 : v ≤ 1 := hv'.2
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg v hv0)]
      exact hle0 v hv0 hv1
    have htail_int : IntegrableOn h (Ioi 1) := by
      have hsub10 : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
      have ht1 : IntegrableOn gtail (Ioi 1) := ht.mono_set hsub10
      have hh_meas1 : AEStronglyMeasurable h (volume.restrict (Ioi 1)) :=
        hh_meas.mono_set hsub10
      refine ht1.mono' hh_meas1 ?_
      change ∀ᵐ v ∂(volume.restrict (Ioi (1 : ℝ))), ‖h v‖ ≤ gtail v
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv1 : 1 ≤ v := le_of_lt hv
      have hv0 : 0 < v := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg v hv0)]
      exact hle1 v hv1
    have hsplit := intervalIntegral.integral_interval_add_Ioi' hint01 htail_int
    have hfirst_le : (∫ v in (0 : ℝ)..1, h v) ≤ 24 / 5 := by
      have hmono : (∫ v in (0 : ℝ)..1, h v) ≤ ∫ v in (0 : ℝ)..1, g0 v := by
        have hg0_int : IntervalIntegrable g0 volume 0 1 := by
          have hA : IntervalIntegrable (fun v : ℝ => v ^ (-(7 / 12) : ℝ)) volume 0 1 :=
            intervalIntegral.intervalIntegrable_rpow' (by norm_num)
          have hB : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) volume 0 1 :=
            intervalIntegral.intervalIntegrable_rpow' (by norm_num)
          simpa [g0] using (hA.sub hB).const_mul 12
        exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint01 hg0_int
          (fun v hv => hle0 v hv.1 hv.2.le)
      have hg0_val : (∫ v in (0 : ℝ)..1, g0 v) = 24 / 5 := by
        have hA : IntervalIntegrable (fun v : ℝ => v ^ (-(7 / 12) : ℝ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        have hB : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2) : ℝ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        dsimp [g0]
        rw [show (fun v : ℝ => 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ))) =
          (fun v : ℝ => 12 * v ^ (-(7 / 12) : ℝ) - 12 * v ^ (-(1 / 2) : ℝ)) by
            funext v; ring]
        rw [intervalIntegral.integral_sub (hA.const_mul 12) (hB.const_mul 12)]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(7 / 12)))]
        rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
        norm_num [Real.zero_rpow]
      linarith
    have htail_le : (∫ v in Ioi 1, h v) ≤ 1 := by
      have hmono : (∫ v in Ioi 1, h v) ≤ ∫ v in Ioi 1, gtail v := by
        have hgt_int : IntegrableOn gtail (Ioi 1) := ht.mono_set (Ioi_subset_Ioi zero_le_one)
        exact setIntegral_mono_on htail_int hgt_int measurableSet_Ioi
          (fun v hv => hle1 v (le_of_lt hv))
      have hgt_le : (∫ v in Ioi 1, gtail v) ≤ ∫ v in Ioi 0, gtail v := by
        have hgt_int0 : IntegrableOn gtail (Ioi 0) := ht
        have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioi 0)] gtail := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
          dsimp [gtail]
          exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le
        have hsub10 : (Ioi (1 : ℝ)) ≤ᵐ[volume] (Ioi 0) :=
          Eventually.of_forall (fun x hx => Ioi_subset_Ioi zero_le_one hx)
        exact setIntegral_mono_set hgt_int0 hnonneg hsub10
      have hgt_val : (∫ v in Ioi 0, gtail v) = Real.Gamma (3 / 2) := by
        dsimp [gtail]
        rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2)]
        apply integral_congr_ae
        filter_upwards with v
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
        ring
      have hgam_le : Real.Gamma (3 / 2) ≤ 1 := by
        have hg : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
          rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
        rw [hg]
        have hsqrtle : Real.sqrt Real.pi ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
          exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
        nlinarith
      linarith
    have hsum_eq : (∫ v in Ioi 0, h v) = (∫ v in (0 : ℝ)..1, h v) + ∫ v in Ioi 1, h v :=
      hsplit.symm
    rw [hsum_eq]
    linarith
  · -- beta = 3/2
    subst β
    let g : ℝ → ℝ := fun v => Real.exp (-v) * (v ^ (1 / 2 : ℝ) + v ^ (5 / 2 : ℝ))
    have hpt : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖h v‖ ≤ g v := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : v > 0 := hv
      rw [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg v hv0)]
      dsimp [h, g]
      rcases le_total v 1 with hv1 | hv1
      · have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv1
        have hlogabs : |Real.log v| = -Real.log v := abs_of_nonpos hlogv
        rw [hlogabs]
        have hineq := hlog_le_inv v hv0
        have hlogineq : -Real.log v ≤ 1 / v := by linarith
        have hpow : v ^ (3 / 2 : ℝ) * (1 / v) = v ^ (1 / 2 : ℝ) := by
          rw [show (1 / v : ℝ) = v ^ (-1 : ℝ) by rw [one_div, Real.rpow_neg_one]]
          rw [← Real.rpow_add hv0]
          norm_num
        have hm := mul_le_mul_of_nonneg_left hlogineq (Real.rpow_nonneg hv0.le (3 / 2 : ℝ))
        have hmain : (-Real.log v) * v ^ (3 / 2 : ℝ) ≤ v ^ (1 / 2 : ℝ) := by
          have hleft : (-Real.log v) * v ^ (3 / 2 : ℝ) = v ^ (3 / 2 : ℝ) * (-Real.log v) := by ring
          rw [hleft]
          calc v ^ (3 / 2 : ℝ) * (-Real.log v) ≤ v ^ (3 / 2 : ℝ) * (1 / v) := by
                simpa [mul_comm] using hm
            _ = v ^ (1 / 2 : ℝ) := hpow
        have hexpnn : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
        calc (-Real.log v) * v ^ (3 / 2 : ℝ) * Real.exp (-v)
            ≤ v ^ (1 / 2 : ℝ) * Real.exp (-v) :=
              mul_le_mul_of_nonneg_right hmain hexpnn
          _ ≤ Real.exp (-v) * (v ^ (1 / 2 : ℝ) + v ^ (5 / 2 : ℝ)) := by
              have hx : 0 ≤ v ^ (5 / 2 : ℝ) := Real.rpow_nonneg hv0.le _
              nlinarith
      · have hlogv : 0 ≤ Real.log v := Real.log_nonneg hv1
        have hlogabs : |Real.log v| = Real.log v := abs_of_nonneg hlogv
        rw [hlogabs]
        have hlog_le : Real.log v ≤ v := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < v); linarith
        have hpow : v ^ (3 / 2 : ℝ) * v = v ^ (5 / 2 : ℝ) := by
          have h := Real.rpow_add hv0 (3 / 2 : ℝ) (1 : ℝ)
          rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, Real.rpow_one] at h
          exact h.symm
        have hm : v ^ (3 / 2 : ℝ) * Real.log v ≤ v ^ (3 / 2 : ℝ) * v :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hv0.le _)
        have hmain : Real.log v * v ^ (3 / 2 : ℝ) ≤ v ^ (5 / 2 : ℝ) := by
          calc Real.log v * v ^ (3 / 2 : ℝ) = v ^ (3 / 2 : ℝ) * Real.log v := by ring
            _ ≤ v ^ (3 / 2 : ℝ) * v := hm
            _ = v ^ (5 / 2 : ℝ) := hpow
        have hexpnn : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
        calc Real.log v * v ^ (3 / 2 : ℝ) * Real.exp (-v)
            ≤ v ^ (5 / 2 : ℝ) * Real.exp (-v) := mul_le_mul_of_nonneg_right hmain hexpnn
          _ ≤ Real.exp (-v) * (v ^ (1 / 2 : ℝ) + v ^ (5 / 2 : ℝ)) := by
              have hx : 0 ≤ v ^ (1 / 2 : ℝ) := Real.rpow_nonneg hv0.le _
              nlinarith
    have hg_int : IntegrableOn g (Ioi 0) := by
      have h1 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (1 / 2 : ℝ)) (Ioi 0) := by
        have h := nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2) (by norm_num)
        refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
        ring
      have h2 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (5 / 2 : ℝ)) (Ioi 0) := by
        have h := nbglw_integrable_rpow_exp_k7q2 (b := 5 / 2) (by norm_num)
        refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
        ring
      have hsum := h1.add h2
      refine IntegrableOn.congr_fun hsum (fun v _ => ?_) measurableSet_Ioi
      dsimp [g]; ring
    have hh_int : IntegrableOn h (Ioi 0) := hg_int.mono' hh_meas hpt
    have hpt_le : h ≤ᵐ[volume.restrict (Ioi 0)] g := by
      filter_upwards [hpt, ae_restrict_mem measurableSet_Ioi] with v hn hv
      have hv0 : 0 < v := hv
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hh_nonneg v hv0)] using hn
    have hgam32 : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
    have hgam72 : Real.Gamma (7 / 2) = (15 / 8) * Real.sqrt Real.pi := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    have hsqrt_le : Real.sqrt Real.pi ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
    have hbound : Real.Gamma (3 / 2) + Real.Gamma (7 / 2) ≤ 6 := by
      rw [hgam32, hgam72]
      nlinarith [Real.sqrt_nonneg Real.pi]
    have hint_le : (∫ v : ℝ in Ioi 0, h v) ≤ ∫ v : ℝ in Ioi 0, g v :=
      integral_mono_ae hh_int hg_int hpt_le
    have hgval : (∫ v : ℝ in Ioi 0, g v) =
        Real.Gamma (3 / 2) + Real.Gamma (7 / 2) := by
      have hfun : g = fun v : ℝ =>
          Real.exp (-v) * v ^ (1 / 2 : ℝ) + Real.exp (-v) * v ^ (5 / 2 : ℝ) := by
        funext v; dsimp [g]; ring
      rw [hfun]
      have h1 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (1 / 2 : ℝ)) (Ioi 0) := by
        have h := nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2) (by norm_num)
        refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
        ring
      have h2 : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (5 / 2 : ℝ)) (Ioi 0) := by
        have h := nbglw_integrable_rpow_exp_k7q2 (b := 5 / 2) (by norm_num)
        refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
        ring
      rw [integral_add h1 h2]
      have e1 : (∫ v : ℝ in Ioi 0, Real.exp (-v) * v ^ (1 / 2 : ℝ)) =
          Real.Gamma (3 / 2) := by
        rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 3 / 2)]
        apply integral_congr_ae
        filter_upwards with v
        rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      have e2 : (∫ v : ℝ in Ioi 0, Real.exp (-v) * v ^ (5 / 2 : ℝ)) =
          Real.Gamma (7 / 2) := by
        rw [Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 7 / 2)]
        apply integral_congr_ae
        filter_upwards with v
        rw [show (7 / 2 : ℝ) - 1 = 5 / 2 by norm_num]
      rw [e1, e2]
    calc (∫ v : ℝ in Ioi 0, h v) ≤ ∫ v : ℝ in Ioi 0, g v := hint_le
      _ = Real.Gamma (3 / 2) + Real.Gamma (7 / 2) := hgval
      _ ≤ 6 := hbound

private lemma nbglw_cpow_sub_norm_le_k7q2 {v t1 t2 : ℝ} (hv : 0 < v) :
    ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) -
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1)‖ ≤
      v ^ (-(1 / 2 : ℝ)) * |t1 - t2| * |Real.log v| := by
  let s1 : ℂ := (1 / 2 : ℂ) + (t1 : ℝ) * Complex.I
  let s2 : ℂ := (1 / 2 : ℂ) + (t2 : ℝ) * Complex.I
  have hvne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hlogv : Complex.log (v : ℂ) = (Real.log v : ℂ) := by
    rw [← Complex.ofReal_log hv.le]
  have hdiff : (s1 - 1) = (s2 - 1) + (((t1 - t2 : ℝ) : ℂ) * Complex.I) := by
    dsimp [s1, s2]; push_cast; ring
  have hmul : (v : ℂ) ^ (s1 - 1) = (v : ℂ) ^ (s2 - 1) *
      Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) := by
    rw [hdiff, Complex.cpow_add _ _ hvne]
    congr 1
    rw [Complex.cpow_def_of_ne_zero hvne, hlogv]
    congr 1
    push_cast
    ring
  have hsub : (v : ℂ) ^ (s1 - 1) - (v : ℂ) ^ (s2 - 1) =
      (v : ℂ) ^ (s2 - 1) * (Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1) := by
    rw [hmul]; ring
  rw [hsub, norm_mul]
  have hnorm1 : ‖(v : ℂ) ^ (s2 - 1)‖ = v ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]
    congr 1
    dsimp [s2]
    norm_num
  have hnorm2 : ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖ ≤
      |t1 - t2| * |Real.log v| := by
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (t1 - t2) * Real.log v)
    rw [Real.norm_eq_abs, abs_mul] at h
    exact h
  rw [hnorm1]
  have hnn : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.le _
  calc v ^ (-(1 / 2 : ℝ)) * ‖Complex.exp (Complex.I * (((t1 - t2) * Real.log v : ℝ) : ℂ)) - 1‖
      ≤ v ^ (-(1 / 2 : ℝ)) * (|t1 - t2| * |Real.log v|) :=
        mul_le_mul_of_nonneg_left hnorm2 hnn
    _ = v ^ (-(1 / 2 : ℝ)) * |t1 - t2| * |Real.log v| := by ring

private lemma nbglw_base_integrable_k7q2 (σ : ℝ) (t : ℝ) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) (Ioi 0) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  have hbase := nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2 - 1) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun v : ℝ => (v : ℂ) ^ (s - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ ?_
    · intro v hv
      exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hv))).continuousWithinAt
    · fun_prop
  refine hbase.mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with v hv
  have hv0 : 0 < v := hv
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_exp]
  have hre1 : (s - 1).re = 1 / 2 - 1 := by dsimp [s]; norm_num
  have hre2 : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by simp
  rw [hre1, hre2]

private lemma nbglw_log_measurable_k7q2 (β : ℝ) :
    AEStronglyMeasurable (fun v : ℝ => |Real.log v| * v ^ β * Real.exp (-v))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  have hlogc : ContinuousOn (fun v : ℝ => |Real.log v|) (Ioi 0) := by
    exact continuous_abs.comp_continuousOn
      (Real.continuousOn_log.mono (fun v hv => ne_of_gt hv))
  have hpowc : ContinuousOn (fun v : ℝ => v ^ β) (Ioi 0) :=
    continuousOn_id.rpow_const (fun v hv => Or.inl (ne_of_gt hv))
  have hexpc : ContinuousOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_id.neg)
  exact (hlogc.mul hpowc).mul hexpc

set_option maxHeartbeats 8000000 in
private lemma nbglw_log_integrable_k7q2 (β : ℝ) (hβ : β = -(1 / 2) ∨ β = 3 / 2) :
    IntegrableOn (fun v : ℝ => |Real.log v| * v ^ β * Real.exp (-v)) (Ioi 0) := by
  let h : ℝ → ℝ := fun v => |Real.log v| * v ^ β * Real.exp (-v)
  have hh_meas := nbglw_log_measurable_k7q2 β
  have hlog_le_inv : ∀ v : ℝ, 0 < v → -Real.log v ≤ 1 / v - 1 := by
    intro v hv
    have h := Real.log_le_sub_one_of_pos (x := 1 / v) (div_pos zero_lt_one hv)
    have hlog : Real.log (1 / v) = -Real.log v := by rw [one_div, Real.log_inv]
    rwa [hlog] at h
  rcases hβ with hb | hb
  · subst β
    let g : ℝ → ℝ := fun v => 12 * v ^ (-(7 / 12) : ℝ) * Real.exp (-v) + v ^ (1 / 2 : ℝ) * Real.exp (-v)
    have hpt : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖h v‖ ≤ g v := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : 0 < v := hv
      have hh_nn : 0 ≤ h v := by
        dsimp [h]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv0.le _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hh_nn]
      dsimp [h, g]
      rcases le_total v 1 with hv1 | hv1
      · have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv1
        have hlogabs : |Real.log v| = -Real.log v := abs_of_nonpos hlogv
        rw [hlogabs]
        have hlog2 : -Real.log v = 12 * Real.log (v ^ (-(1 / 12) : ℝ)) := by
          rw [Real.log_rpow hv0]
          ring
        have hstep : Real.log (v ^ (-(1 / 12) : ℝ)) ≤ v ^ (-(1 / 12) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv0 _)
        have hmain : (-Real.log v) * v ^ (-(1 / 2) : ℝ) ≤
            12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by
          rw [hlog2]
          have hposhalf : 0 ≤ v ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hv0.le _
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 12)) hposhalf
          have hv12 : v ^ (-(1 / 12) : ℝ) * v ^ (-(1 / 2) : ℝ) = v ^ (-(7 / 12) : ℝ) := by
            rw [← Real.rpow_add hv0]; norm_num
          calc 12 * Real.log (v ^ (-(1 / 12) : ℝ)) * v ^ (-(1 / 2) : ℝ)
              ≤ 12 * (v ^ (-(1 / 12) : ℝ) - 1) * v ^ (-(1 / 2) : ℝ) := hm
            _ = 12 * (v ^ (-(1 / 12) : ℝ) * v ^ (-(1 / 2) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by ring
            _ = 12 * (v ^ (-(7 / 12) : ℝ) - v ^ (-(1 / 2) : ℝ)) := by rw [hv12]
        have hle12 : (-Real.log v) * v ^ (-(1 / 2) : ℝ) ≤ 12 * v ^ (-(7 / 12) : ℝ) := by
          have hnonneg : 0 ≤ v ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hv0.le _
          nlinarith [hmain]
        have hmain2 : (-Real.log v) * v ^ (-(1 / 2) : ℝ) * Real.exp (-v) ≤
            12 * v ^ (-(7 / 12) : ℝ) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hle12 (Real.exp_pos _).le
        have h3 : 0 ≤ v ^ (1 / 2 : ℝ) * Real.exp (-v) :=
          mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_pos _).le
        nlinarith [hmain2, h3]
      · have hlogv : 0 ≤ Real.log v := Real.log_nonneg hv1
        have hlogabs : |Real.log v| = Real.log v := abs_of_nonneg hlogv
        rw [hlogabs]
        have hlog_le : Real.log v ≤ v := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < v); linarith
        have hpow : v * v ^ (-(1 / 2) : ℝ) = v ^ (1 / 2 : ℝ) := by
          have h := Real.rpow_add hv0 (1 : ℝ) (-(1 / 2 : ℝ))
          rw [show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, Real.rpow_one] at h
          exact h.symm
        have hm : Real.log v * v ^ (-(1 / 2) : ℝ) ≤ v * v ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hv0.le _)
        have hm2 : Real.log v * v ^ (-(1 / 2) : ℝ) * Real.exp (-v) ≤ v ^ (1 / 2 : ℝ) * Real.exp (-v) := by
          rw [hpow] at hm
          exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
        have h3 : 0 ≤ 12 * v ^ (-(7 / 12) : ℝ) * Real.exp (-v) := by positivity
        nlinarith
    have hg_int : IntegrableOn g (Ioi 0) := by
      have hA : IntegrableOn (fun v : ℝ => v ^ (-(7 / 12) : ℝ) * Real.exp (-v)) (Ioi 0) :=
        nbglw_integrable_rpow_exp_k7q2 (b := -(7 / 12)) (by norm_num)
      have hB : IntegrableOn (fun v : ℝ => v ^ (1 / 2 : ℝ) * Real.exp (-v)) (Ioi 0) :=
        nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2) (by norm_num)
      have hsum := hA.const_mul 12 |>.add hB
      refine IntegrableOn.congr_fun hsum (fun v _ => ?_) measurableSet_Ioi
      dsimp [g]; ring
    exact hg_int.mono' hh_meas hpt
  · subst β
    let g : ℝ → ℝ := fun v => v ^ (1 / 2 : ℝ) * Real.exp (-v) + v ^ (5 / 2 : ℝ) * Real.exp (-v)
    have hpt : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖h v‖ ≤ g v := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : 0 < v := hv
      have hh_nn : 0 ≤ h v := by
        dsimp [h]
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hv0.le _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hh_nn]
      dsimp [h, g]
      rcases le_total v 1 with hv1 | hv1
      · have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv0.le hv1
        have hlogabs : |Real.log v| = -Real.log v := abs_of_nonpos hlogv
        rw [hlogabs]
        have hineq := hlog_le_inv v hv0
        have hlogineq : -Real.log v ≤ 1 / v := by linarith
        have hpow : v ^ (3 / 2 : ℝ) * (1 / v) = v ^ (1 / 2 : ℝ) := by
          rw [show (1 / v : ℝ) = v ^ (-1 : ℝ) by rw [one_div, Real.rpow_neg_one]]
          rw [← Real.rpow_add hv0]; norm_num
        have hm := mul_le_mul_of_nonneg_left hlogineq (Real.rpow_nonneg hv0.le (3 / 2 : ℝ))
        have hmain : (-Real.log v) * v ^ (3 / 2 : ℝ) ≤ v ^ (1 / 2 : ℝ) := by
          have hleft : (-Real.log v) * v ^ (3 / 2 : ℝ) = v ^ (3 / 2 : ℝ) * (-Real.log v) := by ring
          rw [hleft]
          calc v ^ (3 / 2 : ℝ) * (-Real.log v) ≤ v ^ (3 / 2 : ℝ) * (1 / v) := hm
            _ = v ^ (1 / 2 : ℝ) := hpow
        have hexpnn : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
        have hfirst : (-Real.log v) * v ^ (3 / 2 : ℝ) * Real.exp (-v) ≤
            v ^ (1 / 2 : ℝ) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hmain hexpnn
        have hx : 0 ≤ v ^ (5 / 2 : ℝ) * Real.exp (-v) := by positivity
        nlinarith
      · have hlogv : 0 ≤ Real.log v := Real.log_nonneg hv1
        have hlogabs : |Real.log v| = Real.log v := abs_of_nonneg hlogv
        rw [hlogabs]
        have hlog_le : Real.log v ≤ v := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < v); linarith
        have hpow : v ^ (3 / 2 : ℝ) * v = v ^ (5 / 2 : ℝ) := by
          have h := Real.rpow_add hv0 (3 / 2 : ℝ) (1 : ℝ)
          rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num, Real.rpow_one] at h
          exact h.symm
        have hm : v ^ (3 / 2 : ℝ) * Real.log v ≤ v ^ (3 / 2 : ℝ) * v :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hv0.le _)
        have hmain : Real.log v * v ^ (3 / 2 : ℝ) ≤ v ^ (5 / 2 : ℝ) := by
          calc Real.log v * v ^ (3 / 2 : ℝ) = v ^ (3 / 2 : ℝ) * Real.log v := by ring
            _ ≤ v ^ (3 / 2 : ℝ) * v := hm
            _ = v ^ (5 / 2 : ℝ) := hpow
        have hexpnn : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
        have hfirst : Real.log v * v ^ (3 / 2 : ℝ) * Real.exp (-v) ≤
            v ^ (5 / 2 : ℝ) * Real.exp (-v) := mul_le_mul_of_nonneg_right hmain hexpnn
        have hx : 0 ≤ v ^ (1 / 2 : ℝ) * Real.exp (-v) := by positivity
        nlinarith
    have hg_int : IntegrableOn g (Ioi 0) := by
      have hA : IntegrableOn (fun v : ℝ => v ^ (1 / 2 : ℝ) * Real.exp (-v)) (Ioi 0) :=
        nbglw_integrable_rpow_exp_k7q2 (b := 1 / 2) (by norm_num)
      have hB : IntegrableOn (fun v : ℝ => v ^ (5 / 2 : ℝ) * Real.exp (-v)) (Ioi 0) :=
        nbglw_integrable_rpow_exp_k7q2 (b := 5 / 2) (by norm_num)
      exact hA.add hB
    exact hg_int.mono' hh_meas hpt

private theorem nbglw_J_inf_lipschitz_k7q2 {σ t1 t2 : ℝ} :
    ‖(∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))
      - (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖ ≤
      6 * |t1 - t2| := by
  let z : ℂ := 1 - (σ : ℂ) * Complex.I
  let f1 : ℝ → ℂ := fun v => (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
    Complex.exp (-(z * (v : ℂ)))
  let f2 : ℝ → ℂ := fun v => (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
    Complex.exp (-(z * (v : ℂ)))
  have hf1 : IntegrableOn f1 (Ioi 0) := by
    simpa only [f1, z] using nbglw_base_integrable_k7q2 σ t1
  have hf2 : IntegrableOn f2 (Ioi 0) := by
    simpa only [f2, z] using nbglw_base_integrable_k7q2 σ t2
  change ‖(∫ v : ℝ in Ioi 0, f1 v) - (∫ v : ℝ in Ioi 0, f2 v)‖ ≤ 6 * |t1 - t2|
  have hsub : (∫ v : ℝ in Ioi 0, f1 v) - (∫ v : ℝ in Ioi 0, f2 v) =
      ∫ v : ℝ in Ioi 0, (f1 v - f2 v) := (integral_sub hf1 hf2).symm
  rw [hsub]
  let hh : ℝ → ℝ := fun v => |Real.log v| * v ^ (-(1 / 2) : ℝ) * Real.exp (-v)
  have hh_int : IntegrableOn hh (Ioi 0) :=
    nbglw_log_integrable_k7q2 (-(1 / 2)) (Or.inl rfl)
  have hbound_int : IntegrableOn (fun v : ℝ => |t1 - t2| * hh v) (Ioi 0) :=
    hh_int.const_mul _
  have hpoint : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖f1 v - f2 v‖ ≤ |t1 - t2| * hh v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv0 : 0 < v := hv
    have hfac : f1 v - f2 v =
        ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) -
         (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1)) * Complex.exp (-(z * (v : ℂ))) := by
      dsimp [f1, f2]; ring
    rw [hfac, norm_mul]
    have hcnorm : ‖Complex.exp (-(z * (v : ℂ)))‖ = Real.exp (-v) := by
      rw [Complex.norm_exp]
      congr 1
      simp [z]
    rw [hcnorm]
    have hdiff := nbglw_cpow_sub_norm_le_k7q2 (v := v) (t1 := t1) (t2 := t2) hv0
    have hnn : 0 ≤ Real.exp (-v) := (Real.exp_pos _).le
    calc ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) -
            (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1)‖ * Real.exp (-v)
        ≤ (v ^ (-(1 / 2) : ℝ) * |t1 - t2| * |Real.log v|) * Real.exp (-v) :=
          mul_le_mul_of_nonneg_right hdiff hnn
      _ = |t1 - t2| * hh v := by dsimp [hh]; ring
  have hnorm_int : IntegrableOn (fun v : ℝ => ‖f1 v - f2 v‖) (Ioi 0) := (hf1.sub hf2).norm
  calc ‖∫ v : ℝ in Ioi 0, (f1 v - f2 v)‖
      ≤ ∫ v : ℝ in Ioi 0, ‖f1 v - f2 v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ in Ioi 0, |t1 - t2| * hh v := integral_mono_ae hnorm_int hbound_int hpoint
    _ = |t1 - t2| * ∫ v : ℝ in Ioi 0, hh v := integral_const_mul _ _
    _ ≤ |t1 - t2| * 6 := by
        have hle := nbglw_log_integral_le_six_k7q2 (-(1 / 2)) (Or.inl rfl)
        have hdt := abs_nonneg (t1 - t2)
        have hm := mul_le_mul_of_nonneg_left hle hdt
        linarith
    _ = 6 * |t1 - t2| := by ring

set_option maxHeartbeats 1000000 in
private lemma nbglw_E_integrable_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W) (t : ℝ) :
    IntegrableOn (fun v : ℝ => (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)) (Ioi 0) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  have hbase := nbglw_integrable_rpow_exp_k7q2 (b := 5 / 2 - 1) (by norm_num)
  have hmeas : AEStronglyMeasurable (fun v : ℝ =>
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · intro v hv
      exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hv))).continuousWithinAt
    · fun_prop
    · fun_prop
  refine (hbase.const_mul (1 / W ^ 2)).mono' hmeas ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with v hv
  have hv0 : 0 < v := hv
  rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0, Complex.norm_exp]
  have hre1 : (s - 1).re = 1 / 2 - 1 := by dsimp [s]; norm_num
  have hre2 : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by simp
  rw [hre1, hre2]
  have hphi : ‖Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1‖ ≤ v ^ 2 / W ^ 2 := by
    have hrew : -Complex.I * ↑(σ * (v / W) ^ 2) =
        Complex.I * ((-(σ * (v / W) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(σ * (v / W) ^ 2))
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hσabs : |σ| = 1 := by
      rcases hσ with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [abs_neg, abs_mul, hσabs, one_mul, abs_pow, abs_div, abs_of_pos hv0, abs_of_pos hWpos, div_pow]
  have hpow : v ^ (1 / 2 - 1 : ℝ) * v ^ 2 = v ^ (5 / 2 - 1 : ℝ) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv0]
    norm_num
  have hWpos' : 0 ≤ 1 / W ^ 2 := by positivity
  have hstep : v ^ (1 / 2 - 1 : ℝ) * Real.exp (-v) *
        ‖Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1‖ ≤
      v ^ (1 / 2 - 1 : ℝ) * Real.exp (-v) * (v ^ 2 / W ^ 2) :=
    mul_le_mul_of_nonneg_left hphi (by positivity)
  have hcalc : v ^ (1 / 2 - 1 : ℝ) * Real.exp (-v) * (v ^ 2 / W ^ 2) =
      1 / W ^ 2 * (v ^ (5 / 2 - 1 : ℝ) * Real.exp (-v)) := by
    rw [show v ^ (1 / 2 - 1 : ℝ) * Real.exp (-v) * (v ^ 2 / W ^ 2) =
      (1 / W ^ 2) * (v ^ (1 / 2 - 1 : ℝ) * v ^ 2 * Real.exp (-v)) by ring]
    rw [hpow]
  exact hstep.trans (le_of_eq hcalc)

set_option maxHeartbeats 1000000 in
private lemma nbglw_E_sub_norm_le_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W)
    {v t1 t2 : ℝ} (hv : 0 < v) :
    ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1) -
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)‖ ≤
      |t1 - t2| / W ^ 2 * (|Real.log v| * v ^ (3 / 2 : ℝ) * Real.exp (-v)) := by
  let z : ℂ := 1 - (σ : ℂ) * Complex.I
  let φ : ℂ := Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1
  have hfac :
      (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * φ -
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * φ =
      ((v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) -
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1)) *
        Complex.exp (-(z * (v : ℂ))) * φ := by
    dsimp [z, φ]; ring
  rw [hfac, norm_mul, norm_mul]
  have hdiff := nbglw_cpow_sub_norm_le_k7q2 (v := v) (t1 := t1) (t2 := t2) hv
  have hcnorm : ‖Complex.exp (-(z * (v : ℂ)))‖ = Real.exp (-v) := by
    rw [Complex.norm_exp]
    congr 1
    simp [z]
  have hphi : ‖φ‖ ≤ v ^ 2 / W ^ 2 := by
    dsimp [φ]
    have hrew : -Complex.I * ↑(σ * (v / W) ^ 2) =
        Complex.I * ((-(σ * (v / W) ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew]
    have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(σ * (v / W) ^ 2))
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    have hσabs : |σ| = 1 := by
      rcases hσ with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [abs_neg, abs_mul, hσabs, one_mul, abs_pow, abs_div, abs_of_pos hv, abs_of_pos hWpos, div_pow]
  rw [hcnorm]
  have hnn1 : 0 ≤ ‖φ‖ := norm_nonneg _
  -- combine
  have hstep1 : ‖(v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) -
        (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1)‖ * Real.exp (-v) * ‖φ‖
      ≤ (v ^ (-(1 / 2) : ℝ) * |t1 - t2| * |Real.log v|) * Real.exp (-v) * (v ^ 2 / W ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right hdiff (Real.exp_pos (-v)).le
    exact mul_le_mul h1 hphi hnn1 (by positivity)
  refine hstep1.trans ?_
  have hpow : v ^ (-(1 / 2) : ℝ) * v ^ 2 = v ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv]
    norm_num
  have hcombine : (v ^ (-(1 / 2) : ℝ) * |t1 - t2| * |Real.log v|) * Real.exp (-v) * (v ^ 2 / W ^ 2)
      = |t1 - t2| / W ^ 2 * (|Real.log v| * v ^ (3 / 2 : ℝ) * Real.exp (-v)) := by
    rw [← hpow]
    ring
  exact le_of_eq hcombine

set_option maxHeartbeats 1000000 in
private theorem nbglw_E_lipschitz_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W)
    {t1 t2 : ℝ} :
    ‖(∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t1 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1))
      - (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t2 : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1))‖ ≤
      (6 / W ^ 2) * |t1 - t2| := by
  let F : ℝ → ℝ → ℂ := fun t v =>
    (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
      Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)
  let E : ℝ → ℂ := fun t => ∫ v : ℝ in Ioi 0, F t v
  have hInt : ∀ t : ℝ, IntegrableOn (F t) (Ioi 0) := fun t =>
    nbglw_E_integrable_k7q2 hσ hWpos t
  change ‖E t1 - E t2‖ ≤ (6 / W ^ 2) * |t1 - t2|
  have hsub : E t1 - E t2 = ∫ v : ℝ in Ioi 0, (F t1 v - F t2 v) := by
    dsimp [E]
    exact (integral_sub (hInt t1) (hInt t2)).symm
  rw [hsub]
  let hh : ℝ → ℝ := fun v => |Real.log v| * v ^ (3 / 2 : ℝ) * Real.exp (-v)
  have hh_int : IntegrableOn hh (Ioi 0) :=
    nbglw_log_integrable_k7q2 (3 / 2) (Or.inr rfl)
  have hbound_int : IntegrableOn (fun v : ℝ => |t1 - t2| / W ^ 2 * hh v) (Ioi 0) :=
    hh_int.const_mul _
  have hpoint : ∀ᵐ v ∂(volume.restrict (Ioi 0)), ‖F t1 v - F t2 v‖ ≤
      |t1 - t2| / W ^ 2 * hh v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    simpa only [F] using nbglw_E_sub_norm_le_k7q2 hσ hWpos hv
  have hnorm_int : IntegrableOn (fun v : ℝ => ‖F t1 v - F t2 v‖) (Ioi 0) :=
    ((hInt t1).sub (hInt t2)).norm
  calc ‖∫ v : ℝ in Ioi 0, (F t1 v - F t2 v)‖
      ≤ ∫ v : ℝ in Ioi 0, ‖F t1 v - F t2 v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v : ℝ in Ioi 0, |t1 - t2| / W ^ 2 * hh v :=
        integral_mono_ae hnorm_int hbound_int hpoint
    _ = |t1 - t2| / W ^ 2 * ∫ v : ℝ in Ioi 0, hh v := integral_const_mul _ _
    _ ≤ |t1 - t2| / W ^ 2 * 6 := by
        have hle := nbglw_log_integral_le_six_k7q2 (3 / 2) (Or.inr rfl)
        have hnn : 0 ≤ |t1 - t2| / W ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hle hnn
    _ = (6 / W ^ 2) * |t1 - t2| := by ring

set_option maxHeartbeats 1000000 in
private theorem nbglw_mellin_gamma_k7q2 {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) : let σ : ℝ := if 0 ≤ δ then 1 else -1; let W : ℝ := 2 * Real.pi * |δ|; let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I; mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) s = W⁻¹ • (((1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (1 - s)) * (∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))) ∧
    (∫ v : ℝ in Set.Ioi (0 : ℝ), (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * ((1 / 2 : ℂ) ^ s * Complex.Gamma s)) := by
  intro σ W s
  let rayWeight (σ τ : ℝ) : ℂ := 1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ := -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ := rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ := rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) : IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(c * r))) (Ioi 0) := by
    have h0 := Real.GammaIntegral_convergent ha
    have h1 : IntegrableOn (fun r : ℝ => Real.exp (-(c * r)) * (c * r) ^ (a - 1)) (Ioi 0) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => Real.exp (-u) * u ^ (a - 1)) 0 hc).mpr
        (by simpa [mul_zero] using h0)
      simpa [Function.comp] using this
    have h2 : IntegrableOn (fun r : ℝ => c ^ (1 - a) * (Real.exp (-(c * r)) * (c * r) ^ (a - 1))) (Ioi 0) :=
      h1.const_mul _
    refine IntegrableOn.congr_fun h2 (fun r hr => ?_) measurableSet_Ioi
    have hr0 : 0 < r := hr
    rw [Real.mul_rpow hc.le hr0.le]
    have hc_pow : c ^ (1 - a) * c ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hc]
      norm_num
    calc
      c ^ (1 - a) * (Real.exp (-(c * r)) * (c ^ (a - 1) * r ^ (a - 1)))
          = (c ^ (1 - a) * c ^ (a - 1)) * (r ^ (a - 1) * Real.exp (-(c * r))) := by ring
      _ = r ^ (a - 1) * Real.exp (-(c * r)) := by rw [hc_pow, one_mul]
  have exp_neg_mul_sq_le (α r : ℝ) (_hα : 0 ≤ α) : Real.exp (-(α * r ^ 2)) ≤ Real.exp (α / 4) * Real.exp (-(α * r)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsq : 0 ≤ (r - 1 / 2) ^ 2 := sq_nonneg (r - 1 / 2)
    nlinarith
  have rayWeight_mem_slitPlane (σ τ : ℝ) : rayWeight σ τ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    left
    simp [rayWeight]
  have rayWeight_ne_zero (σ τ : ℝ) : rayWeight σ τ ≠ 0 :=
    Complex.slitPlane_ne_zero (rayWeight_mem_slitPlane σ τ)
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) : ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have norm_rayWeight_le_two (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) : ‖rayWeight σ τ‖ ≤ 2 := by
    have hnorm_sq := norm_rayWeight_sq σ τ hσ
    nlinarith [norm_nonneg (rayWeight σ τ), hnorm_sq, sq_nonneg τ, hτ0, hτ1]
  have norm_rayWeight_ge_one (σ τ : ℝ) : 1 ≤ ‖rayWeight σ τ‖ := by
    have hre : (rayWeight σ τ).re = 1 := by simp [rayWeight]
    linarith [Complex.re_le_norm (rayWeight σ τ)]
  have norm_rayWeight_cpow_le {s : ℂ} (hre : s.re = 1 / 2) (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) : ‖rayWeight σ τ ^ s‖ ≤ 2 * Real.exp (|s.im| * Real.pi) := by
    rw [Complex.norm_cpow_of_ne_zero (rayWeight_ne_zero σ τ) s, hre]
    have hnorm_le := norm_rayWeight_le_two σ τ hσ hτ0 hτ1
    have hrpow_le : ‖rayWeight σ τ‖ ^ (1 / 2 : ℝ) ≤ 2 := by
      have h1 : ‖rayWeight σ τ‖ ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have harg : -((rayWeight σ τ).arg * s.im) ≤ |s.im| * Real.pi := by
      have harg_abs : |(rayWeight σ τ).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
      have hmul : |(rayWeight σ τ).arg * s.im| ≤ |s.im| * Real.pi := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left harg_abs (abs_nonneg _)
      exact le_trans (neg_le_abs _) hmul
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul hrpow_le (Real.exp_le_exp.mpr harg) (Real.exp_nonneg _) (by norm_num)
  have rayExp_re (z₀ : ℂ) (α σ τ r : ℝ) (hσ : σ ^ 2 = 1) : (rayExp z₀ α σ τ r).re = -(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r := by
    simp only [rayExp, rayWeight, sq]
    simp
    linear_combination α * r ^ 2 * τ ^ 2 * hσ
  have norm_rayIntegrand_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1) {r : ℝ} (hr : 0 < r) : ‖rayIntegrand s z₀ α σ τ r‖ = ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayIntegrand, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have hs1 : (s - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hs1]
  have norm_rayPrim_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1) {r : ℝ} (hr : 0 < r) : ‖rayPrim s z₀ α σ τ r‖ = ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 : ℝ) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayPrim, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, hre]
  have hasDerivAt_rayWeight (σ τ : ℝ) : HasDerivAt (fun u : ℝ => rayWeight σ u) ((σ : ℂ) * Complex.I) τ := by
    unfold rayWeight
    have h1 : HasDerivAt (fun u : ℝ => ((u * σ : ℝ) : ℂ)) (σ : ℂ) τ := by
      have := (hasDerivAt_id τ).mul_const σ
      simpa using this.ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hasDerivAt_rayIntegrand_tau (s z₀ : ℂ) (α σ τ : ℝ) {r : ℝ} (_hr : 0 < r) : HasDerivAt (fun u : ℝ => rayIntegrand s z₀ α σ u r) (((σ : ℂ) * Complex.I / rayWeight σ τ) * ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r)) τ := by
    have hw := hasDerivAt_rayWeight σ τ
    have hws : HasDerivAt (fun u : ℝ => rayWeight σ u ^ s) (s * rayWeight σ τ ^ (s - 1) * ((σ : ℂ) * Complex.I)) τ :=
      (Complex.hasStrictDerivAt_cpow_const (rayWeight_mem_slitPlane σ τ)).hasDerivAt.comp τ hw
    have hw2 : HasDerivAt (fun u : ℝ => rayWeight σ u ^ 2) (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) τ := by
      simpa [sq] using (hw.fun_mul hw).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ u r) (-((α : ℂ) * (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) * (r : ℂ) ^ 2) - z₀ * ((σ : ℂ) * Complex.I) * (r : ℂ)) τ := by
      unfold rayExp
      exact ((hw2.const_mul (α : ℂ)).mul_const ((r : ℂ) ^ 2)).neg.sub
        ((hw.const_mul z₀).mul_const (r : ℂ))
    have hexp := hexp_arg.cexp
    have hprod := (hws.mul_const ((r : ℂ) ^ (s - 1))).mul hexp
    refine hprod.congr_deriv ?_
    have hw_ne := rayWeight_ne_zero σ τ
    have hws_split : rayWeight σ τ ^ s = rayWeight σ τ ^ (s - 1) * rayWeight σ τ := by
      symm
      calc
        rayWeight σ τ ^ (s - 1) * rayWeight σ τ
            = rayWeight σ τ ^ (s - 1) * rayWeight σ τ ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = rayWeight σ τ ^ s := by
            rw [← Complex.cpow_add _ _ hw_ne]
            congr 1; ring
    unfold rayIntegrand
    rw [div_eq_mul_inv]
    calc
      s * rayWeight σ τ ^ (s - 1) * (↑σ * Complex.I) * ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r) +
          rayWeight σ τ ^ s * ↑r ^ (s - 1) *
            (Complex.exp (rayExp z₀ α σ τ r) *
              (-(↑α * (2 * rayWeight σ τ * (↑σ * Complex.I)) * ↑r ^ 2) - z₀ * (↑σ * Complex.I) * ↑r))
        = (↑σ * Complex.I * (rayWeight σ τ)⁻¹) *
            ((s * (rayWeight σ τ ^ (s - 1) * rayWeight σ τ) -
              (2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 + z₀ * rayWeight σ τ * ↑r) * rayWeight σ τ ^ s) *
              ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)) := by
          field_simp [hw_ne]
          ring
      _ = ↑σ * Complex.I * (rayWeight σ τ)⁻¹ *
            ((s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r) *
              (rayWeight σ τ ^ s * ↑r ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r))) := by
          rw [← hws_split]
          ring
  have hasDerivAt_rayPrim_r (s z₀ : ℂ) (hs : s ≠ 0) (α σ τ : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (fun u : ℝ => rayPrim s z₀ α σ τ u) ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r) r := by
    have hrs : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r :=
      hasDerivAt_ofReal_cpow_const hr.ne' hs
    have hr1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hr2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa [sq] using (hr1.fun_mul hr1).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ τ u) (-((α : ℂ) * rayWeight σ τ ^ 2 * (2 * (r : ℂ))) - z₀ * rayWeight σ τ * 1) r := by
      unfold rayExp
      exact (hr2.const_mul ((α : ℂ) * rayWeight σ τ ^ 2)).neg.sub
        (hr1.const_mul (z₀ * rayWeight σ τ))
    have hexp := hexp_arg.cexp
    have hprod := (hrs.const_mul (rayWeight σ τ ^ s)).mul hexp
    refine hprod.congr_deriv ?_
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hrs_split : (r : ℂ) ^ s = (r : ℂ) ^ (s - 1) * (r : ℂ) := by
      symm
      calc
        (r : ℂ) ^ (s - 1) * (r : ℂ) = (r : ℂ) ^ (s - 1) * (r : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
        _ = (r : ℂ) ^ s := by
            rw [← Complex.cpow_add _ _ hr_ne]
            congr 1; ring
    unfold rayIntegrand
    rw [hrs_split]
    ring
  have ray_rotation_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) {α σ : ℝ} (hα : 0 ≤ α) (hσ : σ ^ 2 = 1) (hz_re : 0 ≤ z₀.re) (hW : 0 < -σ * z₀.im) (h0_decay : 0 < α ∨ 0 < z₀.re) : ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 0 r = ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 1 r := by
    let W := -σ * z₀.im
    let H : ℝ → ℂ := fun τ => ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ τ r
    let Cw : ℝ := 2 * Real.exp (|s.im| * Real.pi)
    have hCw_pos : 0 < Cw := by dsimp [Cw]; positivity
    have hs_ne : s ≠ 0 := by
      intro h; rw [h] at hre; norm_num at hre
    have hlin : ∀ τ : ℝ, z₀.re - τ * σ * z₀.im = z₀.re + τ * W := by
      intro τ; dsimp [W]; ring
    have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (fun r : ℝ => rayIntegrand s z₀ α σ τ r) (volume.restrict (Ioi 0)) := by
      intro τ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · intro r hr
        exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
      · refine Continuous.continuousOn ?_
        unfold rayExp
        fun_prop
    have hderiv_zero : ∀ τ₀ ∈ Ioo (0 : ℝ) 1, HasDerivAt H 0 τ₀ := by
      intro τ₀ hτ₀
      let ε := τ₀ / 2
      have hε : 0 < ε := by dsimp [ε]; linarith [hτ₀.1]
      have hnhds : Ioo ε 1 ∈ 𝓝 τ₀ := Ioo_mem_nhds (by dsimp [ε]; linarith [hτ₀.1]) hτ₀.2
      let c := ε * W
      have hc : 0 < c := mul_pos hε hW
      let F' : ℝ → ℝ → ℂ := fun τ r => ((σ : ℂ) * Complex.I / rayWeight σ τ) * ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) * rayIntegrand s z₀ α σ τ r)
      let bound : ℝ → ℝ := fun r => 2 * Cw * (‖s‖ * r ^ (1 / 2 - 1 : ℝ) + 8 * α * r ^ (5 / 2 - 1 : ℝ) + 2 * ‖z₀‖ * r ^ (3 / 2 - 1 : ℝ)) * Real.exp (-(c * r))
      have hbound_int : IntegrableOn bound (Ioi 0) := by
        have i1 : IntegrableOn (fun x => 2 * Cw * ‖s‖ * (x ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc).const_mul _
        have i2 : IntegrableOn (fun x => 2 * Cw * (8 * α) * (x ^ (5 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 5 / 2) hc).const_mul _
        have i3 : IntegrableOn (fun x => 2 * Cw * (2 * ‖z₀‖) * (x ^ (3 / 2 - 1 : ℝ) * Real.exp (-(c * x)))) (Ioi 0) :=
          (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 3 / 2) hc).const_mul _
        refine IntegrableOn.congr_fun ((i1.add i2).add i3) (fun r _ => ?_) measurableSet_Ioi
        dsimp [bound]; ring
      have hF_int : IntegrableOn (fun r : ℝ => rayIntegrand s z₀ α σ τ₀ r) (Ioi 0) := by
        refine (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc |>.const_mul Cw).mono'
          (hmeas τ₀) ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ₀ hσ hr0, hlin τ₀]
        have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
        have hexp_le : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ Real.exp (-(c * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
          have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
          have h2 : c ≤ z₀.re + τ₀ * W := by dsimp [c, ε]; nlinarith [hτ₀.1, hW, hz_re]
          have h3 : c * r ≤ (z₀.re + τ₀ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr_eq : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr_eq]
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        have h_step1 : ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) ≤ Cw * r ^ (1 / 2 - 1 : ℝ) :=
          mul_le_mul_of_nonneg_right hw_le hrp_nn
        calc
          ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * Real.exp (-(c * r)) :=
              mul_le_mul h_step1 hexp_le (Real.exp_nonneg _) (mul_nonneg hCw_pos.le hrp_nn)
          _ = Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c * r))) := by ring
      have hF'_meas : AEStronglyMeasurable (F' τ₀) (volume.restrict (Ioi 0)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        dsimp [F']
        refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
        · refine Continuous.continuousOn ?_; fun_prop
        · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
          · intro r hr
            exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
          · refine Continuous.continuousOn ?_; unfold rayExp; fun_prop
      have hdom : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1, ‖F' τ r‖ ≤ bound r := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ hτ
        have hr0 : 0 < r := hr
        have hτ0 : 0 < τ := lt_trans hε hτ.1
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_div]
        have h_pref : ‖(σ : ℂ) * Complex.I‖ / ‖rayWeight σ τ‖ ≤ 2 := by
          have hσ_norm : ‖(σ : ℂ) * Complex.I‖ = 1 := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact sq_eq_one_iff.mp hσ |>.elim (fun h => by simp [h]) (fun h => by simp [h])
          have hw_ge := norm_rayWeight_ge_one σ τ
          rw [hσ_norm]
          exact le_trans (div_le_one_of_le₀ hw_ge (by positivity)) (by norm_num)
        have hw_le2 : ‖rayWeight σ τ‖ ≤ 2 := norm_rayWeight_le_two σ τ hσ (by linarith) hτ.2.le
        have h_poly : ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖ ≤ ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by
          have hw_sq4 : ‖rayWeight σ τ‖ ^ 2 ≤ 4 := by nlinarith [hw_le2, norm_nonneg (rayWeight σ τ)]
          have hp1 : 2 * α * ‖rayWeight σ τ‖ ^ 2 * r ^ 2 ≤ 8 * α * r ^ 2 := by
            have : 2 * α * ‖rayWeight σ τ‖ ^ 2 ≤ 8 * α := by nlinarith [hα, hw_sq4]
            exact mul_le_mul_of_nonneg_right this (sq_nonneg r)
          have hp2 : ‖z₀‖ * ‖rayWeight σ τ‖ * r ≤ 2 * ‖z₀‖ * r := by
            have : ‖z₀‖ * ‖rayWeight σ τ‖ ≤ 2 * ‖z₀‖ := by nlinarith [hw_le2, norm_nonneg z₀]
            exact mul_le_mul_of_nonneg_right this hr0.le
          calc
            ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖
              ≤ ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2‖ + ‖z₀ * rayWeight σ τ * (r : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖s‖ + ‖2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2‖ + ‖z₀ * rayWeight σ τ * (r : ℂ)‖ := by
                gcongr; exact norm_sub_le _ _
            _ = ‖s‖ + 2 * α * ‖rayWeight σ τ‖ ^ 2 * r ^ 2 + ‖z₀‖ * ‖rayWeight σ τ‖ * r := by
                simp only [norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg hα, abs_of_pos hr0]
            _ ≤ ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by linarith
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hws_le : ‖rayWeight σ τ ^ s‖ ≤ Cw := norm_rayWeight_cpow_le hre σ τ hσ (by linarith) hτ.2.le
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (-(c * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ0, hτ.2]
          have h1 : 0 ≤ α * (1 - τ ^ 2) * r ^ 2 := by positivity
          have h2 : c ≤ z₀.re + τ * W := by dsimp [c]; nlinarith [hτ.1, hW, hz_re]
          have h3 : c * r ≤ (z₀.re + τ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr2 : r ^ 2 * r ^ (-(1 / 2 : ℝ)) = r ^ (5 / 2 - 1 : ℝ) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]; norm_num
        have hr1 : r * r ^ (-(1 / 2 : ℝ)) = r ^ (3 / 2 - 1 : ℝ) := by
          calc
            r * r ^ (-(1 / 2 : ℝ)) = r ^ (1 : ℝ) * r ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = r ^ (3 / 2 - 1 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        have h_in1 : ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)) := by
          have hrn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hws_le hrn) hexp_le (Real.exp_nonneg _)
            (mul_nonneg hCw_pos.le hrn)
        have h_in2 : ‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ * (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)) ≤ (‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r))) :=
          mul_le_mul h_poly h_in1 (by positivity) (by positivity)
        calc
          ‖(σ : ℂ) * Complex.I‖ / ‖rayWeight σ τ‖ *
              (‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
                (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)))
            ≤ 2 * ((‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)))) :=
              mul_le_mul h_pref h_in2 (by positivity) (by norm_num)
          _ = 2 * Cw * (‖s‖ * r ^ (-(1 / 2 : ℝ)) + 8 * α * (r ^ 2 * r ^ (-(1 / 2 : ℝ))) +
                2 * ‖z₀‖ * (r * r ^ (-(1 / 2 : ℝ)))) * Real.exp (-(c * r)) := by ring
          _ = bound r := by rw [hr2, hr1, hr0']
      have hdiff : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1, HasDerivAt (fun u => rayIntegrand s z₀ α σ u r) (F' τ r) τ := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ _
        exact hasDerivAt_rayIntegrand_tau s z₀ α σ τ hr
      obtain ⟨hF'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hnhds (Eventually.of_forall hmeas) hF_int hF'_meas hdom hbound_int hdiff
      let G' : ℝ → ℂ := fun r => (s - 2 * (α : ℂ) * rayWeight σ τ₀ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ₀ * (r : ℂ)) * rayIntegrand s z₀ α σ τ₀ r
      have hF'_eq : ∫ r in Ioi 0, F' τ₀ r = ((σ : ℂ) * Complex.I / rayWeight σ τ₀) * ∫ r in Ioi 0, G' r := by
        dsimp [F', G']
        exact integral_const_mul _ _
      have hG'_int : IntegrableOn G' (Ioi 0) := by
        let c_pref : ℂ := (σ : ℂ) * Complex.I / rayWeight σ τ₀
        have hmul_inv : c_pref ≠ 0 := by
          refine div_ne_zero (mul_ne_zero ?_ Complex.I_ne_zero) (rayWeight_ne_zero σ τ₀)
          exact Complex.ofReal_ne_zero.mpr (by intro h0; rw [h0] at hσ; norm_num at hσ)
        have htmp : IntegrableOn (fun x => c_pref⁻¹ * F' τ₀ x) (Ioi 0) := hF'_int.const_mul _
        refine IntegrableOn.congr_fun htmp (fun r _ => ?_) measurableSet_Ioi
        change c_pref⁻¹ * (c_pref * G' r) = G' r
        exact inv_mul_cancel_left₀ hmul_inv (G' r)
      have hprim0 : rayPrim s z₀ α σ τ₀ 0 = 0 := by
        simp [rayPrim, Complex.zero_cpow hs_ne]
      have hcont0 : ContinuousWithinAt (rayPrim s z₀ α σ τ₀) (Ici 0) 0 := by
        rw [ContinuousWithinAt, hprim0]
        refine squeeze_zero_norm' (a := fun r : ℝ => Cw * r ^ (1 / 2 : ℝ)) ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with r hr
          rcases eq_or_lt_of_le (mem_Ici.mp hr) with rfl | hr0
          · simp [hprim0]
          · rw [norm_rayPrim_eq hre α σ τ₀ hσ hr0, hlin τ₀]
            have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
              norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
            have hexp_le1 : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ 1 := by
              apply Real.exp_le_one_iff.mpr
              have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
              have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
              have h2 : 0 ≤ (z₀.re + τ₀ * W) * r := mul_nonneg (by nlinarith [hz_re, hτ₀.1, hW]) hr0.le
              linarith
            have hrp_nn : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg hr0.le _
            calc
              ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 : ℝ) *
                  Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
                ≤ (Cw * r ^ (1 / 2 : ℝ)) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le1 (Real.exp_nonneg _)
                    (mul_nonneg hCw_pos.le hrp_nn)
              _ = Cw * r ^ (1 / 2 : ℝ) := mul_one _
        · have h_rpow : Tendsto (fun r : ℝ => Cw * r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
            simpa using (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto.const_mul Cw
          exact h_rpow.mono_left nhdsWithin_le_nhds
      have htend_top : Tendsto (rayPrim s z₀ α σ τ₀) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun r : ℝ => Cw * (r ^ (1 / 2 : ℝ) * Real.exp (-(c * r)))) ?_ ?_
        · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr0
          rw [norm_rayPrim_eq hre α σ τ₀ hσ hr0, hlin τ₀]
          have hw_le : ‖rayWeight σ τ₀ ^ s‖ ≤ Cw :=
            norm_rayWeight_cpow_le hre σ τ₀ hσ (by linarith [hτ₀.1]) hτ₀.2.le
          have hexp_le : Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r) ≤ Real.exp (-(c * r)) := by
            apply Real.exp_le_exp.mpr
            have h1mt : 0 ≤ 1 - τ₀ ^ 2 := by nlinarith [hτ₀.1, hτ₀.2]
            have h1 : 0 ≤ α * (1 - τ₀ ^ 2) * r ^ 2 := by positivity
            have h2 : c ≤ z₀.re + τ₀ * W := by dsimp [c, ε]; nlinarith [hτ₀.1, hW, hz_re]
            have h3 : c * r ≤ (z₀.re + τ₀ * W) * r := mul_le_mul_of_nonneg_right h2 (le_of_lt hr0)
            linarith
          have hrp_nn : 0 ≤ r ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hr0) _
          calc
            ‖rayWeight σ τ₀ ^ s‖ * r ^ (1 / 2 : ℝ) *
                Real.exp (-(α * (1 - τ₀ ^ 2) * r ^ 2) - (z₀.re + τ₀ * W) * r)
              ≤ (Cw * r ^ (1 / 2 : ℝ)) * Real.exp (-(c * r)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (Real.exp_nonneg _)
                  (mul_nonneg hCw_pos.le hrp_nn)
            _ = Cw * (r ^ (1 / 2 : ℝ) * Real.exp (-(c * r))) := by ring
        · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) c hc).const_mul Cw
      have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont0
        (fun r hr => hasDerivAt_rayPrim_r s z₀ hs_ne α σ τ₀ hr) hG'_int htend_top
      rw [hprim0, sub_zero] at hftc
      rw [hF'_eq, hftc, mul_zero] at hH_deriv
      exact hH_deriv
    have hconst_Ioo : ∀ τ ∈ Ioo (0 : ℝ) 1, H τ = H (1 / 2) := by
      intro τ hτ
      refine IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo (convex_Ioo 0 1).isPreconnected
        (fun u hu => (hderiv_zero u hu).differentiableAt.differentiableWithinAt)
        (fun u hu => (hderiv_zero u hu).deriv) hτ ⟨by norm_num, by norm_num⟩
    have htend0 : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) := by
      let c₀ : ℝ := if 0 < α then (3 / 8) * α else z₀.re
      have hc₀ : 0 < c₀ := by
        dsimp [c₀]
        split_ifs with hα_pos
        · positivity
        · rcases h0_decay with h1 | h2
          · exact absurd h1 hα_pos
          · exact h2
      let C₀ : ℝ := Cw * Real.exp (α / 4)
      have hdom0 : IntegrableOn (fun r : ℝ => C₀ * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₀ * r)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc₀).const_mul C₀
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hmeas) ?_ hdom0 ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hw_le : ‖rayWeight σ τ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ hσ (by linarith [hτ.1]) (by linarith [hτ.2])
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (α / 4) * Real.exp (-(c₀ * r)) := by
          dsimp [c₀]
          split_ifs with hα_pos
          · have h1 : (3 / 8) * α * r ^ 2 ≤ α * (1 - τ ^ 2) * r ^ 2 := by
              have h1t : (3 / 8 : ℝ) ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
              have h1a : 3 / 8 * α ≤ α * (1 - τ ^ 2) := by
                simpa [mul_comm] using mul_le_mul_of_nonneg_left h1t hα_pos.le
              exact mul_le_mul_of_nonneg_right h1a (sq_nonneg r)
            have h2 : 0 ≤ (z₀.re + τ * W) * r := mul_nonneg (by nlinarith [hz_re, hτ.1, hW]) hr0.le
            calc
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
                ≤ Real.exp (-((3 / 8 * α) * r ^ 2)) := Real.exp_le_exp.mpr (by linarith)
              _ ≤ Real.exp ((3 / 8 * α) / 4) * Real.exp (-((3 / 8 * α) * r)) :=
                  exp_neg_mul_sq_le (3 / 8 * α) r (by positivity)
              _ ≤ Real.exp (α / 4) * Real.exp (-((3 / 8 * α) * r)) := by
                  gcongr; linarith
          · have hα0 : α = 0 := le_antisymm (not_lt.mp hα_pos) hα
            subst hα0
            simp only [zero_mul, neg_zero, zero_sub, zero_div, Real.exp_zero, one_mul]
            apply Real.exp_le_exp.mpr
            have htr : 0 ≤ τ * W * r := mul_nonneg (mul_nonneg hτ.1.le hW.le) hr0.le
            linarith
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr0']
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        calc
          ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * (Real.exp (α / 4) * Real.exp (-(c₀ * r))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (by positivity)
                (mul_nonneg hCw_pos.le hrp_nn)
          _ = C₀ * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₀ * r))) := by dsimp [C₀]; ring
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        exact (hasDerivAt_rayIntegrand_tau s z₀ α σ 0 hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend1 : Tendsto H (𝓝[<] 1) (𝓝 (H 1)) := by
      let c₁ : ℝ := (1 / 2) * W
      have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
      have hdom1 : IntegrableOn (fun r : ℝ => Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₁ * r)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hc₁).const_mul Cw
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hmeas) ?_ hdom1 ?_
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with τ hτ
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        have hr0 : 0 < r := hr
        rw [norm_rayIntegrand_eq hre α σ τ hσ hr0, hlin τ]
        have hw_le : ‖rayWeight σ τ ^ s‖ ≤ Cw :=
          norm_rayWeight_cpow_le hre σ τ hσ (by linarith [hτ.1]) hτ.2.le
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤ Real.exp (-(c₁ * r)) := by
          apply Real.exp_le_exp.mpr
          have h1mt : 0 ≤ 1 - τ ^ 2 := by nlinarith [hτ.1, hτ.2]
          have h1 : 0 ≤ α * (1 - τ ^ 2) * r ^ 2 := by positivity
          have h2 : c₁ ≤ z₀.re + τ * W := by dsimp [c₁]; nlinarith [hz_re, hτ.1, hW]
          have h3 : c₁ * r ≤ (z₀.re + τ * W) * r := mul_le_mul_of_nonneg_right h2 hr0.le
          linarith
        have hr0' : r ^ (-(1 / 2 : ℝ)) = r ^ (1 / 2 - 1 : ℝ) := by norm_num
        rw [hr0']
        have hrp_nn : 0 ≤ r ^ (1 / 2 - 1 : ℝ) := Real.rpow_nonneg hr0.le _
        calc
          ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 - 1 : ℝ) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)
            ≤ (Cw * r ^ (1 / 2 - 1 : ℝ)) * Real.exp (-(c₁ * r)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hw_le hrp_nn) hexp_le (Real.exp_nonneg _)
                (mul_nonneg hCw_pos.le hrp_nn)
          _ = Cw * (r ^ (1 / 2 - 1 : ℝ) * Real.exp (-(c₁ * r))) := by ring
      · rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr
        exact (hasDerivAt_rayIntegrand_tau s z₀ α σ 1 hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h0_eq : H 0 = H (1 / 2) := by
      have h_ev : H =ᶠ[𝓝[>] 0] fun _ => H (1 / 2) := by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
        exact hconst_Ioo τ hτ
      exact tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' h_ev.symm)
    have h1_eq : H 1 = H (1 / 2) := by
      have h_ev : H =ᶠ[𝓝[<] 1] fun _ => H (1 / 2) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with τ hτ
        exact hconst_Ioo τ hτ
      exact tendsto_nhds_unique htend1 (tendsto_const_nhds.congr' h_ev.symm)
    exact h0_eq.trans h1_eq.symm
  have mellin_gauss_eq {δ : ℝ} (_hδ : 1 ≤ |δ|) (t : ℝ) (_hpos : 0 < |δ|) : let σ : ℝ := if 0 ≤ δ then 1 else -1; let W : ℝ := 2 * Real.pi * |δ|; let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I; mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s = W⁻¹ • ((rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s) := by
    intro σ W s
    have hσ_cases : σ = 1 ∨ σ = -1 := by
      dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    have hσ2 : σ ^ 2 = 1 := by rcases hσ_cases with h | h <;> simp [h]
    have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
    have hσ_abs : σ * |δ| = δ := by
      dsimp [σ]
      split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (lt_of_not_ge h)]
    have hσW : σ * W = 2 * Real.pi * δ := by
      dsimp [W]; linear_combination 2 * Real.pi * hσ_abs
    have hW_pos : 0 < W := by dsimp [W]; positivity
    have hs_re : s.re = 1 / 2 := by simp [s]
    let z₀ : ℂ := -Complex.I * ↑(σ * W)
    have hz_re : 0 ≤ z₀.re := by simp [z₀]
    have hz_W : 0 < -σ * z₀.im := by
      have : -σ * z₀.im = σ ^ 2 * W := by simp [z₀]; ring
      rw [this, hσ2, one_mul]; exact hW_pos
    have hrot := ray_rotation_eq (s := s) (z₀ := z₀) (α := 1 / 2) (σ := σ)
      hs_re (by norm_num) hσ2 hz_re hz_W (Or.inl (by norm_num))
    have hmellin : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s = ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ (1 / 2) σ 0 r := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      dsimp only [smul_eq_mul, rayIntegrand, rayExp, rayWeight, z₀]
      rw [hσW, zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.one_cpow, one_pow,
        mul_one, one_mul, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hmellin, hrot]
    let g : ℝ → ℂ := fun v => (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * ((v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
    have h_integrand_eq : EqOn (fun r : ℝ => rayIntegrand s z₀ (1 / 2) σ 1 r) (fun r : ℝ => g (W * r)) (Ioi 0) := by
      intro r hr
      have hr0 : 0 < r := hr
      dsimp only [g, rayIntegrand, rayExp]
      have hWr_cpow : ((W * r : ℝ) : ℂ) ^ (s - 1) = (W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hW_pos.le hr0.le]
      have hW_cancel : (W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1) = 1 := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hW_pos.ne')]
        have : (1 - s) + (s - 1) = 0 := by ring
        rw [this, Complex.cpow_zero]
      have hvW : W * r / W = r := mul_div_cancel_left₀ r hW_pos.ne'
      have hexp_eq : -((1 - (σ : ℂ) * Complex.I) * ↑(W * r)) + (-Complex.I * ↑(σ * (W * r / W) ^ 2)) = -(((1 / 2 : ℝ) : ℂ) * rayWeight σ 1 ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ 1 * (r : ℂ) := by
        rw [hvW]
        have hw1_sq : rayWeight σ 1 ^ 2 = 2 * (σ : ℂ) * Complex.I := by
          simp only [rayWeight, one_mul]
          calc
            (1 + (σ : ℂ) * Complex.I) ^ 2 = 1 + 2 * (σ : ℂ) * Complex.I + (σ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
            _ = 2 * (σ : ℂ) * Complex.I := by rw [Complex.I_sq, hσc]; ring
        have hz_w1 : z₀ * rayWeight σ 1 = (1 - (σ : ℂ) * Complex.I) * (W : ℂ) := by
          simp only [z₀, rayWeight, one_mul]
          push_cast
          calc
            -Complex.I * ((σ : ℂ) * (W : ℂ)) * (1 + (σ : ℂ) * Complex.I)
                = (-(σ : ℂ) ^ 2 * Complex.I ^ 2 - (σ : ℂ) * Complex.I) * (W : ℂ) := by ring
            _ = (1 - (σ : ℂ) * Complex.I) * (W : ℂ) := by rw [Complex.I_sq, hσc]; ring
        rw [hw1_sq, hz_w1]
        push_cast
        ring
      rw [hWr_cpow, mul_assoc ((W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1)), ← Complex.exp_add, hexp_eq]
      calc
        rayWeight σ 1 ^ s * ↑r ^ (s - 1) *
            Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)
          = (rayWeight σ 1 ^ s * ((W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1))) *
              (↑r ^ (s - 1) *
                Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            rw [hW_cancel, mul_one, mul_assoc]
        _ = rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s) *
              ((W : ℂ) ^ (s - 1) * ↑r ^ (s - 1) *
                Complex.exp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_integrand_eq]
    rw [integral_comp_mul_left_Ioi g 0 hW_pos, mul_zero]
    have hg_pull : ∫ x : ℝ in Ioi 0, g x = (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s := by
      dsimp [g, J_int]
      exact integral_const_mul _ _
    rw [hg_pull]
  constructor
  · simpa only [J_int, rayWeight] using mellin_gauss_eq hδ t (lt_of_lt_of_le zero_lt_one hδ)
  · have hσ2 : σ ^ 2 = 1 := by
      dsimp [σ]; split_ifs <;> norm_num
    have hre : s.re = 1 / 2 := by simp [s]
    let z₀ : ℂ := 1 - (σ : ℂ) * Complex.I
    have hz_re : 0 ≤ z₀.re := by simp [z₀]
    have hWg : 0 < -σ * z₀.im := by
      have : -σ * z₀.im = σ ^ 2 := by simp [z₀]; ring
      rw [this, hσ2]; norm_num
    have hrot := ray_rotation_eq (s := s) (z₀ := z₀) (α := 0) (σ := σ)
      hre (by norm_num) hσ2 hz_re hWg (Or.inr (by simp [z₀]))
    have h0 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 0 v) =
        ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      simp [rayIntegrand, rayExp, rayWeight, z₀]
    have h1 : (∫ v : ℝ in Ioi 0, rayIntegrand s z₀ 0 σ 1 v) =
        rayWeight σ 1 ^ s * ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(2 * (v : ℂ))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
      have hσc : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
      have hz_prod : z₀ * rayWeight σ 1 = 2 := by
        simp only [z₀, rayWeight, one_mul]
        calc
          (1 - (σ : ℂ) * Complex.I) * (1 + (σ : ℂ) * Complex.I) = 1 - (σ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = 2 := by rw [Complex.I_sq, hσc]; ring
      dsimp only [rayIntegrand, rayExp]
      rw [Complex.ofReal_zero, zero_mul, zero_mul, neg_zero, zero_sub, hz_prod]
      ring
    have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := 2)
      (by linarith : 0 < s.re) (by norm_num : (0 : ℝ) < 2)
    rw [h0, h1] at hrot
    rw [hrot]
    have hc := congrArg (rayWeight σ 1 ^ s * ·) hgam
    rw [show ((1 : ℂ) / ((2 : ℝ) : ℂ)) = (1 / 2 : ℂ) by norm_num,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num] at hc
    simpa only [rayWeight, one_mul] using hc

private theorem nbglw_J_sub_J_inf_le_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W)
    {s : ℂ} (hre : s.re = 1 / 2) :
    ‖(∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
      - (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))))‖
    ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
  let J_int : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  change ‖J_int - J_inf‖ ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi)
  have hW_pos : 0 < W := hWpos
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let f1 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let f2 : ℝ → ℂ := fun v =>
    (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have hf2_meas : AEStronglyMeasurable f2 (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    intro v hv
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hv))).continuousWithinAt
  have hf1_meas : AEStronglyMeasurable f1 (volume.restrict (Ioi 0)) :=
    hf2_meas.mul (Continuous.continuousOn (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi)
  have hdom_base : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
  have hf2_norm : ∀ v > (0 : ℝ), ‖f2 v‖ = Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) := by
    intro v hv
    dsimp [f2]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.norm_exp]
    have hs1 : (s - 1).re = 1 / 2 - 1 := by simp [hre]
    have hexp_re : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by simp
    rw [hs1, hexp_re, mul_comm]
  have hf2_int : IntegrableOn f2 (Ioi 0) := by
    refine hdom_base.mono' hf2_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    rw [hf2_norm v hv]
  have hf1_int : IntegrableOn f1 (Ioi 0) := by
    refine hdom_base.mono' hf1_meas ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    dsimp [f1]
    rw [norm_mul, hf2_norm v hv]
    have hexp1 : ‖Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))‖ = 1 := by
      have : -Complex.I * ↑(σ * (v / W) ^ 2) = ↑(-(σ * (v / W) ^ 2)) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, mul_one]
  have hsub_eq : J_int - J_inf = ∫ v : ℝ in Ioi 0, (f1 v - f2 v) := by
    dsimp [J_int, J_inf, f1, f2]
    exact (integral_sub hf1_int hf2_int).symm
  let g_bound : ℝ → ℝ := fun v => (1 / W ^ 2) * (Real.exp (-v) * v ^ (5 / 2 - 1 : ℝ))
  have hg_int : IntegrableOn g_bound (Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 5 / 2)).const_mul (1 / W ^ 2)
  have hpt : ∀ᵐ v ∂volume.restrict (Ioi 0), ‖f1 v - f2 v‖ ≤ g_bound v := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hv0 : 0 < v := hv
    have hfac : f1 v - f2 v = f2 v * (Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1) := by
      dsimp [f1, f2]
      have : -Complex.I * ↑(σ * (v / W) ^ 2) = Complex.I * ↑(-(σ * (v / W) ^ 2)) := by
        push_cast; ring
      rw [this]; ring
    rw [hfac, norm_mul, hf2_norm v hv0]
    have hexp_sub : ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖ ≤ v ^ 2 / W ^ 2 := by
      calc
        ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖
          ≤ ‖-(σ * (v / W) ^ 2)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
        _ = |σ| * (|v| / |W|) ^ 2 := by rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_div]
        _ = v ^ 2 / W ^ 2 := by rw [hσ_abs, one_mul, abs_of_pos hv0, abs_of_pos hW_pos, div_pow]
    have hv_rpow : v ^ (1 / 2 - 1 : ℝ) * v ^ 2 = v ^ (5 / 2 - 1 : ℝ) := by
      rw [← Real.rpow_natCast v 2, ← Real.rpow_add hv0]; norm_num
    calc
      Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) * ‖Complex.exp (Complex.I * ↑(-(σ * (v / W) ^ 2))) - 1‖
        ≤ Real.exp (-v) * v ^ (1 / 2 - 1 : ℝ) * (v ^ 2 / W ^ 2) := by
          exact mul_le_mul_of_nonneg_left hexp_sub (by positivity)
      _ = (1 / W ^ 2) * (Real.exp (-v) * (v ^ (1 / 2 - 1 : ℝ) * v ^ 2)) := by ring
      _ = g_bound v := by dsimp [g_bound]; rw [hv_rpow]
  have hnorm_int : ‖J_int - J_inf‖ ≤ ∫ v : ℝ in Ioi 0, g_bound v := by
    rw [hsub_eq]
    exact le_trans (norm_integral_le_integral_norm _)
      (integral_mono_ae (hf1_int.sub hf2_int).norm hg_int hpt)
  have hgam52 : ∫ v : ℝ in Ioi 0, g_bound v = (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
    dsimp [g_bound]
    rw [integral_const_mul, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 5 / 2)]
    have hg1 : Real.Gamma (5 / 2) = (3 / 2) * Real.Gamma (3 / 2) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hg2 : Real.Gamma (3 / 2) = (1 / 2) * Real.Gamma (1 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [hg1, hg2, Real.Gamma_one_half_eq]
    ring
  rw [hgam52] at hnorm_int
  exact hnorm_int

private lemma nbglw_W_cpow_comb_k7q2 (W : ℝ) (hW : W ≠ 0) (s : ℂ) :
    ((W : ℂ)⁻¹) * (W : ℂ) ^ (1 - s) = (W : ℂ) ^ (-s) := by
  have hWc : (W : ℂ) ≠ 0 := by exact_mod_cast hW
  rw [show ((W : ℂ)⁻¹) = (W : ℂ) ^ (-1 : ℂ) by rw [Complex.cpow_neg_one]]
  rw [← Complex.cpow_add _ _ hWc]
  congr 1
  ring

private lemma nbglw_E_eq_J_sub_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hWpos : 0 < W) (t : ℝ) :
    (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
      - (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) =
      ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1) := by
  let base : ℝ → ℂ := fun v => (v : ℂ) ^ (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) - 1) *
    Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have hbase : IntegrableOn base (Ioi 0) := by
    simpa only [base] using nbglw_base_integrable_k7q2 σ t
  have hE : IntegrableOn (fun v : ℝ => base v *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)) (Ioi 0) := by
    simpa only [base] using nbglw_E_integrable_k7q2 hσ hWpos t
  have hJint : IntegrableOn (fun v : ℝ => base v *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) (Ioi 0) := by
    have hsum := hbase.add hE
    refine hsum.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp [base]
    ring
  change (∫ v : ℝ in Ioi 0, base v * Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) -
      (∫ v : ℝ in Ioi 0, base v) = ∫ v : ℝ in Ioi 0, base v *
        (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)
  rw [← integral_sub hJint hbase]
  apply integral_congr_ae
  filter_upwards with v
  ring

private theorem nbglw_ratio_eq_k7q2 (δ : ℝ) (hδ : 1 ≤ |δ|) {t : ℝ}
    (hlo : -(23 / 16) ≤ t) (hhi : t ≤ -1) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let W : ℝ := 2 * Real.pi * |δ|
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    let r : ℂ := 1 + (σ : ℂ) * Complex.I
    let z : ℂ := 1 - (σ : ℂ) * Complex.I
    let Jint : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
    let Jinf : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ)))
    gaussianMellin δ s / (Complex.Gamma s *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)) = Jint / Jinf ∧
      (1 / 20 : ℝ) ≤ ‖Jinf‖ := by
  intro σ W s r z Jint Jinf
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hδ; norm_num at hδ
  have hσc : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hWpos : 0 < W := by
    dsimp [W]; have : 0 < |δ| := abs_pos.mpr hδ0; positivity
  have hmg := nbglw_mellin_gamma_k7q2 (δ := δ) hδ t
  have hσif : σ = (if 0 ≤ δ then 1 else -1) := rfl
  have hWif : W = 2 * Real.pi * |δ| := rfl
  have hrif : r = 1 + (σ : ℂ) * Complex.I := rfl
  have hzif : z = 1 - (σ : ℂ) * Complex.I := rfl
  have hsif : s = (1 / 2 : ℂ) + (t : ℝ) * Complex.I := rfl
  have hJintif : Jint = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := rfl
  have hJinfif : Jinf = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ)))) := rfl
  have hFraw : mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s =
      (W : ℂ)⁻¹ * (r ^ s * (W : ℂ) ^ (1 - s) * Jint) := by
    have h1 := hmg.1
    simp only [one_mul] at h1
    rw [← hWif, ← hσif, ← hsif, ← hrif, ← hzif, ← hJintif] at h1
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv] at h1
    exact h1
  have hWcomb := nbglw_W_cpow_comb_k7q2 W hWpos.ne' s
  have hF : gaussianMellin δ s = (W : ℂ) ^ (-s) * r ^ s * Jint := by
    have hFm : mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s =
        (W : ℂ) ^ (-s) * r ^ s * Jint := by
      calc mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s
          = (W : ℂ)⁻¹ * (r ^ s * (W : ℂ) ^ (1 - s) * Jint) := hFraw
        _ = ((W : ℂ)⁻¹ * (W : ℂ) ^ (1 - s)) * r ^ s * Jint := by ring
        _ = (W : ℂ) ^ (-s) * r ^ s * Jint := by rw [hWcomb]
    simpa only [gaussianMellin, e] using hFm
  have hJinf : Jinf = r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
    have h2 := hmg.2
    simp only [one_mul] at h2
    rw [← hσif, ← hsif, ← hrif, ← hzif, ← hJinfif] at h2
    exact h2
  have hJinf' : Jinf = Complex.Gamma s * (((1 / 2 : ℂ) ^ s) * r ^ s) := by
    rw [hJinf]; ring
  have hM : Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s) =
      (W : ℂ) ^ (-s) * r ^ s * Jinf := by
    have h := nbglw_main_term_eq_k7q2 δ hδ0 t
    simp only [one_mul] at h
    rw [← hWif, ← hσif, ← hsif, ← hrif] at h
    rw [h, ← hJinf']
  have hJlow' : (1 / 20 : ℝ) ≤ ‖Jinf‖ := by
    rw [hJinf, hrif, hsif]
    exact nbglw_J_inf_lower_formula_k7q2 hσc (t := t) hlo hhi
  have hJne : Jinf ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hJlow'
    norm_num at hJlow'
  have hSne : s ≠ 0 := by
    intro hs
    have hre : s.re = 1 / 2 := by simp [s]
    rw [hs] at hre
    simp at hre
  have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWpos.ne'
  have hWpow_ne : (W : ℂ) ^ (-s) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := (W : ℂ)) (y := -s)
      (by simpa using neg_ne_zero.mpr hSne)).mpr hWne
  have hrne : r ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [r] at hre
  have hrpow_ne : r ^ s ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (x := r) (y := s) hSne).mpr hrne
  have hPne : (W : ℂ) ^ (-s) * r ^ s ≠ 0 := mul_ne_zero hWpow_ne hrpow_ne
  have hMne : Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s) ≠ 0 := by
    rw [hM]; exact mul_ne_zero hPne hJne
  constructor
  · rw [hF, hM, div_eq_div_iff (mul_ne_zero hPne hJne) hJne]
    ring
  · exact hJlow'


/-- LEAF: P0014 page 43, proof of display 4.43, variation of F_delta between nearby ordinates for
bounded smoothing parameter, through the derivative in the ordinate of the Mellin integral, which is
the Mellin transform of the logarithm times the twisted Gaussian. HARD: uniform in `|δ| ≤ 100`
relative to the reference norm; numerically the derivative is at most 6.13 times the reference
norm. -/
theorem negative_bottom_gaussian_lower_window_mid_low_lipschitz_small_delta (δ : ℝ)
    (hδ : |δ| ≤ 100) {t₁ t₂ : ℝ}
    (h₁lo : -(23 / 16) ≤ t₁) (h₁hi : t₁ ≤ -(17 / 12))
    (h₂lo : -(23 / 16) ≤ t₂) (h₂hi : t₂ ≤ -(17 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖ ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

/-- LEAF: main term step, large parameter asymptotics of the Mellin transform of the twisted
Gaussian, P0014 page 43 and the treatment of `e^(-t^2/2) e(δ t)` in Helfgott: for `|δ| ≥ 100` and
ordinates from minus twenty three sixteenths to minus one, F_delta at `1/2 + i u` is
`Γ(s) (-2 π i δ)^(-s)` up to relative error one hundredth. Numerically at most 4e-6. HARD. -/
theorem negative_bottom_gaussian_lower_window_mid_low_large_delta_main_term_approx (δ : ℝ)
    (hδ : 100 ≤ |δ|) {u : ℝ} (hlo : -(23 / 16) ≤ u) (hhi : u ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) -
        Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ ≤
      (1 / 100) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  have hδ1 : 1 ≤ |δ| := le_trans (by norm_num) hδ
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hδ; norm_num at hδ
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let s : ℂ := (1 / 2 : ℂ) + (u : ℝ) * Complex.I
  let r : ℂ := 1 + (σ : ℂ) * Complex.I
  let z : ℂ := 1 - (σ : ℂ) * Complex.I
  let Jint : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ))) *
    Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let Jinf : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ)))
  have hσc : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hWpos : 0 < W := by
    dsimp [W]
    have : 0 < |δ| := abs_pos.mpr hδ0
    positivity
  have hmg := nbglw_mellin_gamma_k7q2 (δ := δ) hδ1 u
  have hσif : σ = (if 0 ≤ δ then 1 else -1) := rfl
  have hWif : W = 2 * Real.pi * |δ| := rfl
  have hrif : r = 1 + (σ : ℂ) * Complex.I := rfl
  have hzif : z = 1 - (σ : ℂ) * Complex.I := rfl
  have hsif : s = (1 / 2 : ℂ) + (u : ℝ) * Complex.I := rfl
  have hJintif : Jint = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := rfl
  have hJinfif : Jinf = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-(z * (v : ℂ)))) := rfl
  have hFraw : mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s =
      (W : ℂ)⁻¹ * (r ^ s * (W : ℂ) ^ (1 - s) * Jint) := by
    have h1 := hmg.1
    simp only [one_mul] at h1
    rw [← hWif, ← hσif, ← hsif, ← hrif, ← hzif, ← hJintif] at h1
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv] at h1
    exact h1
  have hWcomb := nbglw_W_cpow_comb_k7q2 W hWpos.ne' s
  have hF_mellin : mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s =
      (W : ℂ) ^ (-s) * r ^ s * Jint := by
    calc mellin (fun q : ℝ => (Real.exp (-q ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * q : ℝ) : ℂ))) s
        = (W : ℂ)⁻¹ * (r ^ s * (W : ℂ) ^ (1 - s) * Jint) := hFraw
      _ = ((W : ℂ)⁻¹ * (W : ℂ) ^ (1 - s)) * r ^ s * Jint := by ring
      _ = (W : ℂ) ^ (-s) * r ^ s * Jint := by rw [hWcomb]
  have hF : gaussianMellin δ s = (W : ℂ) ^ (-s) * r ^ s * Jint := by
    simpa only [gaussianMellin, e] using hF_mellin
  have hJinf : Jinf = r ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
    have h2 := hmg.2
    simp only [one_mul] at h2
    rw [← hσif, ← hsif, ← hrif, ← hzif, ← hJinfif] at h2
    exact h2
  have hJinf' : Jinf = Complex.Gamma s * (((1 / 2 : ℂ) ^ s) * r ^ s) := by
    rw [hJinf]; ring
  have hM : Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s) =
      (W : ℂ) ^ (-s) * r ^ s * Jinf := by
    have h := nbglw_main_term_eq_k7q2 δ hδ0 u
    simp only [one_mul] at h
    rw [← hWif, ← hσif, ← hsif, ← hrif] at h
    rw [h, ← hJinf']
  have hEb' : ‖Jint - Jinf‖ ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
    rw [hJintif, hJinfif, hzif]
    exact nbglw_J_sub_J_inf_le_k7q2 (σ := σ) (W := W) hσc hWpos (s := s) (by simp [s])
  have hKle : (3 / 4 : ℝ) * Real.sqrt Real.pi ≤ 4 / 3 := by
    have hpi : Real.pi < 256 / 81 := by linarith [Real.pi_lt_d2]
    have hsq1 : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 2 = 9 * Real.pi / 16 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    have hsq2 : ((4 / 3 : ℝ)) ^ 2 = 16 / 9 := by norm_num
    have hnn : 0 ≤ (3 / 4 : ℝ) * Real.sqrt Real.pi := by positivity
    have hsqle : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
      rw [hsq1, hsq2]; nlinarith
    nlinarith
  have hEb2 : ‖Jint - Jinf‖ ≤ (4 / 3) / W ^ 2 := by
    have := hEb'.trans (mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 1 / W ^ 2))
    calc ‖Jint - Jinf‖ ≤ (1 / W ^ 2) * (4 / 3) := this
      _ = (4 / 3) / W ^ 2 := by ring
  have hJlow' : (1 / 20 : ℝ) ≤ ‖Jinf‖ := by
    rw [hJinf, hrif, hsif]
    exact nbglw_J_inf_lower_formula_k7q2 hσc (t := u) hlo hhi
  have hW2 : (394384 : ℝ) ≤ W ^ 2 := by
    have h100 : (100 : ℝ) ≤ |δ| := hδ
    have hpi : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
    have hWlb : (628 : ℝ) ≤ W := by
      dsimp [W]
      nlinarith
    nlinarith
  have hFsub : gaussianMellin δ s - Complex.Gamma s *
      (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s) =
      (W : ℂ) ^ (-s) * r ^ s * (Jint - Jinf) := by
    rw [hF, hM]; ring
  have hMnorm : ‖Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)‖ =
      ‖(W : ℂ) ^ (-s) * r ^ s‖ * ‖Jinf‖ := by
    rw [hM, norm_mul]
  have hrel : ‖Jint - Jinf‖ ≤ (1 / 100) * ‖Jinf‖ := by
    have hdiv : (4 / 3 : ℝ) / W ^ 2 ≤ 1 / 2000 := by
      rw [div_le_iff₀ (pow_pos hWpos 2)]
      nlinarith
    have hlow2 : (1 / 100 : ℝ) * (1 / 20) ≤ (1 / 100) * ‖Jinf‖ :=
      mul_le_mul_of_nonneg_left hJlow' (by norm_num)
    linarith
  have hPnn : 0 ≤ ‖(W : ℂ) ^ (-s) * r ^ s‖ := norm_nonneg _
  change ‖gaussianMellin δ s - Complex.Gamma s *
      (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)‖ ≤
      (1 / 100) * ‖Complex.Gamma s *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)‖
  rw [hFsub, norm_mul, hMnorm]
  calc ‖(W : ℂ) ^ (-s) * r ^ s‖ * ‖Jint - Jinf‖
      ≤ ‖(W : ℂ) ^ (-s) * r ^ s‖ * ((1 / 100) * ‖Jinf‖) :=
        mul_le_mul_of_nonneg_left hrel hPnn
    _ = (1 / 100) * (‖(W : ℂ) ^ (-s) * r ^ s‖ * ‖Jinf‖) := by ring

/-- LEAF: ordinate regularity of the relative error of the main term, P0014 page 43 and the large
parameter asymptotics of the twisted Gaussian: for `|δ| ≥ 100` the quotient of F_delta by the
endpoint term `Γ(s) (-2 π i δ)^(-s)` is Lipschitz in the ordinate on the window with constant one
hundredth. The relative error is of order `|s|^2 / δ^2` and its ordinate derivative of order
`log |δ| / δ^2`; numerically at most 4.4e-6. HARD. -/
theorem negative_bottom_gaussian_lower_window_mid_low_large_delta_ratio_lipschitz (δ : ℝ)
    (hδ : 100 ≤ |δ|) {t₁ t₂ : ℝ}
    (h₁lo : -(23 / 16) ≤ t₁) (h₁hi : t₁ ≤ -(17 / 12))
    (h₂lo : -(23 / 16) ≤ t₂) (h₂hi : t₂ ≤ -(17 / 12)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) /
          (Complex.Gamma ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) *
            (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I))) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) /
          (Complex.Gamma ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) *
            (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)))‖ ≤
      (1 / 100) * |t₁ - t₂| := by
  have hδ1 : 1 ≤ |δ| := le_trans (by norm_num) hδ
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hδ; norm_num at hδ
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let r : ℂ := 1 + (σ : ℂ) * Complex.I
  let z : ℂ := 1 - (σ : ℂ) * Complex.I
  let s1 : ℂ := (1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I
  let s2 : ℂ := (1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I
  let Jint1 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ))) *
    Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let Jinf1 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ)))
  let Jint2 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ))) *
    Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let Jinf2 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ)))
  let E1 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ))) *
    (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)
  let E2 : ℂ := ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ))) *
    (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)
  have hσc : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hWpos : 0 < W := by
    dsimp [W]
    have : 0 < |δ| := abs_pos.mpr hδ0
    positivity
  have hσif : σ = (if 0 ≤ δ then 1 else -1) := rfl
  have hWif : W = 2 * Real.pi * |δ| := rfl
  have hrif : r = 1 + (σ : ℂ) * Complex.I := rfl
  have hzif : z = 1 - (σ : ℂ) * Complex.I := rfl
  have hs1if : s1 = (1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I := rfl
  have hs2if : s2 = (1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I := rfl
  have hJint1if : Jint1 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := rfl
  have hJinf1if : Jinf1 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ)))) := rfl
  have hJint2if : Jint2 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ))) *
      Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := rfl
  have hJinf2if : Jinf2 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ)))) := rfl
  have hE1if : E1 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s1 - 1) * Complex.exp (-(z * (v : ℂ))) *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)) := rfl
  have hE2if : E2 = (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s2 - 1) * Complex.exp (-(z * (v : ℂ))) *
      (Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)) - 1)) := rfl
  have hrat1 := nbglw_ratio_eq_k7q2 (δ := δ) hδ1 h₁lo (by linarith [h₁hi])
  dsimp only at hrat1
  rw [← hs1if, ← hzif, ← hJint1if, ← hJinf1if] at hrat1
  obtain ⟨hrat1, hJlow1⟩ := hrat1
  have hrat2 := nbglw_ratio_eq_k7q2 (δ := δ) hδ1 h₂lo (by linarith [h₂hi])
  dsimp only at hrat2
  rw [← hs2if, ← hzif, ← hJint2if, ← hJinf2if] at hrat2
  obtain ⟨hrat2, hJlow2⟩ := hrat2
  have hJne1 : Jinf1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hJlow1; norm_num at hJlow1
  have hJne2 : Jinf2 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hJlow2; norm_num at hJlow2
  have hEeq1 : Jint1 - Jinf1 = E1 := by
    rw [hJint1if, hJinf1if, hE1if, hzif, hs1if]
    exact nbglw_E_eq_J_sub_k7q2 hσc hWpos t₁
  have hEeq2 : Jint2 - Jinf2 = E2 := by
    rw [hJint2if, hJinf2if, hE2if, hzif, hs2if]
    exact nbglw_E_eq_J_sub_k7q2 hσc hWpos t₂
  have hElip : ‖E1 - E2‖ ≤ (6 / W ^ 2) * |t₁ - t₂| := by
    rw [hE1if, hE2if, hs1if, hs2if, hzif]
    exact nbglw_E_lipschitz_k7q2 hσc hWpos (t1 := t₁) (t2 := t₂)
  have hJlip : ‖Jinf1 - Jinf2‖ ≤ 6 * |t₁ - t₂| := by
    rw [hJinf1if, hJinf2if, hs1if, hs2if, hzif]
    exact nbglw_J_inf_lipschitz_k7q2 (σ := σ) (t1 := t₁) (t2 := t₂)
  have hKle : (3 / 4 : ℝ) * Real.sqrt Real.pi ≤ 4 / 3 := by
    have hpi : Real.pi < 256 / 81 := by linarith [Real.pi_lt_d2]
    have hsq1 : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 2 = 9 * Real.pi / 16 := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    have hsq2 : ((4 / 3 : ℝ)) ^ 2 = 16 / 9 := by norm_num
    have hnn : 0 ≤ (3 / 4 : ℝ) * Real.sqrt Real.pi := by positivity
    have hsqle : ((3 / 4 : ℝ) * Real.sqrt Real.pi) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
      rw [hsq1, hsq2]; nlinarith
    nlinarith
  have hE1b : ‖E1‖ ≤ (4 / 3) / W ^ 2 := by
    have h := nbglw_J_sub_J_inf_le_k7q2 (σ := σ) (W := W) hσc hWpos (s := s1) (by simp [s1])
    have h' : ‖Jint1 - Jinf1‖ ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
      rw [hJint1if, hJinf1if, hzif]
      exact h
    rw [hEeq1] at h'
    have h2 := h'.trans (mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 1 / W ^ 2))
    calc ‖E1‖ ≤ (1 / W ^ 2) * (4 / 3) := h2
      _ = (4 / 3) / W ^ 2 := by ring
  have hE2b : ‖E2‖ ≤ (4 / 3) / W ^ 2 := by
    have h := nbglw_J_sub_J_inf_le_k7q2 (σ := σ) (W := W) hσc hWpos (s := s2) (by simp [s2])
    have h' : ‖Jint2 - Jinf2‖ ≤ (1 / W ^ 2) * ((3 / 4) * Real.sqrt Real.pi) := by
      rw [hJint2if, hJinf2if, hzif]
      exact h
    rw [hEeq2] at h'
    have := h'.trans (mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 1 / W ^ 2))
    calc ‖E2‖ ≤ (1 / W ^ 2) * (4 / 3) := this
      _ = (4 / 3) / W ^ 2 := by ring
  have hrat1' : gaussianMellin δ s1 / (Complex.Gamma s1 *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s1)) = 1 + E1 / Jinf1 := by
    have hJint_eq : Jint1 = Jinf1 + E1 := by
      rw [← hEeq1]; ring
    rw [hrat1, hJint_eq, add_div, div_self hJne1]
  have hrat2' : gaussianMellin δ s2 / (Complex.Gamma s2 *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s2)) = 1 + E2 / Jinf2 := by
    have hJint_eq : Jint2 = Jinf2 + E2 := by
      rw [← hEeq2]; ring
    rw [hrat2, hJint_eq, add_div, div_self hJne2]
  have hW2 : (394384 : ℝ) ≤ W ^ 2 := by
    have h100 : (100 : ℝ) ≤ |δ| := hδ
    have hpi : (3.14 : ℝ) ≤ Real.pi := Real.pi_gt_d2.le
    have hWlb : (628 : ℝ) ≤ W := by
      dsimp [W]; nlinarith
    nlinarith
  change ‖gaussianMellin δ s1 / (Complex.Gamma s1 *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s1)) -
      gaussianMellin δ s2 / (Complex.Gamma s2 *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s2))‖ ≤
      (1 / 100) * |t₁ - t₂|
  rw [hrat1', hrat2']
  have hdiff_eq : (1 + E1 / Jinf1) - (1 + E2 / Jinf2) =
      (E1 - E2) / Jinf1 + E2 * (1 / Jinf1 - 1 / Jinf2) := by
    field_simp [hJne1, hJne2]
    ring
  rw [hdiff_eq]
  have hterm1 : ‖(E1 - E2) / Jinf1‖ ≤ (120 / W ^ 2) * |t₁ - t₂| := by
    rw [norm_div]
    have hden : ‖E1 - E2‖ / ‖Jinf1‖ ≤ ‖E1 - E2‖ / (1 / 20) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hJlow1
    have hinv : ‖E1 - E2‖ / (1 / 20) = 20 * ‖E1 - E2‖ := by ring
    have hstep : ‖E1 - E2‖ / ‖Jinf1‖ ≤ 20 * ((6 / W ^ 2) * |t₁ - t₂|) := by
      rw [hinv] at hden
      exact hden.trans (mul_le_mul_of_nonneg_left hElip (by norm_num))
    calc ‖E1 - E2‖ / ‖Jinf1‖ ≤ 20 * ((6 / W ^ 2) * |t₁ - t₂|) := hstep
      _ = (120 / W ^ 2) * |t₁ - t₂| := by ring
  have hterm2 : ‖E2 * (1 / Jinf1 - 1 / Jinf2)‖ ≤ (3200 / W ^ 2) * |t₁ - t₂| := by
    rw [norm_mul]
    have hvanish : 1 / Jinf1 - 1 / Jinf2 = (Jinf2 - Jinf1) / (Jinf1 * Jinf2) := by
      field_simp [hJne1, hJne2]
    have hvnorm : ‖1 / Jinf1 - 1 / Jinf2‖ ≤ 2400 * |t₁ - t₂| := by
      rw [hvanish, norm_div, norm_mul]
      have hnum : ‖Jinf2 - Jinf1‖ ≤ 6 * |t₁ - t₂| := by
        rw [norm_sub_rev]
        exact hJlip
      have hden : (1 / 20 : ℝ) * (1 / 20) ≤ ‖Jinf1‖ * ‖Jinf2‖ := by
        have hn1 := norm_nonneg Jinf1
        nlinarith
      have hstep1 : ‖Jinf2 - Jinf1‖ / (‖Jinf1‖ * ‖Jinf2‖) ≤
          (6 * |t₁ - t₂|) / (‖Jinf1‖ * ‖Jinf2‖) :=
        div_le_div_of_nonneg_right hnum (by linarith)
      have hstep2 : (6 * |t₁ - t₂|) / (‖Jinf1‖ * ‖Jinf2‖) ≤
          (6 * |t₁ - t₂|) / ((1 / 20 : ℝ) * (1 / 20)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (abs_nonneg _)) (by norm_num) hden
      calc ‖Jinf2 - Jinf1‖ / (‖Jinf1‖ * ‖Jinf2‖)
          ≤ (6 * |t₁ - t₂|) / ((1 / 20 : ℝ) * (1 / 20)) := hstep1.trans hstep2
        _ = 2400 * |t₁ - t₂| := by norm_num; ring
    have hprod : ‖E2‖ * ‖1 / Jinf1 - 1 / Jinf2‖ ≤
        ((4 / 3) / W ^ 2) * (2400 * |t₁ - t₂|) := by
      exact mul_le_mul hE2b hvnorm (norm_nonneg _) (div_nonneg (by norm_num) (sq_nonneg W))
    calc ‖E2‖ * ‖1 / Jinf1 - 1 / Jinf2‖
        ≤ ((4 / 3) / W ^ 2) * (2400 * |t₁ - t₂|) := hprod
      _ = (3200 / W ^ 2) * |t₁ - t₂| := by ring
  calc ‖(E1 - E2) / Jinf1 + E2 * (1 / Jinf1 - 1 / Jinf2)‖
      ≤ ‖(E1 - E2) / Jinf1‖ + ‖E2 * (1 / Jinf1 - 1 / Jinf2)‖ := norm_add_le _ _
    _ ≤ (120 / W ^ 2) * |t₁ - t₂| + (3200 / W ^ 2) * |t₁ - t₂| := add_le_add hterm1 hterm2
    _ = (3320 / W ^ 2) * |t₁ - t₂| := by ring
    _ ≤ (1 / 100) * |t₁ - t₂| := by
        have hcoef : (3320 : ℝ) / W ^ 2 ≤ 1 / 100 := by
          rw [div_le_iff₀ (pow_pos hWpos 2)]
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)

/-- LEAF: comparison of explicit main terms, P0014 page 43, by the reflection formula
`|Γ(1/2 + i t)|^2 = π / cosh (π t)` and `|(-2 π i δ)^(-s)| = (2 π |δ|)^(-1/2) e^(-π t sgn δ / 2)`:
the log of the norm of the main term has ordinate derivative `-(π/2) tanh (π t) - (π/2) sgn δ`, at
most π, and on the window the norm is at most 1.001 times its value at ordinate minus one. MEDIUM. -/
theorem negative_bottom_gaussian_lower_window_mid_low_main_term_norm_lipschitz (δ : ℝ)
    (hδ0 : δ ≠ 0) {t₁ t₂ : ℝ}
    (h₁lo : -(23 / 16) ≤ t₁) (h₁hi : t₁ ≤ -(17 / 12))
    (h₂lo : -(23 / 16) ≤ t₂) (h₂hi : t₂ ≤ -(17 / 12)) :
    |‖Complex.Gamma ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I))‖ -
        ‖Complex.Gamma ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I))‖| ≤
      4 * |t₁ - t₂| * ‖Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
          (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))‖ := by
  exact negative_bottom_gaussian_lower_window_mid_low_main_term_norm_lipschitz_split δ hδ0 h₁lo h₁hi h₂lo h₂hi

/-- Factorization through the quotient by an approximating term, valid also when the term is zero:
then the approximated value is zero too. Supporting algebra for the assembly below. -/
theorem nbglw_mid_low_factor {F M : ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ‖F - M‖ ≤ c * ‖M‖) :
    ‖F‖ = ‖M‖ * ‖F / M‖ ∧ ‖F / M‖ ≤ 1 + c := by
  by_cases hM : M = 0
  · subst hM
    have hF : F = 0 := by simpa using h
    subst hF
    simp only [norm_zero, zero_div, mul_zero, true_and]
    linarith
  · have hMp : 0 < ‖M‖ := norm_pos_iff.mpr hM
    refine ⟨?_, ?_⟩
    · rw [norm_div]; field_simp
    · rw [norm_div, div_le_iff₀ hMp]
      have := norm_le_norm_sub_add F M
      linarith

/-- The statement of `negative_bottom_gaussian_lower_window_mid_low_lipschitz`, assembled from the
bounded parameter Lipschitz leaf for `|δ| ≤ 100` and, for `|δ| > 100`, the factorization of F_delta
as main term times quotient, with the three large parameter leaves and the proved main term
comparison `s95_main_term_compare_gen`. -/
theorem negative_bottom_gaussian_lower_window_mid_low_lipschitz_split (δ : ℝ) {t₁ t₂ : ℝ}
    (h₁lo : -(23 / 16) ≤ t₁) (h₁hi : t₁ ≤ -(17 / 12))
    (h₂lo : -(23 / 16) ≤ t₂) (h₂hi : t₂ ≤ -(17 / 12)) :
    |‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)‖ -
        ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)‖| ≤
      24 * |t₁ - t₂| * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  rcases le_or_gt |δ| 100 with hs | hs
  · exact (abs_norm_sub_norm_le _ _).trans
      (negative_bottom_gaussian_lower_window_mid_low_lipschitz_small_delta δ hs h₁lo h₁hi h₂lo h₂hi)
  have hs' : 100 ≤ |δ| := le_of_lt hs
  have hδ0 : δ ≠ 0 := by
    intro h; rw [h, abs_zero] at hs; norm_num at hs
  have hm : (1 / 2 : ℂ) - Complex.I = (1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hm]
  have a1 := negative_bottom_gaussian_lower_window_mid_low_large_delta_main_term_approx δ hs'
    (u := t₁) h₁lo (by linarith)
  have a2 := negative_bottom_gaussian_lower_window_mid_low_large_delta_main_term_approx δ hs'
    (u := t₂) h₂lo (by linarith)
  have am := negative_bottom_gaussian_lower_window_mid_low_large_delta_main_term_approx δ hs'
    (u := -1) (by norm_num) le_rfl
  have hq := negative_bottom_gaussian_lower_window_mid_low_large_delta_ratio_lipschitz δ hs'
    h₁lo h₁hi h₂lo h₂hi
  have hM := negative_bottom_gaussian_lower_window_mid_low_main_term_norm_lipschitz δ hδ0
    h₁lo h₁hi h₂lo h₂hi
  have hc2 := s95_main_term_compare_gen δ 0 hδ0 (t := t₂) (by linarith) le_rfl (by norm_num)
    (by have := s95_exp_neg_one_small; norm_num; linarith)
  set F1 := gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I)
  set F2 := gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)
  set Fm := gaussianMellin δ ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I)
  set M1 := Complex.Gamma ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) *
    (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I))
  set M2 := Complex.Gamma ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) *
    (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I))
  set Mm := Complex.Gamma ((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) *
    (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I))
  obtain ⟨e1, b1⟩ := nbglw_mid_low_factor (by norm_num) a1
  obtain ⟨e2, _⟩ := nbglw_mid_low_factor (by norm_num) a2
  rw [e1, e2]
  have hD := abs_nonneg (t₁ - t₂)
  have nM1 := norm_nonneg M1
  have nM2 := norm_nonneg M2
  have nMm := norm_nonneg Mm
  have nq1 := norm_nonneg (F1 / M1)
  have hM2 : ‖M2‖ ≤ 2 * ‖Mm‖ := by linarith
  have hRm : ‖Mm‖ ≤ ‖Fm‖ + (1 / 100) * ‖Mm‖ := by
    have := norm_le_norm_sub_add Mm Fm
    rw [norm_sub_rev] at this; linarith
  have hqq : |‖F1 / M1‖ - ‖F2 / M2‖| ≤ (1 / 100) * |t₁ - t₂| :=
    (abs_norm_sub_norm_le _ _).trans hq
  have split : ‖M1‖ * ‖F1 / M1‖ - ‖M2‖ * ‖F2 / M2‖ =
      (‖M1‖ - ‖M2‖) * ‖F1 / M1‖ + ‖M2‖ * (‖F1 / M1‖ - ‖F2 / M2‖) := by ring
  rw [split]
  have s1 : |(‖M1‖ - ‖M2‖) * ‖F1 / M1‖| ≤ (4 * |t₁ - t₂| * ‖Mm‖) * (1 + 1 / 100) := by
    rw [abs_mul, abs_of_nonneg nq1]
    exact mul_le_mul hM b1 nq1 (by positivity)
  have s2 : |‖M2‖ * (‖F1 / M1‖ - ‖F2 / M2‖)| ≤ (2 * ‖Mm‖) * ((1 / 100) * |t₁ - t₂|) := by
    rw [abs_mul, abs_of_nonneg nM2]
    exact mul_le_mul hM2 hqq (abs_nonneg _) (by positivity)
  have hfin : (4 * |t₁ - t₂| * ‖Mm‖) * (1 + 1 / 100) + (2 * ‖Mm‖) * ((1 / 100) * |t₁ - t₂|) ≤
      24 * |t₁ - t₂| * ‖Fm‖ := by
    have hR : ‖Mm‖ * (99 / 100) ≤ ‖Fm‖ := by linarith
    have := mul_le_mul_of_nonneg_left hR hD
    nlinarith
  exact (abs_add_le _ _).trans (by linarith)

end LeanLab.HelfgottMajor.Decomp431a
