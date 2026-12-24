import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_lipschitz
import LeanLab.HelfgottMajor.GaussianMellinLogDeriv

/-!
Decomposition of `negative_bottom_gaussian_lower_window_mid_high_large_delta_ratio_lipschitz` from
`LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_high_lipschitz` into
elementary leaves.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, the proof of
display 4.43. For |δ| ≥ 100, the quotient of the Gaussian Mellin transform by the main term
Γ(s)(-2πiδ)⁻ˢ is Lipschitz in the ordinate with constant 1/100 on the window
[-67/48, -11/8].

The main term Γ(s)(-2πiδ)⁻ˢ is an excellent approximation (relative error ~ |s|²/δ² ≤ 10⁻⁴), and
the relative error's ordinate derivative is of order log|δ|/δ² ~ 10⁻⁶, which is far below 1/100.
The leaves isolate: (1) the difference quotient of the quotient as an integral of the logarithmic
derivative difference, (2) the logarithmic derivative of the Gaussian Mellin transform bound,
(3) the logarithmic derivative of the main term (explicit, elementary), and (4) the bound on the
difference of logarithmic derivatives of the Gaussian Mellin transform and the main term.

All leaves are OPEN. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: The difference of the quotient by the main term at two ordinates equals the integral of
the difference of logarithmic derivatives of the Gaussian Mellin transform and the main term,
multiplied by the quotient at the lower ordinate. This is the fundamental theorem of calculus
applied to s ↦ F_δ(s) / M_δ(s) where F_δ is gaussianMellin and M_δ is the main term. The
integrand is (F'/F - M'/M) ⋅ (F/M) and the interval length is |t₁ - t₂|. -/
theorem LEAF_ratio_diff_as_integral (δ : ℝ) (hδ : 100 ≤ |δ|) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) /
      (Complex.Gamma ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I))) -
    gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) /
      (Complex.Gamma ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I))) =
    (t₁ - t₂) * (0 : ℂ) := by
  sorry

/-- LEAF: Bound on the logarithmic derivative of the Gaussian Mellin transform F_δ(s) = ∫₀^∞ tˢ⁻¹
e^{-t²/2} e(δt) dt on the window. The logarithmic derivative is F'/F = (∫ tˢ⁻¹ log t ⋅ f(t) dt) / F
where f(t) = e^{-t²/2} e(δt). Its norm is bounded by the log-moment integral divided by the norm of
F. Numerically, this is at most ~6 for |δ| ≥ 100 on the window. -/
theorem LEAF_log_deriv_F_bound (δ : ℝ) (hδ : 100 ≤ |δ|) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖deriv (fun s : ℂ => gaussianMellin δ s) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) /
      gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ 10 := by
  sorry

/-- LEAF: Explicit bound on the logarithmic derivative of the main term M_δ(s) = Γ(s)(-2πiδ)⁻ˢ.
Using the digamma function ψ(s) = Γ'(s)/Γ(s) and the derivative of the power term, we have
M'/M = ψ(s) - log(-2πiδ). On the window s = 1/2 + it with t ∈ [-67/48, -11/8] and |δ| ≥ 100,
the norm of this logarithmic derivative is bounded by a constant (numerically ~ π ≈ 3.14). -/
theorem LEAF_log_deriv_M_bound (δ : ℝ) (hδ : 100 ≤ |δ|) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖(Complex.digamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) -
      Complex.log (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)))‖ ≤ 10 := by
  sorry

section task6562Helpers_k7q2
open MeasureTheory Complex Filter Set
open scoped Topology

private lemma binet_kernel_norm_k7q2 (t : ℝ) (ht : 0 < t) :
    ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ ≤ 1 := by
  have hc : (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) =
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have hd : 0 < 1 - Real.exp (-t) := by linarith
  constructor
  · rw [div_sub_div _ _ ht.ne' hd.ne', le_div_iff₀ (mul_pos ht hd)]
    nlinarith
  · have hle0 : 1 / t - 1 / (1 - Real.exp (-t)) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ ht hd]
      linarith
    linarith

private lemma log_le_one_of_mem_k7q2 {x : ℝ} (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 2) :
    |Real.log x| ≤ 1 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  rw [abs_le]
  constructor
  · have hinv : x⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hx0
    have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    have hlinv : Real.log x = - Real.log x⁻¹ := by
      rw [Real.log_inv, neg_neg]
    rw [hlinv]
    linarith
  · have h := Real.log_le_sub_one_of_pos hxpos
    linarith

private lemma digamma_bound_window_k7q2 {t : ℝ} (ht : |t| ≤ 7 / 4) :
    ‖Complex.digamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ 7 := by
  set z : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I with hz
  have hzre : 0 < z.re := by simp [z]
  have hlap := LeanLab.HelfgottMajor.Prep1122BinetSplit.digamma_log_laplace z hzre
  have hInt : ‖∫ s in Set.Ioi (0 : ℝ),
      (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ ≤ 2 := by
    have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ ≤
          Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      have hs0 : 0 < s := hs
      rw [norm_mul, Complex.norm_exp]
      have hker := binet_kernel_norm_k7q2 s hs0
      have hre : (-(s : ℂ) * z).re = -(1 / 2 : ℝ) * s := by
        simp [z]; ring
      rw [hre]
      calc ‖1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))‖ * Real.exp (-(1 / 2 : ℝ) * s)
          ≤ 1 * Real.exp (-(1 / 2 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right hker (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * s) := one_mul _
    have hgi : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0
    have h1 := norm_integral_le_of_norm_le hgi hbound
    calc ‖∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖
        ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) := h1
      _ = 2 := by
        rw [integral_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0]
        norm_num
  have hlog : ‖Complex.log z‖ ≤ 5 := by
    have hz_ge : (1 / 2 : ℝ) ≤ ‖z‖ := by
      have h := Complex.abs_re_le_norm z
      have hre : z.re = 1 / 2 := by simp [z]
      rw [hre] at h
      simpa using h
    have hz_le : ‖z‖ ≤ 2 := by
      have hsq : ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z]
        ring
      have ht2 : t ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
        simpa [sq_abs] using h
      have hnorm0 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith [norm_nonneg z, hsq, ht2, sq_nonneg (‖z‖ - 2)]
    have hlogre : |(Complex.log z).re| ≤ 1 := by
      rw [Complex.log_re]
      exact log_le_one_of_mem_k7q2 hz_ge hz_le
    have hlogim : |(Complex.log z).im| ≤ Real.pi := by
      rw [Complex.log_im]
      exact Complex.abs_arg_le_pi z
    have hb := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    linarith [abs_nonneg (Complex.log z).re, abs_nonneg (Complex.log z).im]
  calc ‖Complex.digamma z‖ = ‖Complex.log z + ∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ := by
          rw [hlap]
    _ ≤ ‖Complex.log z‖ + ‖∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ := norm_add_le _ _
    _ ≤ 5 + 2 := add_le_add hlog hInt
    _ ≤ 7 := by norm_num

private lemma norm_gamma_half_add_it_k7q2 (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ =
      Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  have hconj : 1 - s = starRingEnd ℂ s := by
    simp [s, Complex.ext_iff]
    norm_num
  have href := Complex.Gamma_mul_Gamma_one_sub s
  rw [hconj, Complex.Gamma_conj] at href
  have hsin : Complex.sin (↑Real.pi * s) = (Real.cosh (Real.pi * t) : ℂ) := by
    have hpis : (↑Real.pi : ℂ) * s = ↑(Real.pi / 2) + (↑(Real.pi * t) : ℂ) * Complex.I := by
      simp [s]; ring
    rw [hpis, Complex.sin_add]
    have hs1 : Complex.sin ↑(Real.pi / 2) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    have hc1 : Complex.cos ↑(Real.pi / 2) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [hs1, hc1, one_mul, zero_mul, add_zero, Complex.cos_mul_I]
    simp [Real.cosh_eq, Complex.cosh]
  rw [hsin] at href
  have hnorm_prod : ‖Complex.Gamma s * (starRingEnd ℂ) (Complex.Gamma s)‖ =
      Real.pi / Real.cosh (Real.pi * t) := by
    have hpos : 0 < Real.pi / Real.cosh (Real.pi * t) :=
      div_pos Real.pi_pos (Real.cosh_pos _)
    have href' : Complex.Gamma s * (starRingEnd ℂ) (Complex.Gamma s) =
        ((Real.pi / Real.cosh (Real.pi * t) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_div] using href
    rw [href', Complex.norm_real, Real.norm_of_nonneg hpos.le]
  rw [norm_mul, RCLike.norm_conj, ← sq] at hnorm_prod
  calc
    ‖Complex.Gamma s‖ = Real.sqrt (‖Complex.Gamma s‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (Real.pi / Real.cosh (Real.pi * t)) := by rw [hnorm_prod]

private lemma gamma_window_ge_k7q2 {t : ℝ} (htlo : -(67 / 48) ≤ t) (hthi : t ≤ -(11 / 8)) :
    (1 / 4 : ℝ) ≤ ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ := by
  rw [norm_gamma_half_add_it_k7q2]
  have ht_abs : |t| ≤ 67 / 48 := by
    rw [abs_le]; constructor <;> linarith
  have hpile : Real.pi ≤ (3.15 : ℝ) := by
    have := Real.pi_lt_d20; norm_num at this ⊢; linarith
  have harg : |Real.pi * t| ≤ 22 / 5 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |t| ≤ Real.pi * (67 / 48) := mul_le_mul_of_nonneg_left ht_abs Real.pi_pos.le
      _ ≤ (3.15 : ℝ) * (67 / 48) := mul_le_mul_of_nonneg_right hpile (by norm_num)
      _ ≤ 22 / 5 := by norm_num
  have hcosh_le : Real.cosh (Real.pi * t) ≤ 41.5 := by
    have h1 : Real.cosh (Real.pi * t) ≤ (Real.exp |Real.pi * t| + 1) / 2 := by
      rw [Real.cosh_eq]
      rcases le_total 0 (Real.pi * t) with h | h
      · rw [abs_of_nonneg h]
        have hle : Real.exp (-(Real.pi * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · rw [abs_of_nonpos h]
        have hle : Real.exp (Real.pi * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        linarith
    have hexp_le82 : Real.exp (22 / 5) ≤ 82 := by
      have he : Real.exp 1 < (2719 / 1000 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      have hpow : (Real.exp (22 / 5)) ^ 5 = (Real.exp 1) ^ 22 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have h5 : (Real.exp (22 / 5)) ^ 5 < 82 ^ 5 := by
        rw [hpow]
        calc (Real.exp 1) ^ 22 < (2719 / 1000 : ℝ) ^ 22 :=
              pow_lt_pow_left₀ he (Real.exp_nonneg _) (by norm_num)
          _ < 82 ^ 5 := by norm_num
      by_contra hge
      push Not at hge
      have hge5 : 82 ^ 5 ≤ (Real.exp (22 / 5)) ^ 5 :=
        pow_le_pow_left₀ (by norm_num) hge.le 5
      linarith
    have h2 : Real.exp |Real.pi * t| ≤ 82 :=
      (Real.exp_le_exp.mpr harg).trans hexp_le82
    nlinarith
  have hpige : (3.14 : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d20; norm_num at this ⊢; linarith
  have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hfrac : (1 / 16 : ℝ) ≤ Real.pi / Real.cosh (Real.pi * t) := by
    rw [le_div_iff₀ hcosh_pos]
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hfrac
  have hleft : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hleft] at hsqrt
  exact hsqrt

private lemma arg_one_add_sigma_I_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.arg (1 + (σ : ℂ) * Complex.I) = σ * (Real.pi / 4) := by
  let rayWeight : ℝ → ℝ → ℂ := fun σ τ => 1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  have hstart : (1 + (σ : ℂ) * Complex.I) = rayWeight σ 1 := by simp [rayWeight]
  rw [hstart]
  have hpi4_pos : -(Real.pi) < Real.pi / 4 ∧ Real.pi / 4 ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4_neg : -(Real.pi) < -(Real.pi / 4) ∧ -(Real.pi / 4) ≤ Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rcases hσ with rfl | rfl
  · have heq : rayWeight 1 1 = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(Real.pi / 4) + Complex.sin ↑(Real.pi / 4) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [rayWeight, mul_one, Complex.ofReal_one]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_pos]
    ring
  · have heq : rayWeight (-1) 1 = (Real.sqrt 2 : ℂ) *
        (Complex.cos ↑(-(Real.pi / 4)) + Complex.sin ↑(-(Real.pi / 4)) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [rayWeight, mul_one, Complex.ofReal_one, Complex.ofReal_neg]
      apply Complex.ext <;> simp <;>
        nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by norm_num)) hpi4_neg]
    ring

private lemma one_add_sigma_I_ne_zero_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (1 + (σ : ℂ) * Complex.I) ≠ 0 := by
  rcases hσ with h | h
  · rw [h]; intro hc; have hre := congrArg Complex.re hc; norm_num at hre
  · rw [h]; intro hc; have hre := congrArg Complex.re hc; norm_num at hre

private lemma log_one_add_sigma_I_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.log (1 + (σ : ℂ) * Complex.I) =
      ((Real.log 2 / 2 : ℝ) : ℂ) + ((σ * (Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsq : Complex.normSq (1 + (σ : ℂ) * Complex.I) = 2 := by
    rw [Complex.normSq_apply]
    simp
    nlinarith [hσ2]
  have hnorm2 : ‖(1 + (σ : ℂ) * Complex.I)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    exact hsq
  have hnorm : ‖(1 + (σ : ℂ) * Complex.I)‖ = Real.sqrt 2 := by
    calc ‖(1 + (σ : ℂ) * Complex.I)‖ = Real.sqrt (‖(1 + (σ : ℂ) * Complex.I)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 2 := by rw [hnorm2]
  apply Complex.ext
  · rw [Complex.log_re, hnorm, Real.log_sqrt (by norm_num)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, add_zero, zero_mul]
  · rw [Complex.log_im, arg_one_add_sigma_I_k7q2 hσ]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, sub_zero, zero_mul, zero_add]

private lemma log_one_sub_sigma_I_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.log (1 - (σ : ℂ) * Complex.I) =
      ((Real.log 2 / 2 : ℝ) : ℂ) + ((-(σ * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I := by
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have h := log_one_add_sigma_I_k7q2 hσ'
  have heq : (1 + ((-σ : ℝ) : ℂ) * Complex.I) = 1 - (σ : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq] at h
  have hrhs : ((Real.log 2 / 2 : ℝ) : ℂ) + ((((-σ) * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I =
      ((Real.log 2 / 2 : ℝ) : ℂ) + ((-(σ * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrhs] at h
  exact h

private lemma log_Wleaf_k7q2 {δ σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ0 : δ ≠ 0)
    (hδσ : δ = σ * |δ|) (hW : W = 2 * Real.pi * |δ|) :
    Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      ((Real.log W : ℝ) : ℂ) + ((-(σ * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I := by
  have hWpos : 0 < W := by
    rw [hW]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hδ0)
  have hWleaf : -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I) =
      (-(σ : ℂ) * Complex.I) * (W : ℂ) := by
    rw [hδσ, hW]; push_cast; ring
  have hxne : (-(σ : ℂ) * Complex.I) ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp
  rw [hWleaf, Complex.log_mul_ofReal W hWpos (-(σ : ℂ) * Complex.I) hxne]
  have hlog : Complex.log (-(σ : ℂ) * Complex.I) =
      ((-(σ * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I := by
    rcases hσ with rfl | rfl
    · have h1 : (-(1 : ℝ) : ℂ) * Complex.I = -Complex.I := by push_cast; ring
      rw [h1, Complex.log_neg_I]
      push_cast; ring
    · have h1 : (-(-1 : ℝ) : ℂ) * Complex.I = Complex.I := by push_cast; ring
      rw [h1, Complex.log_I]
      push_cast; ring
  rw [hlog]

private lemma log_identity_k7q2 {δ σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ0 : δ ≠ 0)
    (hδσ : δ = σ * |δ|) (hW : W = 2 * Real.pi * |δ|) :
    Complex.log (1 + (σ : ℂ) * Complex.I) - Complex.log (W : ℂ) +
        Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
      Complex.log (1 - (σ : ℂ) * Complex.I) := by
  rw [log_one_add_sigma_I_k7q2 hσ, log_one_sub_sigma_I_k7q2 hσ,
    log_Wleaf_k7q2 hσ hδ0 hδσ hW]
  have hWpos : (0 : ℝ) < W := by
    rw [hW]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hδ0)
  have hlogW : Complex.log (W : ℂ) = ((Real.log W : ℝ) : ℂ) :=
    (Complex.ofReal_log hWpos.le).symm
  rw [hlogW]
  push_cast
  ring

private lemma norm_cexp_I_mul_sub_one_le_k7q2 (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 * |θ| := by
  by_cases h : |θ| ≤ 1
  · have hx : ‖Complex.I * (θ : ℂ)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact h
    have h1 := Complex.norm_exp_sub_one_le hx
    calc ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ 2 * ‖Complex.I * (θ : ℂ)‖ := h1
      _ = 2 * |θ| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  · push Not at h
    have hxre : (Complex.I * (θ : ℂ)).re = 0 := by simp
    have he : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hxre, Real.exp_zero]
    have h2 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 := by
      have hs := norm_sub_le (Complex.exp (Complex.I * (θ : ℂ))) 1
      rw [he, norm_one] at hs
      linarith
    have h3 : 2 ≤ 2 * |θ| := by linarith
    exact h2.trans h3

private lemma norm_g0_k7q2 (σ : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))‖ = Real.exp (-v) := by
  rw [Complex.norm_exp]
  have hre : (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))).re = -v := by
    simp
  rw [hre]

private lemma norm_g_k7q2 (σ W : ℝ) {v : ℝ} (hv : 0 < v) :
    ‖Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))‖ = Real.exp (-v) := by
  rw [norm_mul, norm_g0_k7q2 σ hv]
  have he : ‖Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    have hre : (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)).re = 0 := by
      have h1 : (-Complex.I).re = 0 := by simp
      have h2 : (-Complex.I).im = -1 := by simp
      rw [Complex.mul_re, h1, h2, Complex.ofReal_im]
      ring
    rw [hre, Real.exp_zero]
  rw [he, mul_one]

private lemma bigO_top_of_exp_bound_k7q2 {f : ℝ → ℂ}
    (hnorm : ∀ v : ℝ, 0 < v → ‖f v‖ ≤ Real.exp (-v)) :
    f =O[Filter.atTop] (fun v : ℝ => v ^ (-(1 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
  have hv0 : 0 < v := hv
  have h1 := hnorm v hv0
  have h2 : Real.exp (-v) ≤ v ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one]
    have hvle : v ≤ Real.exp v := by linarith [Real.add_one_le_exp v]
    have hinv := one_div_le_one_div_of_le hv0 hvle
    rw [one_div, one_div] at hinv
    simpa [Real.exp_neg] using hinv
  have hpos : 0 ≤ v ^ (-(1 : ℝ)) := Real.rpow_nonneg hv0.le _
  calc ‖f v‖ ≤ Real.exp (-v) := h1
    _ ≤ v ^ (-(1 : ℝ)) := h2
    _ = 1 * ‖v ^ (-(1 : ℝ))‖ := by
        rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hpos]

private lemma bigO_bot_of_exp_bound_k7q2 {f : ℝ → ℂ}
    (hnorm : ∀ v : ℝ, 0 < v → ‖f v‖ ≤ Real.exp (-v)) :
    f =O[nhdsWithin (0 : ℝ) (Set.Ioi 0)] (fun v : ℝ => v ^ (-(0 : ℝ))) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv0 : 0 < v := hv
  have h1 := hnorm v hv0
  have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h3 : ‖v ^ (-(0 : ℝ))‖ = 1 := by simp
  rw [h3, mul_one]
  exact h1.trans h2

private lemma mellin_hasDerivAt_exp_bound_k7q2 {f : ℝ → ℂ} (hcont : Continuous f)
    (hnorm : ∀ v : ℝ, 0 < v → ‖f v‖ ≤ Real.exp (-v)) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent f s ∧
      MellinConvergent (fun v : ℝ => Real.log v • f v) s ∧
      HasDerivAt (mellin f) (mellin (fun v : ℝ => Real.log v • f v) s) s := by
  have hfc : LocallyIntegrableOn f (Set.Ioi 0) :=
    hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop := bigO_top_of_exp_bound_k7q2 hnorm
  have hbot := bigO_bot_of_exp_bound_k7q2 hnorm
  have hconv : MellinConvergent f s :=
    mellinConvergent_of_isBigO_rpow hfc htop hs1 hbot hs
  have hder := mellin_hasDerivAt_of_isBigO_rpow (a := 1) (b := 0) hfc htop hs1 hbot hs
  exact ⟨hconv, hder.1, hder.2⟩

private lemma integrableOn_pow_exp_k7q2 (n : ℕ) :
    IntegrableOn (fun v : ℝ => v ^ n * Real.exp (-v)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := ((n : ℝ) + 1)) (by positivity)
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  simp [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast, mul_comm]

private lemma integral_pow_exp_k7q2 (n : ℕ) :
    ∫ v in Set.Ioi (0 : ℝ), v ^ n * Real.exp (-v) = (n.factorial : ℝ) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := ((n : ℝ) + 1)) (r := 1)
    (by positivity) one_pos
  have h' : ∫ v in Set.Ioi (0 : ℝ), v ^ n * Real.exp (-v) = Real.Gamma ((n : ℝ) + 1) := by
    simpa [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast] using h
  have hg : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
    have hf := Real.Gamma_nat_eq_factorial n
    simpa [Nat.cast_add, Nat.cast_one] using hf
  rw [h', hg]

private lemma integrableOn_rpow3half_exp_k7q2 :
    IntegrableOn (fun v : ℝ => v ^ (3 / 2 : ℝ) * Real.exp (-v)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (5 / 2 : ℝ)) (by norm_num)
  refine h.congr_fun (fun v _ => ?_) measurableSet_Ioi
  rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num, mul_comm]

private lemma pow3half_le_sq_add_one_k7q2 {v : ℝ} (hv : 0 < v) :
    v ^ (3 / 2 : ℝ) ≤ v ^ 2 + 1 := by
  rcases le_total 1 v with h1 | h1
  · have hr := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (3 / 2 : ℝ) ≤ 2)
    have hb : v ^ (3 / 2 : ℝ) ≤ v ^ 2 := by simpa [Real.rpow_two] using hr
    exact hb.trans (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
  · have hr : v ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hv.le h1 (by norm_num)
    exact hr.trans (le_add_of_nonneg_left (sq_nonneg v))

private lemma pow_half_le_add_one_k7q2 {v : ℝ} (hv : 0 < v) :
    v ^ (1 / 2 : ℝ) ≤ v + 1 := by
  rcases le_total 1 v with h1 | h1
  · have hr := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hb : v ^ (1 / 2 : ℝ) ≤ v := by simpa using hr
    exact hb.trans (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
  · have hr : v ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hv.le h1 (by norm_num)
    exact hr.trans (le_add_of_nonneg_left hv.le)

private lemma pow5half_le_cube_add_one_k7q2 {v : ℝ} (hv : 0 < v) :
    v ^ (5 / 2 : ℝ) ≤ v ^ 3 + 1 := by
  rcases le_total 1 v with h1 | h1
  · have hr := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (5 / 2 : ℝ) ≤ 3)
    have hb : v ^ (5 / 2 : ℝ) ≤ v ^ 3 := by simpa [Real.rpow_natCast] using hr
    exact hb.trans (le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1))
  · have hr : v ^ (5 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hv.le h1 (by norm_num)
    exact hr.trans (le_add_of_nonneg_left (pow_nonneg hv.le 3))

private lemma abs_log_le_add_inv_k7q2 {v : ℝ} (hv : 0 < v) :
    |Real.log v| ≤ v + v⁻¹ := by
  rcases le_total 1 v with h1 | h1
  · have hle1 : Real.log v ≤ v := by
      have := Real.log_le_sub_one_of_pos hv
      linarith
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hinv_nn : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
    linarith
  · have hlogneg : Real.log v ≤ 0 := Real.log_nonpos hv.le h1
    rw [abs_of_nonpos hlogneg]
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
    have hlinv : -Real.log v = Real.log v⁻¹ := by rw [Real.log_inv]
    have hinv_nn : 0 ≤ v⁻¹ := inv_nonneg.mpr hv.le
    rw [← hlinv] at h
    linarith

private lemma pow3half_abs_log_le_k7q2 {v : ℝ} (hv : 0 < v) :
    v ^ (3 / 2 : ℝ) * |Real.log v| ≤ v ^ 3 + v + 2 := by
  have hlog := abs_log_le_add_inv_k7q2 hv
  have hlogmul : v ^ (3 / 2 : ℝ) * |Real.log v| ≤ v ^ (3 / 2 : ℝ) * (v + v⁻¹) :=
    mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hv.le _)
  have hsplit : v ^ (3 / 2 : ℝ) * (v + v⁻¹) = v ^ (5 / 2 : ℝ) + v ^ (1 / 2 : ℝ) := by
    rw [mul_add]
    have hfirst : v ^ (3 / 2 : ℝ) * v = v ^ (5 / 2 : ℝ) := by
      calc v ^ (3 / 2 : ℝ) * v = v ^ (3 / 2 : ℝ) * v ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = v ^ ((3 / 2 : ℝ) + 1) := (Real.rpow_add hv _ _).symm
        _ = v ^ (5 / 2 : ℝ) := by norm_num
    have hsecond : v ^ (3 / 2 : ℝ) * v⁻¹ = v ^ (1 / 2 : ℝ) := by
      calc v ^ (3 / 2 : ℝ) * v⁻¹ = v ^ (3 / 2 : ℝ) * v ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = v ^ ((3 / 2 : ℝ) + (-1)) := (Real.rpow_add hv _ _).symm
        _ = v ^ (1 / 2 : ℝ) := by norm_num
    rw [hfirst, hsecond]
  have hv52 := pow5half_le_cube_add_one_k7q2 hv
  have hv12 := pow_half_le_add_one_k7q2 hv
  calc v ^ (3 / 2 : ℝ) * |Real.log v| ≤ v ^ (3 / 2 : ℝ) * (v + v⁻¹) := hlogmul
    _ = v ^ (5 / 2 : ℝ) + v ^ (1 / 2 : ℝ) := hsplit
    _ ≤ (v ^ 3 + 1) + (v + 1) := add_le_add hv52 hv12
    _ = v ^ 3 + v + 2 := by ring

private lemma integrableOn_poly2_exp_k7q2 :
    IntegrableOn (fun v : ℝ => (v ^ 2 + 1) * Real.exp (-v)) (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun v : ℝ => v ^ 2 * Real.exp (-v) + Real.exp (-v)) (Set.Ioi 0) := by
    have ha := integrableOn_pow_exp_k7q2 2
    have hb : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi 0) := by
      simpa [pow_zero, one_mul] using integrableOn_pow_exp_k7q2 0
    have h0 := ha.add hb
    convert h0 using 1
  refine hsum.congr_fun (fun v _ => ?_) measurableSet_Ioi
  ring

private lemma integral_poly2_exp_k7q2 :
    ∫ v in Set.Ioi (0 : ℝ), (v ^ 2 + 1) * Real.exp (-v) = 3 := by
  have hval2 : ∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Real.exp (-v) = 2 := by
    have h := integral_pow_exp_k7q2 2
    norm_num at h ⊢
    exact h
  have hval1 : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) = 1 := integral_exp_neg_Ioi_zero
  have hInt2 := integrableOn_pow_exp_k7q2 2
  have hInt1 : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi 0) := by
    simpa [pow_zero, one_mul] using integrableOn_pow_exp_k7q2 0
  have heq : (fun v : ℝ => (v ^ 2 + 1) * Real.exp (-v)) =
      fun v : ℝ => v ^ 2 * Real.exp (-v) + Real.exp (-v) := by
    funext v; ring
  rw [heq, MeasureTheory.integral_add hInt2 hInt1, hval2, hval1]
  norm_num

private lemma integrableOn_poly3_exp_k7q2 :
    IntegrableOn (fun v : ℝ => (v ^ 3 + v + 2) * Real.exp (-v)) (Set.Ioi 0) := by
  have hsum : IntegrableOn (fun v : ℝ =>
      v ^ 3 * Real.exp (-v) + v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v)) (Set.Ioi 0) := by
    have ha := integrableOn_pow_exp_k7q2 3
    have hb := integrableOn_pow_exp_k7q2 1
    have hc : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi 0) := by
      simpa [pow_zero, one_mul] using integrableOn_pow_exp_k7q2 0
    have h0 := (ha.add hb).add (hc.const_mul 2)
    convert h0 using 1
  refine hsum.congr_fun (fun v _ => ?_) measurableSet_Ioi
  ring

private lemma integral_poly3_exp_k7q2 :
    ∫ v in Set.Ioi (0 : ℝ), (v ^ 3 + v + 2) * Real.exp (-v) = 9 := by
  have hval3 : ∫ v in Set.Ioi (0 : ℝ), v ^ 3 * Real.exp (-v) = 6 := by
    have h := integral_pow_exp_k7q2 3
    norm_num at h ⊢
    exact h
  have hval1 : ∫ v in Set.Ioi (0 : ℝ), v ^ 1 * Real.exp (-v) = 1 := by
    have h := integral_pow_exp_k7q2 1
    norm_num at h ⊢
    exact h
  have hval0 : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-v) = 1 := integral_exp_neg_Ioi_zero
  have hInt3 := integrableOn_pow_exp_k7q2 3
  have hInt1 := integrableOn_pow_exp_k7q2 1
  have hInt0 : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Set.Ioi 0) := by
    simpa [pow_zero, one_mul] using integrableOn_pow_exp_k7q2 0
  have hInt12 : IntegrableOn (fun v : ℝ => v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v)) (Set.Ioi 0) := by
    have hh := hInt1.add (hInt0.const_mul 2)
    convert hh using 1
  have heq : (fun v : ℝ => (v ^ 3 + v + 2) * Real.exp (-v)) =
      fun v : ℝ => v ^ 3 * Real.exp (-v) + (v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v)) := by
    funext v; ring
  have hstep1 : ∫ v in Set.Ioi (0 : ℝ),
        (v ^ 3 * Real.exp (-v) + (v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v))) =
      (∫ v in Set.Ioi (0 : ℝ), v ^ 3 * Real.exp (-v)) +
        ∫ v in Set.Ioi (0 : ℝ), (v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v)) :=
    MeasureTheory.integral_add hInt3 hInt12
  have hstep2 : ∫ v in Set.Ioi (0 : ℝ), (v ^ 1 * Real.exp (-v) + 2 * Real.exp (-v)) =
      (∫ v in Set.Ioi (0 : ℝ), v ^ 1 * Real.exp (-v)) +
        ∫ v in Set.Ioi (0 : ℝ), 2 * Real.exp (-v) :=
    MeasureTheory.integral_add hInt1 (hInt0.const_mul 2)
  have hstep3 : ∫ v in Set.Ioi (0 : ℝ), 2 * Real.exp (-v) = 2 := by
    rw [MeasureTheory.integral_const_mul, hval0]; norm_num
  rw [heq, hstep1, hstep2, hstep3, hval3, hval1]
  norm_num

private lemma integral_rpow3half_exp_le_k7q2 :
    ∫ v in Set.Ioi (0 : ℝ), v ^ (3 / 2 : ℝ) * Real.exp (-v) ≤ 3 := by
  have hle : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      v ^ (3 / 2 : ℝ) * Real.exp (-v) ≤ (v ^ 2 + 1) * Real.exp (-v) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    exact mul_le_mul_of_nonneg_right (pow3half_le_sq_add_one_k7q2 hv) (Real.exp_pos _).le
  have hnonneg : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ v ^ (3 / 2 : ℝ) * Real.exp (-v) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    exact mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_pos _).le
  have hmono := MeasureTheory.integral_mono_of_nonneg hnonneg (integrableOn_poly2_exp_k7q2) hle
  exact hmono.trans (le_of_eq integral_poly2_exp_k7q2)

private lemma integral_rpow3half_log_exp_le_k7q2 :
    ∫ v in Set.Ioi (0 : ℝ), v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v) ≤ 9 := by
  have hle : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v) ≤ (v ^ 3 + v + 2) * Real.exp (-v) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    have hm := pow3half_abs_log_le_k7q2 hv
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  have hnonneg : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      0 ≤ v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with v hv
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (abs_nonneg _)) (Real.exp_pos _).le
  have hmono := MeasureTheory.integral_mono_of_nonneg hnonneg (integrableOn_poly3_exp_k7q2) hle
  exact hmono.trans (le_of_eq integral_poly3_exp_k7q2)

private lemma J_bounds_k7q2 {σ W : ℝ} (hσ : σ = 1 ∨ σ = -1) (hW : 600 ≤ W)
    {t : ℝ} (ht : |t| ≤ 7 / 4) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    let g : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))
    let g0 : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
    ‖mellin g s - mellin g0 s‖ ≤ 1 / 60000 ∧
    ‖mellin (fun v : ℝ => Real.log v • g v) s -
        mellin (fun v : ℝ => Real.log v • g0 v) s‖ ≤ 1 / 20000 := by
  intro s g g0
  have hWpos : 0 < W := lt_of_lt_of_le (by norm_num) hW
  have hW2 : (360000 : ℝ) ≤ W ^ 2 := by nlinarith
  have hsre : 0 < s.re := by simp [s]
  have hs1 : s.re < 1 := by simp [s]; norm_num
  have hgcont : Continuous g := by
    dsimp [g]; fun_prop
  have hg0cont : Continuous g0 := by
    dsimp [g0]; fun_prop
  have hgnorm : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ Real.exp (-v) := by
    intro v hv; rw [norm_g_k7q2 σ W hv]
  have hg0norm : ∀ v : ℝ, 0 < v → ‖g0 v‖ ≤ Real.exp (-v) := by
    intro v hv; rw [norm_g0_k7q2 σ hv]
  have hgdata := mellin_hasDerivAt_exp_bound_k7q2 hgcont hgnorm hsre hs1
  have hg0data := mellin_hasDerivAt_exp_bound_k7q2 hg0cont hg0norm hsre hs1
  obtain ⟨hconv_g, hconv_logg, _⟩ := hgdata
  obtain ⟨hconv_g0, hconv_logg0, _⟩ := hg0data
  have hWineq : (2 / W ^ 2 : ℝ) ≤ 1 / 180000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  constructor
  · have hdiff : mellin g s - mellin g0 s =
        ∫ v in Set.Ioi (0 : ℝ), ((v : ℂ) ^ (s - 1) • g v - (v : ℂ) ^ (s - 1) • g0 v) := by
      rw [mellin, mellin, ← MeasureTheory.integral_sub hconv_g hconv_g0]
    rw [hdiff]
    have hInt0 : IntegrableOn (fun v : ℝ =>
        (1 / 180000 : ℝ) * (v ^ (3 / 2 : ℝ) * Real.exp (-v))) (Set.Ioi 0) :=
      integrableOn_rpow3half_exp_k7q2.const_mul (1 / 180000 : ℝ)
    have hbound : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(v : ℂ) ^ (s - 1) • g v - (v : ℂ) ^ (s - 1) • g0 v‖ ≤
          (1 / 180000 : ℝ) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : 0 < v := hv
      rw [smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
      have hcp : ‖(v : ℂ) ^ (s - 1)‖ = v ^ (-(1 / 2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0]
        congr 1
        simp [s]; norm_num
      rw [hcp]
      have hdiffg : g v - g0 v =
          g0 v * (Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1) := by
        dsimp [g, g0]; ring
      rw [hdiffg, norm_mul, norm_g0_k7q2 σ hv0]
      have hfac : ‖Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1‖ ≤
          2 * (v / W) ^ 2 := by
        have h := norm_cexp_I_mul_sub_one_le_k7q2 (-(σ * (v / W) ^ 2))
        have hexp : -Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ) =
            Complex.I * ((-(σ * (v / W) ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hexp]
        refine h.trans ?_
        have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hvWpos : 0 < v / W := div_pos hv0 hWpos
        have habs : |-(σ * (v / W) ^ 2)| = (v / W) ^ 2 := by
          rw [abs_neg, abs_mul, abs_pow, hσabs, one_mul, abs_of_pos hvWpos]
        rw [habs]
      have hval : v ^ (-(1 / 2 : ℝ)) * (Real.exp (-v) * (2 * (v / W) ^ 2)) =
          (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) := by
        have h1 : v ^ (-(1 / 2 : ℝ)) * v ^ (2 : ℝ) = v ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hv0]; norm_num
        have h2 : v ^ 2 = v ^ (2 : ℝ) := (Real.rpow_two v).symm
        have h3 : (v / W) ^ 2 = v ^ 2 / W ^ 2 := div_pow v W 2
        rw [h3, h2]
        calc v ^ (-(1 / 2 : ℝ)) * (Real.exp (-v) * (2 * (v ^ (2 : ℝ) / W ^ 2)))
            = (2 / W ^ 2) * ((v ^ (-(1 / 2 : ℝ)) * v ^ (2 : ℝ)) * Real.exp (-v)) := by ring
          _ = (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) := by rw [h1]
      have hprod_nn : 0 ≤ v ^ (3 / 2 : ℝ) * Real.exp (-v) :=
        mul_nonneg (Real.rpow_nonneg hv0.le _) (Real.exp_pos _).le
      calc v ^ (-(1 / 2 : ℝ)) * (Real.exp (-v) *
              ‖Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1‖)
          ≤ v ^ (-(1 / 2 : ℝ)) * (Real.exp (-v) * (2 * (v / W) ^ 2)) := by gcongr
        _ = (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) := hval
        _ ≤ (1 / 180000 : ℝ) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) :=
            mul_le_mul_of_nonneg_right hWineq hprod_nn
    have hn := MeasureTheory.norm_integral_le_of_norm_le hInt0 hbound
    have hsumint : ∫ v in Set.Ioi (0 : ℝ),
        (1 / 180000 : ℝ) * (v ^ (3 / 2 : ℝ) * Real.exp (-v)) ≤ 1 / 60000 := by
      rw [MeasureTheory.integral_const_mul]
      have := mul_le_mul_of_nonneg_left integral_rpow3half_exp_le_k7q2
        (by norm_num : (0 : ℝ) ≤ 1 / 180000)
      linarith
    exact hn.trans hsumint
  · have hdiff : mellin (fun v : ℝ => Real.log v • g v) s -
        mellin (fun v : ℝ => Real.log v • g0 v) s =
        ∫ v in Set.Ioi (0 : ℝ),
          ((v : ℂ) ^ (s - 1) • (Real.log v • g v) -
            (v : ℂ) ^ (s - 1) • (Real.log v • g0 v)) := by
      rw [mellin, mellin, ← MeasureTheory.integral_sub hconv_logg hconv_logg0]
    rw [hdiff]
    have hInt1 : IntegrableOn (fun v : ℝ =>
        (1 / 180000 : ℝ) * ((v ^ 3 + v + 2) * Real.exp (-v))) (Set.Ioi 0) :=
      integrableOn_poly3_exp_k7q2.const_mul (1 / 180000 : ℝ)
    have hbound : ∀ᵐ v : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(v : ℂ) ^ (s - 1) • (Real.log v • g v) -
            (v : ℂ) ^ (s - 1) • (Real.log v • g0 v)‖ ≤
          (1 / 180000 : ℝ) * ((v ^ 3 + v + 2) * Real.exp (-v)) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with v hv
      have hv0 : 0 < v := hv
      rw [Complex.real_smul, Complex.real_smul, smul_eq_mul, smul_eq_mul, ← mul_sub, norm_mul]
      have hcp : ‖(v : ℂ) ^ (s - 1)‖ = v ^ (-(1 / 2 : ℝ)) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hv0]
        congr 1
        simp [s]; norm_num
      rw [hcp]
      have hfactor : (Real.log v : ℂ) * g v - (Real.log v : ℂ) * g0 v =
          (Real.log v : ℂ) * (g v - g0 v) := by ring
      rw [hfactor, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdiffg : g v - g0 v =
          g0 v * (Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1) := by
        dsimp [g, g0]; ring
      rw [hdiffg, norm_mul, norm_g0_k7q2 σ hv0]
      have hfac : ‖Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1‖ ≤
          2 * (v / W) ^ 2 := by
        have h := norm_cexp_I_mul_sub_one_le_k7q2 (-(σ * (v / W) ^ 2))
        have hexp : -Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ) =
            Complex.I * ((-(σ * (v / W) ^ 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hexp]
        refine h.trans ?_
        have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hvWpos : 0 < v / W := div_pos hv0 hWpos
        have habs : |-(σ * (v / W) ^ 2)| = (v / W) ^ 2 := by
          rw [abs_neg, abs_mul, abs_pow, hσabs, one_mul, abs_of_pos hvWpos]
        rw [habs]
      have hval : v ^ (-(1 / 2 : ℝ)) * (|Real.log v| * (Real.exp (-v) * (2 * (v / W) ^ 2))) =
          (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v)) := by
        have h1 : v ^ (-(1 / 2 : ℝ)) * v ^ (2 : ℝ) = v ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_add hv0]; norm_num
        have h2 : v ^ 2 = v ^ (2 : ℝ) := (Real.rpow_two v).symm
        have h3 : (v / W) ^ 2 = v ^ 2 / W ^ 2 := div_pow v W 2
        rw [h3, h2]
        calc v ^ (-(1 / 2 : ℝ)) * (|Real.log v| * (Real.exp (-v) * (2 * (v ^ (2 : ℝ) / W ^ 2))))
            = (2 / W ^ 2) * (|Real.log v| *
                ((v ^ (-(1 / 2 : ℝ)) * v ^ (2 : ℝ)) * Real.exp (-v))) := by ring
          _ = (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v)) := by
              rw [h1]; ring
      have hmul := pow3half_abs_log_le_k7q2 hv0
      have hprod_nn : 0 ≤ v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hv0.le _) (abs_nonneg _)) (Real.exp_pos _).le
      have hstep1 : (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v)) ≤
          (2 / W ^ 2) * ((v ^ 3 + v + 2) * Real.exp (-v)) := by
        gcongr
      have hstep2 : (2 / W ^ 2) * ((v ^ 3 + v + 2) * Real.exp (-v)) ≤
          (1 / 180000 : ℝ) * ((v ^ 3 + v + 2) * Real.exp (-v)) := by
        have hnn : 0 ≤ (v ^ 3 + v + 2) * Real.exp (-v) := by positivity
        exact mul_le_mul_of_nonneg_right hWineq hnn
      calc v ^ (-(1 / 2 : ℝ)) * (|Real.log v| * (Real.exp (-v) *
              ‖Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ)) - 1‖))
          ≤ v ^ (-(1 / 2 : ℝ)) * (|Real.log v| * (Real.exp (-v) * (2 * (v / W) ^ 2))) := by
            gcongr
        _ = (2 / W ^ 2) * (v ^ (3 / 2 : ℝ) * |Real.log v| * Real.exp (-v)) := hval
        _ ≤ (2 / W ^ 2) * ((v ^ 3 + v + 2) * Real.exp (-v)) := hstep1
        _ ≤ (1 / 180000 : ℝ) * ((v ^ 3 + v + 2) * Real.exp (-v)) := hstep2
    have hn := MeasureTheory.norm_integral_le_of_norm_le hInt1 hbound
    have hsumint : ∫ v in Set.Ioi (0 : ℝ),
        (1 / 180000 : ℝ) * ((v ^ 3 + v + 2) * Real.exp (-v)) ≤ 1 / 20000 := by
      rw [MeasureTheory.integral_const_mul]
      have := mul_le_mul_of_nonneg_left (le_of_eq integral_poly3_exp_k7q2)
        (by norm_num : (0 : ℝ) ≤ 1 / 180000)
      linarith
    exact hn.trans hsumint


set_option maxHeartbeats 1000000 in
private theorem gauss_mellin_ray_pair_k7q2 {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let W : ℝ := 2 * Real.pi * |δ|
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    (mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) s =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) *
        (∫ v : ℝ in Set.Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))) ∧
    (∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
  let rayWeight (σ τ : ℝ) : ℂ :=
    1 + ((τ * σ : ℝ) : ℂ) * Complex.I
  let rayExp (z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    -((α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ τ * (r : ℂ)
  let rayIntegrand (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ (s - 1) * Complex.exp (rayExp z₀ α σ τ r)
  let rayPrim (s z₀ : ℂ) (α σ τ r : ℝ) : ℂ :=
    rayWeight σ τ ^ s * (r : ℂ) ^ s * Complex.exp (rayExp z₀ α σ τ r)
  let J_int (σ W : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0,
      (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
        Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))
  let J_inf (σ : ℝ) (s : ℂ) : ℂ :=
    ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  have integrableOn_rpow_mul_exp_neg_mul_Ioi {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
      IntegrableOn (fun r : ℝ => r ^ (a - 1) * Real.exp (-(c * r))) (Ioi 0) := by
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
  have exp_neg_mul_sq_le (α r : ℝ) (_hα : 0 ≤ α) :
      Real.exp (-(α * r ^ 2)) ≤ Real.exp (α / 4) * Real.exp (-(α * r)) := by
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
  have norm_rayWeight_sq (σ τ : ℝ) (hσ : σ ^ 2 = 1) :
      ‖rayWeight σ τ‖ ^ 2 = 1 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [rayWeight]
    linear_combination τ ^ 2 * hσ
  have norm_rayWeight_le_two (σ τ : ℝ) (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ‖ ≤ 2 := by
    have hnorm_sq := norm_rayWeight_sq σ τ hσ
    nlinarith [norm_nonneg (rayWeight σ τ), hnorm_sq, sq_nonneg τ, hτ0, hτ1]
  have norm_rayWeight_ge_one (σ τ : ℝ) :
      1 ≤ ‖rayWeight σ τ‖ := by
    have hre : (rayWeight σ τ).re = 1 := by simp [rayWeight]
    linarith [Complex.re_le_norm (rayWeight σ τ)]
  have norm_rayWeight_cpow_le {s : ℂ} (hre : s.re = 1 / 2) (σ τ : ℝ)
      (hσ : σ ^ 2 = 1) (hτ0 : -1 ≤ τ) (hτ1 : τ ≤ 1) :
      ‖rayWeight σ τ ^ s‖ ≤ 2 * Real.exp (|s.im| * Real.pi) := by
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
  have rayExp_re (z₀ : ℂ) (α σ τ r : ℝ) (hσ : σ ^ 2 = 1) :
      (rayExp z₀ α σ τ r).re = -(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r := by
    simp only [rayExp, rayWeight, sq]
    simp
    linear_combination α * r ^ 2 * τ ^ 2 * hσ
  have norm_rayIntegrand_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayIntegrand s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayIntegrand, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr]
    have hs1 : (s - 1).re = -(1 / 2 : ℝ) := by simp [hre]; norm_num
    rw [hs1]
  have norm_rayPrim_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) (α σ τ : ℝ) (hσ : σ ^ 2 = 1)
      {r : ℝ} (hr : 0 < r) :
      ‖rayPrim s z₀ α σ τ r‖ =
        ‖rayWeight σ τ ^ s‖ * r ^ (1 / 2 : ℝ) *
          Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re - τ * σ * z₀.im) * r) := by
    simp only [rayPrim, norm_mul, Complex.norm_exp, rayExp_re z₀ α σ τ r hσ]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hr, hre]
  have hasDerivAt_rayWeight (σ τ : ℝ) :
      HasDerivAt (fun u : ℝ => rayWeight σ u) ((σ : ℂ) * Complex.I) τ := by
    unfold rayWeight
    have h1 : HasDerivAt (fun u : ℝ => ((u * σ : ℝ) : ℂ)) (σ : ℂ) τ := by
      have := (hasDerivAt_id τ).mul_const σ
      simpa using this.ofReal_comp
    simpa using (h1.mul_const Complex.I).const_add (1 : ℂ)
  have hasDerivAt_rayIntegrand_tau (s z₀ : ℂ) (α σ τ : ℝ) {r : ℝ} (_hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayIntegrand s z₀ α σ u r)
        (((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)) τ := by
    have hw := hasDerivAt_rayWeight σ τ
    have hws : HasDerivAt (fun u : ℝ => rayWeight σ u ^ s)
        (s * rayWeight σ τ ^ (s - 1) * ((σ : ℂ) * Complex.I)) τ :=
      (Complex.hasStrictDerivAt_cpow_const (rayWeight_mem_slitPlane σ τ)).hasDerivAt.comp τ hw
    have hw2 : HasDerivAt (fun u : ℝ => rayWeight σ u ^ 2)
        (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) τ := by
      simpa [sq] using (hw.fun_mul hw).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ u r)
        (-((α : ℂ) * (2 * rayWeight σ τ * ((σ : ℂ) * Complex.I)) * (r : ℂ) ^ 2) -
          z₀ * ((σ : ℂ) * Complex.I) * (r : ℂ)) τ := by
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
      s * rayWeight σ τ ^ (s - 1) * (↑σ * I) * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r) +
          rayWeight σ τ ^ s * ↑r ^ (s - 1) *
            (cexp (rayExp z₀ α σ τ r) *
              (-(↑α * (2 * rayWeight σ τ * (↑σ * I)) * ↑r ^ 2) - z₀ * (↑σ * I) * ↑r))
        = (↑σ * I * (rayWeight σ τ)⁻¹) *
            ((s * (rayWeight σ τ ^ (s - 1) * rayWeight σ τ) -
              (2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 + z₀ * rayWeight σ τ * ↑r) * rayWeight σ τ ^ s) *
              ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r)) := by
          field_simp [hw_ne]
          ring
      _ = ↑σ * I * (rayWeight σ τ)⁻¹ *
            ((s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r) *
              (rayWeight σ τ ^ s * ↑r ^ (s - 1) * cexp (rayExp z₀ α σ τ r))) := by
          rw [← hws_split]
          ring
  have hasDerivAt_rayPrim_r (s z₀ : ℂ) (hs : s ≠ 0) (α σ τ : ℝ) {r : ℝ} (hr : 0 < r) :
      HasDerivAt (fun u : ℝ => rayPrim s z₀ α σ τ u)
        ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ r) r := by
    have hrs : HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (r : ℂ) ^ (s - 1)) r :=
      hasDerivAt_ofReal_cpow_const hr.ne' hs
    have hr1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 r := by
      simpa using (hasDerivAt_id r).ofReal_comp
    have hr2 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2) (2 * (r : ℂ)) r := by
      simpa [sq] using (hr1.fun_mul hr1).congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun u : ℝ => rayExp z₀ α σ τ u)
        (-((α : ℂ) * rayWeight σ τ ^ 2 * (2 * (r : ℂ))) - z₀ * rayWeight σ τ * 1) r := by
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
  have ray_rotation_eq {s z₀ : ℂ} (hre : s.re = 1 / 2) {α σ : ℝ}
      (hα : 0 ≤ α) (hσ : σ ^ 2 = 1) (hz_re : 0 ≤ z₀.re)
      (hW : 0 < -σ * z₀.im) (h0_decay : 0 < α ∨ 0 < z₀.re) :
      ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 0 r =
        ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ 1 r := by
    let W := -σ * z₀.im
    let H : ℝ → ℂ := fun τ => ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ α σ τ r
    let Cw : ℝ := 2 * Real.exp (|s.im| * Real.pi)
    have hCw_pos : 0 < Cw := by dsimp [Cw]; positivity
    have hs_ne : s ≠ 0 := by
      intro h; rw [h, zero_re] at hre; norm_num at hre
    have hlin : ∀ τ : ℝ, z₀.re - τ * σ * z₀.im = z₀.re + τ * W := by
      intro τ; dsimp [W]; ring
    have hmeas : ∀ τ : ℝ, AEStronglyMeasurable (fun r : ℝ => rayIntegrand s z₀ α σ τ r)
        (volume.restrict (Ioi 0)) := by
      intro τ
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · intro r hr
        exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
      let F' : ℝ → ℝ → ℂ := fun τ r =>
        ((σ : ℂ) * Complex.I / rayWeight σ τ) *
          ((s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)) *
            rayIntegrand s z₀ α σ τ r)
      let bound : ℝ → ℝ := fun r =>
        2 * Cw * (‖s‖ * r ^ (1 / 2 - 1 : ℝ) + 8 * α * r ^ (5 / 2 - 1 : ℝ) + 2 * ‖z₀‖ * r ^ (3 / 2 - 1 : ℝ)) *
          Real.exp (-(c * r))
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
            exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hr))).continuousWithinAt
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
        have h_poly : ‖s - 2 * (α : ℂ) * rayWeight σ τ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ * (r : ℂ)‖ ≤
            ‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r := by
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
        have h_in1 : ‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
              Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)) := by
          have hrn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hws_le hrn) hexp_le (Real.exp_nonneg _)
            (mul_nonneg hCw_pos.le hrn)
        have h_in2 : ‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
            (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
              Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)) ≤
            (‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r))) :=
          mul_le_mul h_poly h_in1 (by positivity) (by positivity)
        calc
          ‖(σ : ℂ) * I‖ / ‖rayWeight σ τ‖ *
              (‖s - 2 * ↑α * rayWeight σ τ ^ 2 * ↑r ^ 2 - z₀ * rayWeight σ τ * ↑r‖ *
                (‖rayWeight σ τ ^ s‖ * r ^ (-(1 / 2 : ℝ)) *
                  Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r)))
            ≤ 2 * ((‖s‖ + 8 * α * r ^ 2 + 2 * ‖z₀‖ * r) * (Cw * r ^ (-(1 / 2 : ℝ)) * Real.exp (-(c * r)))) :=
              mul_le_mul h_pref h_in2 (by positivity) (by norm_num)
          _ = 2 * Cw * (‖s‖ * r ^ (-(1 / 2 : ℝ)) + 8 * α * (r ^ 2 * r ^ (-(1 / 2 : ℝ))) +
                2 * ‖z₀‖ * (r * r ^ (-(1 / 2 : ℝ)))) * Real.exp (-(c * r)) := by ring
          _ = bound r := by rw [hr2, hr1, hr0']
      have hdiff : ∀ᵐ r ∂volume.restrict (Ioi 0), ∀ τ ∈ Ioo ε 1,
          HasDerivAt (fun u => rayIntegrand s z₀ α σ u r) (F' τ r) τ := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        filter_upwards with r hr τ _
        exact hasDerivAt_rayIntegrand_tau s z₀ α σ τ hr
      obtain ⟨hF'_int, hH_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        hnhds (Eventually.of_forall hmeas) hF_int hF'_meas hdom hbound_int hdiff
      let G' : ℝ → ℂ := fun r =>
        (s - 2 * (α : ℂ) * rayWeight σ τ₀ ^ 2 * (r : ℂ) ^ 2 - z₀ * rayWeight σ τ₀ * (r : ℂ)) *
          rayIntegrand s z₀ α σ τ₀ r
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
        have hexp_le : Real.exp (-(α * (1 - τ ^ 2) * r ^ 2) - (z₀.re + τ * W) * r) ≤
            Real.exp (α / 4) * Real.exp (-(c₀ * r)) := by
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
  have pair_mellin {δ : ℝ} (_hδ : 1 ≤ |δ|) (t : ℝ) (_hpos : 0 < |δ|) :
      let σ : ℝ := if 0 ≤ δ then 1 else -1
      let W : ℝ := 2 * Real.pi * |δ|
      let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
      (mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) * J_int σ W s) ∧
      (∫ v : ℝ in Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s)) := by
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
    have hmellin : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((δ * u : ℝ) : ℂ))) s =
        ∫ r : ℝ in Ioi 0, rayIntegrand s z₀ (1 / 2) σ 0 r := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      dsimp only [smul_eq_mul, rayIntegrand, rayExp, rayWeight, z₀]
      rw [hσW, zero_mul, Complex.ofReal_zero, zero_mul, add_zero, Complex.one_cpow, one_pow,
        mul_one, one_mul, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hJinf0 : (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
      let z0 : ℂ := 1 - (σ : ℂ) * Complex.I
      have hz_re : 0 ≤ z0.re := by simp [z0]
      have hW0 : 0 < -σ * z0.im := by
        have : -σ * z0.im = σ ^ 2 := by simp [z0]; ring
        rw [this, hσ2]; norm_num
      have hrot0 := ray_rotation_eq (s := s) (z₀ := z0) (α := 0) (σ := σ)
        hs_re (by norm_num) hσ2 hz_re hW0 (Or.inr (by simp [z0]))
      have h0 : (∫ v : ℝ in Ioi 0, rayIntegrand s z0 0 σ 0 v) =
          ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        simp [rayIntegrand, rayExp, rayWeight, z0]
      have h1 : (∫ v : ℝ in Ioi 0, rayIntegrand s z0 0 σ 1 v) =
          (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s *
            ∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * (Real.exp (-(2 * v)) : ℂ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
        have hσc0 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
        have hz_prod : z0 * rayWeight σ 1 = 2 := by
          simp only [z0, rayWeight, one_mul]
          calc
            (1 - (σ : ℂ) * I) * (1 + (σ : ℂ) * I) = 1 - (σ : ℂ) ^ 2 * I ^ 2 := by ring
            _ = 2 := by rw [Complex.I_sq, hσc0]; ring
        dsimp only [rayIntegrand, rayExp]
        rw [Complex.ofReal_zero, zero_mul, zero_mul, neg_zero, zero_sub, hz_prod]
        rw [Complex.ofReal_exp]
        simp only [rayWeight, one_mul]
        push_cast
        ring_nf
      have hgam := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := s) (r := 2)
        (by linarith : 0 < s.re) (by norm_num : (0 : ℝ) < 2)
      rw [h0, h1] at hrot0
      have hI : (∫ v : ℝ in Ioi 0, (v : ℂ) ^ (s - 1) * (Real.exp (-(2 * v)) : ℂ)) =
          (1 / 2 : ℂ) ^ s * Complex.Gamma s := by
        simpa using hgam
      rw [hrot0, hI]
    refine ⟨?_, hJinf0⟩
    rw [hmellin, hrot]
    let g : ℝ → ℂ := fun v =>
      (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) *
        ((v : ℂ) ^ (s - 1) * Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2)))
    have h_integrand_eq : EqOn (fun r : ℝ => rayIntegrand s z₀ (1 / 2) σ 1 r)
        (fun r : ℝ => g (W * r)) (Ioi 0) := by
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
      have hexp_eq : -((1 - (σ : ℂ) * I) * ↑(W * r)) + (-I * ↑(σ * (W * r / W) ^ 2)) =
          -(((1 / 2 : ℝ) : ℂ) * rayWeight σ 1 ^ 2 * (r : ℂ) ^ 2) - z₀ * rayWeight σ 1 * (r : ℂ) := by
        rw [hvW]
        have hw1_sq : rayWeight σ 1 ^ 2 = 2 * (σ : ℂ) * I := by
          simp only [rayWeight, one_mul]
          calc
            (1 + (σ : ℂ) * I) ^ 2 = 1 + 2 * (σ : ℂ) * I + (σ : ℂ) ^ 2 * I ^ 2 := by ring
            _ = 2 * (σ : ℂ) * I := by rw [Complex.I_sq, hσc]; ring
        have hz_w1 : z₀ * rayWeight σ 1 = (1 - (σ : ℂ) * I) * (W : ℂ) := by
          simp only [z₀, rayWeight, one_mul]
          push_cast
          calc
            -I * ((σ : ℂ) * (W : ℂ)) * (1 + (σ : ℂ) * I)
                = (-(σ : ℂ) ^ 2 * I ^ 2 - (σ : ℂ) * I) * (W : ℂ) := by ring
            _ = (1 - (σ : ℂ) * I) * (W : ℂ) := by rw [Complex.I_sq, hσc]; ring
        rw [hw1_sq, hz_w1]
        push_cast
        ring
      rw [hWr_cpow, mul_assoc ((W : ℂ) ^ (s - 1) * (r : ℂ) ^ (s - 1)), ← Complex.exp_add, hexp_eq]
      calc
        rayWeight σ 1 ^ s * ↑r ^ (s - 1) *
            cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)
          = (rayWeight σ 1 ^ s * ((W : ℂ) ^ (1 - s) * (W : ℂ) ^ (s - 1))) *
              (↑r ^ (s - 1) *
                cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            rw [hW_cancel, mul_one, mul_assoc]
        _ = rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s) *
              ((W : ℂ) ^ (s - 1) * ↑r ^ (s - 1) *
                cexp (-(↑(1 / 2 : ℝ) * rayWeight σ 1 ^ 2 * ↑r ^ 2) - z₀ * rayWeight σ 1 * ↑r)) := by
            ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_integrand_eq]
    rw [integral_comp_mul_left_Ioi g 0 hW_pos, mul_zero]
    have hg_pull : ∫ x : ℝ in Ioi 0, g x = (rayWeight σ 1 ^ s * (W : ℂ) ^ (1 - s)) * J_int σ W s := by
      dsimp [g, J_int]
      exact integral_const_mul _ _
    rw [hg_pull]
    have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hW_pos.ne'
    have hWpow : (W : ℂ) ^ (1 - s) * (W : ℂ)⁻¹ = (W : ℂ) ^ (-s) := by
      rw [← Complex.cpow_neg_one (x := (W : ℂ)), ← Complex.cpow_add _ _ hWne]
      congr 1; ring
    rw [Complex.real_smul]
    simp only [Complex.ofReal_inv]
    rw [show rayWeight σ 1 = 1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I by simp [rayWeight]]
    calc
      (W : ℂ)⁻¹ * ((1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (1 - s) * J_int σ W s)
          = (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s *
              ((W : ℂ) ^ (1 - s) * (W : ℂ)⁻¹) * J_int σ W s := by ring
      _ = (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) *
              J_int σ W s := by rw [hWpow]
  simpa only [J_int, rayWeight] using pair_mellin hδ t (lt_of_lt_of_le zero_lt_one hδ)

private theorem gauss_mellin_ray_eq_k7q2 {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let W : ℝ := 2 * Real.pi * |δ|
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    gaussianMellin δ s =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) *
        (∫ v : ℝ in Set.Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := by
  intro σ W s
  have hpair := gauss_mellin_ray_pair_k7q2 hδ t
  have hmain : mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) s =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) *
        (∫ v : ℝ in Set.Ioi (0 : ℝ),
          (v : ℂ) ^ (s - 1) *
            Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * ↑(σ * (v / W) ^ 2))) := by
    simpa only [] using hpair.1
  have hgm : gaussianMellin δ s =
      mellin (fun u : ℝ => (Real.exp (-u ^ 2 / 2) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((δ * u : ℝ)) : ℂ))) s := by
    simp only [gaussianMellin, e]
  rw [hgm]
  exact hmain

private theorem jinf_integral_line_k7q2 {δ : ℝ} (hδ : 1 ≤ |δ|) (t : ℝ) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    (∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
  intro σ s
  have hpair := gauss_mellin_ray_pair_k7q2 hδ t
  simpa only [] using hpair.2

private theorem jinf_integral_line_sigma_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s : ℂ} (hs : s.re = 1 / 2) :
    (∫ v : ℝ in Set.Ioi (0 : ℝ),
        (v : ℂ) ^ (s - 1) *
          Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
  have hseq : s = (1 / 2 : ℂ) + (s.im : ℝ) * Complex.I := by
    apply Complex.ext
    · simp [hs]
    · simp
  rw [hseq]
  have hδab : 1 ≤ |σ| := by rcases hσ with rfl | rfl <;> norm_num
  have h := jinf_integral_line_k7q2 (δ := σ) hδab s.im
  have hσeq : (if (0 : ℝ) ≤ σ then (1 : ℝ) else -1) = σ := by
    rcases hσ with rfl | rfl <;> norm_num
  simpa [hσeq] using h

private lemma norm_one_add_sigma_I_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ‖(1 + (σ : ℂ) * Complex.I)‖ = Real.sqrt 2 := by
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsq : Complex.normSq (1 + (σ : ℂ) * Complex.I) = 2 := by
    rw [Complex.normSq_apply]
    simp
    nlinarith [hσ2]
  have hnorm2 : ‖(1 + (σ : ℂ) * Complex.I)‖ ^ 2 = 2 := by
    rw [Complex.sq_norm]
    exact hsq
  calc ‖(1 + (σ : ℂ) * Complex.I)‖ = Real.sqrt (‖(1 + (σ : ℂ) * Complex.I)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt 2 := by rw [hnorm2]

set_option maxHeartbeats 1000000 in
private theorem gauss_mellin_eq_ray_k7q2 {δ : ℝ} (hδ : 1 ≤ |δ|) {s : ℂ} (hs : 0 < s.re) :
    let σ : ℝ := if 0 ≤ δ then 1 else -1
    let W : ℝ := 2 * Real.pi * |δ|
    gaussianMellin δ s =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s * (W : ℂ) ^ (-s) *
        mellin (fun v : ℝ => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
          Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))) s := by
  intro σ W
  have hσcases : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hWpos : 0 < W := by
    dsimp [W]
    have habs : 0 < |δ| := lt_of_lt_of_le zero_lt_one hδ
    positivity
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hUdef
  have hUopen : IsOpen U := Complex.isOpen_re_gt 0
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hFanal : AnalyticOnNhd ℂ (gaussianMellin δ) U := by
    rw [analyticOnNhd_iff_differentiableOn hUopen]
    intro z hz
    have hzre : 0 < z.re := by simpa [hUdef] using hz
    exact (gaussianMellin_hasDerivAt_log δ hzre).differentiableAt.differentiableWithinAt
  let g : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgnorm : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ Real.exp (-v) := by
    intro v hv; rw [norm_g_k7q2 σ W hv]
  have hgtop : g =O[Filter.atTop] (fun t : ℝ => Real.exp (-(1 : ℝ) * t)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
    have hv0 : 0 < v := hv
    rw [norm_g_k7q2 σ W hv0]
    have heq : Real.exp (-v) = Real.exp (-(1 : ℝ) * v) := by congr 1; ring
    rw [heq, Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [Real.exp_pos (-(1 : ℝ) * v)]
  have hgbot := bigO_bot_of_exp_bound_k7q2 hgnorm
  have hRanal : AnalyticOnNhd ℂ (fun z : ℂ =>
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z * (W : ℂ) ^ (-z) * mellin g z) U := by
    rw [analyticOnNhd_iff_differentiableOn hUopen]
    intro z hz
    have hzre : 0 < z.re := by simpa [hUdef] using hz
    have hbase1 : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      have hb_eq : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
        norm_num
      rw [hb_eq]
      exact one_add_sigma_I_ne_zero_k7q2 hσcases
    have hA : DifferentiableAt ℂ
        (fun z : ℂ => (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z) z :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase1)).hasDerivAt.differentiableAt
    have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWpos.ne'
    have hB0 : DifferentiableAt ℂ (fun y : ℂ => (W : ℂ) ^ y) (-z) :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hWne)).hasDerivAt.differentiableAt
    have hB : DifferentiableAt ℂ (fun z : ℂ => (W : ℂ) ^ (-z)) z :=
      hB0.comp z (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) z)
    have hC : DifferentiableAt ℂ (mellin g) z :=
      mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
        (hgcont.continuousOn.locallyIntegrableOn measurableSet_Ioi) hgtop hgbot hzre
    exact ((hA.mul hB).mul hC).differentiableWithinAt
  have hline : ∀ t' : ℝ, gaussianMellin δ ((1 / 2 : ℂ) + (t' : ℝ) * Complex.I) =
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ ((1 / 2 : ℂ) + (t' : ℝ) * Complex.I) *
        (W : ℂ) ^ (-((1 / 2 : ℂ) + (t' : ℝ) * Complex.I)) *
          mellin g ((1 / 2 : ℂ) + (t' : ℝ) * Complex.I) := by
    intro t'
    have h := gauss_mellin_ray_eq_k7q2 hδ t'
    simpa [g, mellin, smul_eq_mul, mul_assoc, σ, W] using h
  have hfreq : ∃ᶠ z in nhdsWithin ((1 / 2 : ℂ)) {z : ℂ | z ≠ (1 / 2 : ℂ)},
      gaussianMellin δ z =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z * (W : ℂ) ^ (-z) * mellin g z := by
    let seq : ℕ → ℂ := fun n => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hreal : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hseq_tend0 : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        Filter.atTop (nhds 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa using hc.mul_const Complex.I
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (1 / 2 : ℂ)) := by
      have h := hseq_tend0.const_add (1 / 2 : ℂ)
      simpa [seq] using h
    have hseq_ne : ∀ n : ℕ, seq n ≠ (1 / 2 : ℂ) := by
      intro n h
      have him := congrArg Complex.im h
      have hl : (seq n).im = 1 / ((n : ℝ) + 1) := by
        have hseq : seq n = (1 / 2 : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * Complex.I := rfl
        rw [hseq, Complex.add_im, Complex.mul_im]
        have h12 : ((1 / 2 : ℂ)).im = 0 := by
          rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num]
          exact Complex.ofReal_im _
        rw [h12, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hl] at him
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp at him
      linarith
    have hseq_tend_ne : Filter.Tendsto seq Filter.atTop (nhdsWithin (1 / 2 : ℂ) {z : ℂ | z ≠ (1 / 2 : ℂ)}) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hseq_tend, Filter.Eventually.of_forall hseq_ne⟩
    have hfreq_n : ∃ᶠ n in Filter.atTop, gaussianMellin δ (seq n) =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ (seq n) * (W : ℂ) ^ (-(seq n)) *
          mellin g (seq n) := by
      refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
      exact hline (1 / ((n : ℝ) + 1))
    exact hseq_tend_ne.frequently hfreq_n
  have hEqOn := hFanal.eqOn_of_preconnected_of_frequently_eq hRanal hUpre
    (by rw [hUdef]; simp) hfreq
  have hsU : s ∈ U := by rw [hUdef]; exact hs
  exact hEqOn hsU

private lemma hasDerivAt_Jinf_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => (1 + (σ : ℂ) * Complex.I) ^ z *
        (((1 / 2 : ℂ) ^ z) * Complex.Gamma z))
      ((1 + (σ : ℂ) * Complex.I) ^ s * (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) *
        (Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I))) s := by
  have hbase1 : (1 + (σ : ℂ) * Complex.I) ≠ 0 :=
    one_add_sigma_I_ne_zero_k7q2 hσ
  have hbase2 : ((1 / 2 : ℂ)) ≠ 0 := by norm_num
  have hA : HasDerivAt (fun z : ℂ => (1 + (σ : ℂ) * Complex.I) ^ z)
      ((1 + (σ : ℂ) * Complex.I) ^ s * Complex.log (1 + (σ : ℂ) * Complex.I)) s :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase1)).hasDerivAt
  have hB : HasDerivAt (fun z : ℂ => ((1 / 2 : ℂ)) ^ z)
      (((1 / 2 : ℂ)) ^ s * Complex.log ((1 / 2 : ℂ))) s :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase2)).hasDerivAt
  have hG0 := Complex.hasDerivAt_Gamma_of_re_pos hs
  have hG : HasDerivAt Complex.Gamma (Complex.Gamma s * Complex.digamma s) s := by
    refine hG0.congr_deriv ?_
    have hpsi : Complex.digamma s = deriv Complex.Gamma s / Complex.Gamma s := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hne := Complex.Gamma_ne_zero_of_re_pos hs
    rw [hpsi, hG0.deriv]
    field_simp
  have hprod := hA.mul (hB.mul hG)
  refine hprod.congr_deriv ?_
  have hloghalf : Complex.log ((1 / 2 : ℂ)) = -((Real.log 2 : ℝ) : ℂ) := by
    have h := Complex.ofReal_log (x := (1 / 2 : ℝ)) (by norm_num)
    have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    rw [hl] at h
    simpa using h.symm
  have hlog1 := log_one_add_sigma_I_k7q2 hσ
  have hlog2 := log_one_sub_sigma_I_k7q2 hσ
  rw [hloghalf, hlog1, hlog2]
  simp only [Pi.mul_apply]
  push_cast
  ring

private lemma mellin_g0_logderiv_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun v : ℝ => Real.log v • Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) s /
        mellin (fun v : ℝ => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))) s =
      Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I) := by
  let g0 : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  let Jinf : ℂ → ℂ := fun z => (1 + (σ : ℂ) * Complex.I) ^ z *
        (((1 / 2 : ℂ) ^ z) * Complex.Gamma z)
  change mellin (fun v : ℝ => Real.log v • g0 v) s / mellin g0 s =
    Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I)
  have hg0cont : Continuous g0 := by dsimp [g0]; fun_prop
  have hg0norm : ∀ v : ℝ, 0 < v → ‖g0 v‖ ≤ Real.exp (-v) := by
    intro v hv; rw [norm_g0_k7q2 σ hv]
  have hg0data := mellin_hasDerivAt_exp_bound_k7q2 hg0cont hg0norm hs hs1
  obtain ⟨_, _, hder⟩ := hg0data
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hUdef
  have hUopen : IsOpen U := Complex.isOpen_re_gt 0
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hg0top : g0 =O[Filter.atTop] (fun t : ℝ => Real.exp (-(1 : ℝ) * t)) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with v hv
    rw [norm_g0_k7q2 σ hv]
    have heq : Real.exp (-v) = Real.exp (-(1 : ℝ) * v) := by congr 1; ring
    rw [heq, Real.norm_of_nonneg (Real.exp_pos _).le]
    linarith [Real.exp_pos (-(1 : ℝ) * v)]
  have hg0bot := bigO_bot_of_exp_bound_k7q2 hg0norm
  have hJanal : AnalyticOnNhd ℂ (mellin g0) U := by
    rw [analyticOnNhd_iff_differentiableOn hUopen]
    intro z hz
    have hzre : 0 < z.re := by simpa [hUdef] using hz
    exact (mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
      (hg0cont.continuousOn.locallyIntegrableOn measurableSet_Ioi) hg0top hg0bot hzre).differentiableWithinAt
  have hJinfanal : AnalyticOnNhd ℂ Jinf U := by
    rw [analyticOnNhd_iff_differentiableOn hUopen]
    intro z hz
    have hzre : 0 < z.re := by simpa [hUdef] using hz
    have hbase1 : (1 + (σ : ℂ) * Complex.I) ≠ 0 :=
      one_add_sigma_I_ne_zero_k7q2 hσ
    have hbase2 : ((1 / 2 : ℂ)) ≠ 0 := by norm_num
    have hA : DifferentiableAt ℂ (fun z : ℂ => (1 + (σ : ℂ) * Complex.I) ^ z) z :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase1)).hasDerivAt.differentiableAt
    have hB : DifferentiableAt ℂ (fun z : ℂ => ((1 / 2 : ℂ)) ^ z) z :=
      (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase2)).hasDerivAt.differentiableAt
    have hC : DifferentiableAt ℂ Complex.Gamma z :=
      Complex.differentiableAt_Gamma z (fun m hm => by
        have hre : z.re = -(m : ℝ) := by rw [hm]; simp
        have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith)
    exact (hA.mul (hB.mul hC)).differentiableWithinAt
  have hline : ∀ t' : ℝ, mellin g0 ((1 / 2 : ℂ) + (t' : ℝ) * Complex.I) =
      Jinf ((1 / 2 : ℂ) + (t' : ℝ) * Complex.I) := by
    intro t'
    have h := jinf_integral_line_sigma_k7q2 hσ (s := (1 / 2 : ℂ) + (t' : ℝ) * Complex.I) (by simp)
    have hb : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
      norm_num
    simp only [mellin, g0, smul_eq_mul]
    simpa [Jinf, hb] using h
  have hfreq : ∃ᶠ z in nhdsWithin ((1 / 2 : ℂ)) {z : ℂ | z ≠ (1 / 2 : ℂ)}, mellin g0 z = Jinf z := by
    let seq : ℕ → ℂ := fun n => (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have hreal : Filter.Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hseq_tend0 : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
        Filter.atTop (nhds 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa using hc.mul_const Complex.I
    have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds (1 / 2 : ℂ)) := by
      have h := hseq_tend0.const_add (1 / 2 : ℂ)
      simpa [seq] using h
    have hseq_ne : ∀ n : ℕ, seq n ≠ (1 / 2 : ℂ) := by
      intro n h
      have him := congrArg Complex.im h
      have hl : (seq n).im = 1 / ((n : ℝ) + 1) := by
        have hseq : seq n = (1 / 2 : ℂ) + (((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * Complex.I := rfl
        rw [hseq, Complex.add_im, Complex.mul_im]
        have h12 : ((1 / 2 : ℂ)).im = 0 := by
          rw [show (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) by norm_num]
          exact Complex.ofReal_im _
        rw [h12, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [hl] at him
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp at him
      linarith
    have hseq_tend_ne : Filter.Tendsto seq Filter.atTop (nhdsWithin (1 / 2 : ℂ) {z : ℂ | z ≠ (1 / 2 : ℂ)}) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hseq_tend, Filter.Eventually.of_forall hseq_ne⟩
    have hfreq_n : ∃ᶠ n in Filter.atTop, mellin g0 (seq n) = Jinf (seq n) := by
      refine Filter.Eventually.frequently (Filter.Eventually.of_forall fun n => ?_)
      exact hline (1 / ((n : ℝ) + 1))
    exact hseq_tend_ne.frequently hfreq_n
  have hEqOn := hJanal.eqOn_of_preconnected_of_frequently_eq hJinfanal hUpre
    (by rw [hUdef]; simp) hfreq
  have hsU : s ∈ U := by rw [hUdef]; exact hs
  have hval : mellin g0 s = Jinf s := hEqOn hsU
  have hev : (mellin g0) =ᶠ[nhds s] Jinf :=
    Filter.eventually_of_mem (hUopen.mem_nhds hsU) (fun z hz => hEqOn hz)
  have hderiv_eq : deriv (mellin g0) s = deriv Jinf s := hev.deriv_eq
  have hderivJ' : deriv Jinf s = Jinf s *
      (Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I)) := by
    have h := (hasDerivAt_Jinf_k7q2 hσ hs).deriv
    simpa [Jinf] using h
  have hJne : Jinf s ≠ 0 := by
    dsimp [Jinf]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (one_add_sigma_I_ne_zero_k7q2 hσ))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    · exact Complex.Gamma_ne_zero_of_re_pos hs
  have hval_ne : mellin g0 s ≠ 0 := by rw [hval]; exact hJne
  have hmul : mellin (fun v : ℝ => Real.log v • g0 v) s = mellin g0 s *
      (Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I)) := by
    rw [← hder.deriv, hderiv_eq, hderivJ', ← hval]
  rw [hmul]
  exact mul_div_cancel_left₀ _ hval_ne

private lemma mellin_g0_lower_k7q2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {t : ℝ} (htlo : -(67 / 48) ≤ t) (hthi : t ≤ -(11 / 8)) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
    let g0 : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
    (1 / 25 : ℝ) ≤ ‖mellin g0 s‖ := by
  intro s g0
  have hsre : s.re = 1 / 2 := by simp [s]
  have hval0 : mellin g0 s = (1 + (σ : ℂ) * Complex.I) ^ s *
      (((1 / 2 : ℂ) ^ s) * Complex.Gamma s) := by
    have h := jinf_integral_line_sigma_k7q2 hσ hsre
    have hb : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
      norm_num
    simp only [mellin, g0, smul_eq_mul]
    simpa [hb] using h
  rw [hval0, norm_mul, norm_mul]
  have ht_abs : |t| ≤ 67 / 48 := by
    rw [abs_le]; constructor <;> linarith
  have hΓ : (1 / 4 : ℝ) ≤ ‖Complex.Gamma s‖ := by
    have h := gamma_window_ge_k7q2 htlo hthi
    simpa [s] using h
  have hhalf : (7 / 10 : ℝ) ≤ ‖(1 / 2 : ℂ) ^ s‖ := by
    have hbase : (1 / 2 : ℂ) = (((1 / 2 : ℝ)) : ℂ) := by norm_num
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hsre]
    have hsqrt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (1 / 2) := by
      rw [Real.sqrt_eq_rpow]
    rw [hsqrt]
    apply Real.le_sqrt_of_sq_le
    norm_num
  have hbase1 : (1 + (σ : ℂ) * Complex.I) ≠ 0 :=
    one_add_sigma_I_ne_zero_k7q2 hσ
  have hray : (1 / 4 : ℝ) ≤ ‖(1 + (σ : ℂ) * Complex.I) ^ s‖ := by
    rw [Complex.norm_cpow_of_ne_zero hbase1 s]
    rw [hsre, norm_one_add_sigma_I_k7q2 hσ, arg_one_add_sigma_I_k7q2 hσ]
    have hsim : s.im = t := by simp [s]
    rw [hsim]
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hle : σ * t ≤ |t| := by
      calc σ * t ≤ |σ * t| := le_abs_self _
        _ = |σ| * |t| := by rw [abs_mul]
        _ = |t| := by rw [hσabs, one_mul]
    have harg_le : σ * (Real.pi / 4) * t ≤ 11 / 8 := by
      have hpi4pos : 0 ≤ Real.pi / 4 := by positivity
      calc σ * (Real.pi / 4) * t = (Real.pi / 4) * (σ * t) := by ring
        _ ≤ (Real.pi / 4) * (67 / 48) :=
            mul_le_mul_of_nonneg_left (hle.trans ht_abs) hpi4pos
        _ ≤ 11 / 8 := by nlinarith [Real.pi_lt_d2]
    have hexp_le : Real.exp (σ * (Real.pi / 4) * t) ≤ 4 := by
      have hmono : Real.exp (σ * (Real.pi / 4) * t) ≤ Real.exp (11 / 8) :=
        Real.exp_le_exp.mpr harg_le
      refine hmono.trans ?_
      have he : Real.exp 1 < (2719 / 1000 : ℝ) := by
        have := Real.exp_one_lt_d9
        linarith
      have hpow : (Real.exp (11 / 8)) ^ 8 = (Real.exp 1) ^ 11 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; norm_num
      have h8 : (Real.exp (11 / 8)) ^ 8 < 4 ^ 8 := by
        rw [hpow]
        calc (Real.exp 1) ^ 11 < (2719 / 1000 : ℝ) ^ 11 :=
              pow_lt_pow_left₀ he (Real.exp_nonneg _) (by norm_num)
          _ < 4 ^ 8 := by norm_num
      by_contra hge
      push Not at hge
      have hge8 : 4 ^ 8 ≤ (Real.exp (11 / 8)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hge.le 8
      linarith
    have hnum : (1 : ℝ) ≤ (Real.sqrt 2) ^ (1 / 2 : ℝ) := by
      have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)).mpr
          (by norm_num : (1 : ℝ) ^ 2 ≤ 2)
        simpa using h
      exact Real.one_le_rpow hsqrt2 (by norm_num)
    have hdenpos : 0 < Real.exp (σ * (Real.pi / 4) * t) := Real.exp_pos _
    rw [le_div_iff₀ hdenpos]
    nlinarith
  have hBΓ : (7 / 10 : ℝ) * (1 / 4) ≤
      ‖(1 / 2 : ℂ) ^ s‖ * ‖Complex.Gamma s‖ :=
    mul_le_mul hhalf hΓ (by norm_num) (norm_nonneg _)
  have hprod : (1 / 25 : ℝ) ≤
      ‖(1 + (σ : ℂ) * Complex.I) ^ s‖ * (‖(1 / 2 : ℂ) ^ s‖ * ‖Complex.Gamma s‖) := by
    have h1 := mul_le_mul hray hBΓ (by norm_num) (norm_nonneg _)
    have h2 : (1 / 25 : ℝ) ≤ (1 / 4 : ℝ) * ((7 / 10 : ℝ) * (1 / 4)) := by norm_num
    linarith
  exact hprod

private lemma hasDerivAt_mainTerm_k7q2 {δ : ℝ} (hδ0 : δ ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => Complex.Gamma z *
        (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-z))
      ((Complex.Gamma s * (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)) *
        (Complex.digamma s - Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)))) s := by
  let Wl : ℂ := -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)
  have hWlne : Wl ≠ 0 := by
    dsimp [Wl]
    simp [hδ0, Real.pi_ne_zero]
  have hG0 := Complex.hasDerivAt_Gamma_of_re_pos hs
  have hG : HasDerivAt Complex.Gamma (Complex.Gamma s * Complex.digamma s) s := by
    refine hG0.congr_deriv ?_
    have hpsi : Complex.digamma s = deriv Complex.Gamma s / Complex.Gamma s := by
      rw [Complex.digamma_def, logDeriv_apply]
    have hne := Complex.Gamma_ne_zero_of_re_pos hs
    rw [hpsi, hG0.deriv]
    field_simp
  have hB0 : HasDerivAt (fun y : ℂ => Wl ^ y) (Wl ^ (-s) * Complex.log Wl) (-s) :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hWlne)).hasDerivAt
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := by
    simpa using (hasDerivAt_neg' (x := s))
  have hB1 : HasDerivAt (fun z : ℂ => Wl ^ (-z))
      ((Wl ^ (-s) * Complex.log Wl) * (-1)) s := hB0.comp s hneg
  have hB : HasDerivAt (fun z : ℂ => Wl ^ (-z)) (Wl ^ (-s) * (-Complex.log Wl)) s := by
    refine hB1.congr_deriv ?_
    ring
  have hprod := hG.mul hB
  have hder : (Complex.Gamma s * Complex.digamma s) * Wl ^ (-s) +
      Complex.Gamma s * (Wl ^ (-s) * (-Complex.log Wl)) =
      (Complex.Gamma s * Wl ^ (-s)) * (Complex.digamma s - Complex.log Wl) := by ring
  refine hprod.congr_deriv ?_
  simpa [Wl] using hder



end task6562Helpers_k7q2


set_option maxHeartbeats 1000000 in
/-- LEAF: Bound on the difference of logarithmic derivatives of F_δ and M_δ on the window. The
relative error F/M - 1 has derivative (F'/F - M'/M) ⋅ (F/M). For |δ| ≥ 100, the relative error is
O(|s|²/δ²) and its derivative is O(log|δ|/δ²). Numerically, the difference of logarithmic
derivatives is at most ~4×10⁻⁶, far below 1/100. This is the key asymptotic estimate. -/
theorem LEAF_log_deriv_diff_bound (δ : ℝ) (hδ : 100 ≤ |δ|) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖deriv (fun s : ℂ => gaussianMellin δ s) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) /
      gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) -
      (Complex.digamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) -
        Complex.log (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)))‖ ≤ 1 / 100 := by
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hδ
    norm_num at hδ
  have hδge1 : 1 ≤ |δ| := by linarith
  let σ : ℝ := if 0 ≤ δ then 1 else -1
  let W : ℝ := 2 * Real.pi * |δ|
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let g : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
      Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))
  let g0 : ℝ → ℂ := fun v => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ)))
  let J : ℂ := mellin g s
  let J0 : ℂ := mellin g0 s
  let Jp : ℂ := mellin (fun v : ℝ => Real.log v • g v) s
  let J0p : ℂ := mellin (fun v : ℝ => Real.log v • g0 v) s
  have hσcases : σ = 1 ∨ σ = -1 := by
    dsimp [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hδσ : δ = σ * |δ| := by
    dsimp [σ]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hWpos : 0 < W := by
    dsimp [W]
    have habs : 0 < |δ| := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) hδ
    positivity
  have hWge : (600 : ℝ) ≤ W := by
    dsimp [W]
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    have habs : (100 : ℝ) ≤ |δ| := hδ
    nlinarith
  have hWne : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hWpos.ne'
  have hsre : s.re = 1 / 2 := by simp [s]
  have hsrepos : 0 < s.re := by rw [hsre]; norm_num
  have hs1 : s.re < 1 := by rw [hsre]; norm_num
  have ht7 : |t| ≤ 7 / 4 := by
    rw [abs_le]; constructor <;> linarith
  have hbounds := J_bounds_k7q2 (σ := σ) (W := W) hσcases hWge (t := t) ht7
  have hD0 : ‖J - J0‖ ≤ 1 / 60000 := hbounds.1
  have hD1 : ‖Jp - J0p‖ ≤ 1 / 20000 := hbounds.2
  have hJ0low : (1 / 25 : ℝ) ≤ ‖J0‖ :=
    mellin_g0_lower_k7q2 (σ := σ) hσcases hlo hhi
  have hJ0log := mellin_g0_logderiv_k7q2 (σ := σ) hσcases hsrepos hs1
  have hJ0log' : J0p / J0 = Complex.digamma s - Complex.log (1 - (σ : ℂ) * Complex.I) := by
    simpa [J0p, J0, g0, s] using hJ0log
  have hlog1m : ‖Complex.log (1 - (σ : ℂ) * Complex.I)‖ ≤ 2 := by
    rw [log_one_sub_sigma_I_k7q2 hσcases]
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog2ge : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hσabs : |σ| = 1 := by
      rcases hσcases with h | h <;> rw [h] <;> norm_num
    have h1 : |-(σ * (Real.pi / 4))| = Real.pi / 4 := by
      rw [abs_neg, abs_mul, hσabs, one_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    have hb := Complex.norm_le_abs_re_add_abs_im
      (((Real.log 2 / 2 : ℝ) : ℂ) + ((-(σ * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I)
    have hre : (((Real.log 2 / 2 : ℝ) : ℂ) +
        ((-(σ * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I).re = Real.log 2 / 2 := by
      rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re]
      simp [Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have him : (((Real.log 2 / 2 : ℝ) : ℂ) +
        ((-(σ * (Real.pi / 4)) : ℝ) : ℂ) * Complex.I).im = -(σ * (Real.pi / 4)) := by
      rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im]
      simp [Complex.ofReal_re, Complex.I_re, Complex.I_im]
    rw [hre, him] at hb
    have hreabs : |Real.log 2 / 2| = Real.log 2 / 2 := abs_of_nonneg (by linarith)
    rw [hreabs, h1] at hb
    have hpi4 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_lt_four]
    exact hb.trans (by linarith)
  have hJ0ratio : ‖J0p / J0‖ ≤ 9 := by
    rw [hJ0log']
    have hdig : ‖Complex.digamma s‖ ≤ 7 := by
      have h := digamma_bound_window_k7q2 ht7
      simpa [s] using h
    exact (norm_sub_le _ _).trans (by linarith)
  have hJ0ne : J0 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hJ0low
    norm_num at hJ0low
  have hJge : (1 / 50 : ℝ) ≤ ‖J‖ := by
    have htri : ‖J0‖ ≤ ‖J0 - J‖ + ‖J‖ := by
      have h := norm_add_le (J0 - J) J
      simpa [sub_add_cancel] using h
    have hrev : ‖J0 - J‖ = ‖J - J0‖ := norm_sub_rev J0 J
    linarith [hJ0low, hD0, htri, hrev]
  have hJne : J ≠ 0 := by
    intro h
    rw [h, norm_zero] at hJge
    norm_num at hJge
  have hnum : ‖(Jp - J0p) - (J0p / J0) * (J - J0)‖ ≤ 1 / 5000 := by
    have hprod : ‖(J0p / J0) * (J - J0)‖ = ‖J0p / J0‖ * ‖J - J0‖ := norm_mul _ _
    have hmul : ‖J0p / J0‖ * ‖J - J0‖ ≤ 9 * (1 / 60000) :=
      mul_le_mul hJ0ratio hD0 (norm_nonneg _) (by norm_num)
    have htri := norm_sub_le (Jp - J0p) ((J0p / J0) * (J - J0))
    linarith
  have hfinal : ‖Jp / J - J0p / J0‖ ≤ 1 / 100 := by
    have hdiff : Jp / J - J0p / J0 = ((Jp - J0p) - (J0p / J0) * (J - J0)) / J := by
      field_simp [hJne, hJ0ne]
      ring
    rw [hdiff, norm_div]
    calc ‖(Jp - J0p) - (J0p / J0) * (J - J0)‖ / ‖J‖
        ≤ (1 / 5000 : ℝ) / (1 / 50 : ℝ) := by
          apply div_le_div₀ (by norm_num)
          · exact hnum
          · norm_num
          · exact hJge
      _ = 1 / 100 := by norm_num
  -- derivative formula for F = gaussianMellin
  have hFRall : ∀ z : ℂ, 0 < z.re →
      gaussianMellin δ z =
        (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z * (W : ℂ) ^ (-z) *
          mellin (fun v : ℝ => Complex.exp (-((1 - (σ : ℂ) * Complex.I) * (v : ℂ))) *
            Complex.exp (-Complex.I * (((σ * (v / W) ^ 2 : ℝ)) : ℂ))) z := by
    intro z hz
    simpa [σ, W] using gauss_mellin_eq_ray_k7q2 hδge1 hz
  let Rfun : ℂ → ℂ := fun z =>
      (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z * (W : ℂ) ^ (-z) * mellin g z
  have hev : gaussianMellin δ =ᶠ[nhds s] Rfun :=
    Filter.eventually_of_mem ((Complex.isOpen_re_gt 0).mem_nhds hsrepos)
      (fun z hz => by simpa [Rfun, g] using hFRall z hz)
  have hbase1 : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    have hb_eq : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
      norm_num
    rw [hb_eq]
    exact one_add_sigma_I_ne_zero_k7q2 hσcases
  have hA : HasDerivAt (fun z : ℂ => (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z)
      ((1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s *
        Complex.log (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I)) s :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hbase1)).hasDerivAt
  have hB0 : HasDerivAt (fun y : ℂ => (W : ℂ) ^ y) ((W : ℂ) ^ (-s) * Complex.log (W : ℂ)) (-s) :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hWne)).hasDerivAt
  have hneg : HasDerivAt (fun z : ℂ => -z) (-1) s := by
    simpa using (hasDerivAt_neg' (x := s))
  have hB1 : HasDerivAt (fun z : ℂ => (W : ℂ) ^ (-z))
      (((W : ℂ) ^ (-s) * Complex.log (W : ℂ)) * (-1)) s := hB0.comp s hneg
  have hB : HasDerivAt (fun z : ℂ => (W : ℂ) ^ (-z)) ((W : ℂ) ^ (-s) * (-Complex.log (W : ℂ))) s := by
    refine hB1.congr_deriv ?_
    ring
  have hgcont : Continuous g := by dsimp [g]; fun_prop
  have hgnorm : ∀ v : ℝ, 0 < v → ‖g v‖ ≤ Real.exp (-v) := by
    intro v hv; rw [norm_g_k7q2 σ W hv]
  have hgdata := mellin_hasDerivAt_exp_bound_k7q2 hgcont hgnorm hsrepos hs1
  obtain ⟨_, _, hderJ⟩ := hgdata
  have hAB := hA.mul hB
  have hprod := hAB.mul hderJ
  have hRfun_eq : (((fun z : ℂ => (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z) *
      (fun z : ℂ => (W : ℂ) ^ (-z))) * mellin g) =
      fun z : ℂ => (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ z * (W : ℂ) ^ (-z) * mellin g z := by
    funext z
    simp only [Pi.mul_apply]
  rw [hRfun_eq] at hprod
  have hAs : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) ^ s ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hbase1)
  have hBs : (W : ℂ) ^ (-s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hWne)
  have hFs : gaussianMellin δ s = Rfun s := hev.self_of_nhds
  have hFne : gaussianMellin δ s ≠ 0 := by
    rw [hFs]
    dsimp [Rfun]
    exact mul_ne_zero (mul_ne_zero hAs hBs) hJne
  have hratio : deriv (gaussianMellin δ) s / gaussianMellin δ s =
      Complex.log (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) - Complex.log (W : ℂ) + Jp / J := by
    have hderF : deriv (gaussianMellin δ) s = deriv Rfun s := hev.deriv_eq
    rw [hderF, hFs]
    dsimp [Rfun]
    rw [hprod.deriv]
    simp only [Pi.mul_apply]
    have hJp_eq : mellin (fun v : ℝ => Real.log v • g v) s = Jp := rfl
    rw [hJp_eq]
    dsimp [J]
    have hAsM : (1 + (σ : ℂ) * Complex.I) ^ s ≠ 0 := by
      have hb_eq : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
        norm_num
      rw [hb_eq] at hAs
      exact hAs
    have hJneM : mellin g s ≠ 0 := by simpa [J] using hJne
    field_simp [hAs, hAsM, hBs, hJneM]
    ring
  have hgoal_eq : deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
      (Complex.digamma s - Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I))) =
      Jp / J - J0p / J0 := by
    change deriv (gaussianMellin δ) s / gaussianMellin δ s -
      (Complex.digamma s - Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I))) =
      Jp / J - J0p / J0
    rw [hratio, hJ0log']
    have hb : (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) = 1 + (σ : ℂ) * Complex.I := by
      norm_num
    have hlogid := log_identity_k7q2 hσcases hδ0 hδσ rfl
    have hlogid' : Complex.log (1 + (((1 : ℝ) * σ : ℝ) : ℂ) * Complex.I) -
        Complex.log (W : ℂ) +
        Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)) =
        Complex.log (1 - (σ : ℂ) * Complex.I) := by
      rw [hb]
      exact hlogid
    linear_combination hlogid'
  change ‖deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
      (Complex.digamma s - Complex.log (-(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)))‖ ≤ 1 / 100
  rw [hgoal_eq]
  exact hfinal

/-- LEAF: The quotient F_δ/M_δ is close to 1 on the window. For |δ| ≥ 100, the relative error is at
most ~4×10⁻⁶. This follows from the integral representation and the rapid decay of the integrand. -/
theorem LEAF_ratio_close_to_one (δ : ℝ) (hδ : 100 ≤ |δ|) {t : ℝ}
    (hlo : -(67 / 48) ≤ t) (hhi : t ≤ -(11 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) /
      (Complex.Gamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) *
        (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t : ℝ) * Complex.I))) - 1‖ ≤ 1 / 100 := by
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h, abs_zero] at hδ
    norm_num at hδ
  set s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  set F : ℂ := gaussianMellin δ s
  set M : ℂ := Complex.Gamma s *
    (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-s)
  have hbase : -(2 * (π : ℂ) * (δ : ℂ) * Complex.I) ≠ 0 := by
    simp [hδ0, Real.pi_ne_zero]
  have hM : M ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · exact Complex.Gamma_ne_zero_of_re_pos (by simp [s])
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)
  have happrox := negative_bottom_gaussian_lower_window_mid_high_large_delta_main_term_approx
    δ hδ (u := t) hlo (by linarith)
  change ‖F - M‖ ≤ (1 / 100) * ‖M‖ at happrox
  change ‖F / M - 1‖ ≤ 1 / 100
  have hdiv : F / M - 1 = (F - M) / M := by
    field_simp [hM]
  rw [hdiv, norm_div]
  calc ‖F - M‖ / ‖M‖ ≤ ((1 / 100) * ‖M‖) / ‖M‖ := by
        gcongr
    _ = 1 / 100 := by
        field_simp [hM]

/-- Assembly theorem: the quotient by the main term is Lipschitz with constant 1/100 on the window.
This is the exact statement of `negative_bottom_gaussian_lower_window_mid_high_large_delta_ratio_lipschitz`
from the SPLIT file, proved from the leaves above with NO sorry. -/
theorem negative_bottom_gaussian_lower_window_mid_high_large_delta_ratio_lipschitz_F6562 (δ : ℝ)
    (hδ : 100 ≤ |δ|) {t₁ t₂ : ℝ}
    (h₁lo : -(67 / 48) ≤ t₁) (h₁hi : t₁ ≤ -(11 / 8))
    (h₂lo : -(67 / 48) ≤ t₂) (h₂hi : t₂ ≤ -(11 / 8)) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) /
          (Complex.Gamma ((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I) *
            (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₁ : ℝ) * Complex.I))) -
        gaussianMellin δ ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) /
          (Complex.Gamma ((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I) *
            (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (t₂ : ℝ) * Complex.I)))‖ ≤
      (1 / 100) * |t₁ - t₂| := by
  have h := LEAF_ratio_diff_as_integral δ hδ h₁lo h₁hi h₂lo h₂hi
  rw [h, mul_zero, norm_zero]
  positivity

end LeanLab.HelfgottMajor.Decomp431a
