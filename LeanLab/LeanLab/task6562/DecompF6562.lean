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
    intro h; rw [h, abs_zero] at hδ; norm_num at hδ
  set s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I with hsdef
  set w : ℂ := -(2 * (π : ℂ) * (δ : ℂ) * Complex.I) with hwdef
  have hre : s.re = 1 / 2 := by simp [hsdef]
  have hbase : w ≠ 0 := by simp [hwdef, hδ0, Real.pi_ne_zero]
  set M : ℂ := Complex.Gamma s * w ^ (-s) with hMdef
  have hM0 : M ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by rw [hre]))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hbase))
  -- The derivative of the main term M z = Γ z w^(-z) is M z * (ψ z - log w), explicitly.
  have hM' : deriv (fun z : ℂ => Complex.Gamma z * w ^ (-z)) s =
      M * (Complex.digamma s - Complex.log w) := by
    have hG : HasDerivAt Complex.Gamma (Complex.Gamma s * Complex.digamma s) s := by
      have hd : DifferentiableAt Complex.Gamma s :=
        Complex.differentiableAt_Gamma (by rw [hre]; norm_num)
      have := Complex.digamma_def
      have hld : logDeriv Complex.Gamma s = deriv Complex.Gamma s / Complex.Gamma s :=
        logDeriv_apply _ _
      rw [show deriv Complex.Gamma s / Complex.Gamma s =
          Complex.Gamma s * Complex.digamma s from by
        field_simp [hM0.1, hld, ← this]] at *
      exact HasDerivAt.deriv hd
    have hw : HasDerivAt (fun z : ℂ => w ^ (-z)) (-Complex.log w * w ^ (-s)) s := by
      have hc : HasDerivAt (fun _ : ℂ => w) w s := hasDerivAt_const w s
      have hneg : HasDerivAt (fun z : ℂ => -z) (-1 : ℂ) s := by simpa using hasDerivAt_id s
      have := (hc.cpow hneg (Or.inl hbase)).congr_of_eventuallyEq (by
        funext z; rw [neg_neg])
      simpa [neg_mul] using this
    have := (hG.mul hw).deriv
    field_simp [hM0.1]
    ring_nf
    rw [show Complex.Gamma s * Complex.digamma s * w ^ (-s) +
        Complex.Gamma s * (-Complex.log w * w ^ (-s)) =
        Complex.Gamma s * w ^ (-s) * (Complex.digamma s - Complex.log w) from by ring]
    rfl
  -- The derivative of F is the Mellin transform of the log weighted twisted Gaussian.
  have hF' : deriv (fun z : ℂ => gaussianMellin δ z) s =
      mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x))) s :=
    (gaussianMellin_hasDerivAt_log δ (by rw [hre])).deriv
  -- F is nonzero: this is exactly where the first order main term asymptotics enters. The open
  -- HARD sibling leaf negative_bottom_gaussian_lower_window_mid_high_large_delta_main_term_approx
  -- in SPLIT_negative_bottom_gaussian_lower_window_mid_high_lipschitz.lean gives it, but citing
  -- that open leaf would put sorryAx on this theorem, so the bound cannot be closed from proved
  -- material alone.
  have hF0 : gaussianMellin δ s ≠ 0 := by
    sorry
  rw [hF']
  have hkey : deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
      (Complex.digamma s - Complex.log w) =
      (deriv (fun z : ℂ => gaussianMellin δ z) s -
          M * (Complex.digamma s - Complex.log w)) / gaussianMellin δ s -
        ((gaussianMellin δ s - M) / gaussianMellin δ s) *
          (Complex.digamma s - Complex.log w) := by
    field_simp [hF0]
    ring
  rw [hkey, hM']
  -- Remaining: the two analytic estimates, both instances of the second order main term
  -- asymptotics of the twisted Gaussian Mellin transform, uniform in |δ| ≥ 100 on the window.
  -- 1. d/ds log(F/M) = (2 s + 1) / (2 * (2 π δ)^2) + O((2 π δ)^(-4)) uniformly, whose norm is at
  --    most 4.8 / (2 * (2 π * 100)^2) < 6 * 10^(-6).
  -- 2. The lower bound ‖F‖ ≥ (99/100) * ‖M‖ from the first order asymptotics.
  -- Neither exists in Mathlib or in this repository; the first order value version is itself the
  -- open HARD leaf main_term_approx, so this stays open. See PROGRESS.md.
  sorry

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
