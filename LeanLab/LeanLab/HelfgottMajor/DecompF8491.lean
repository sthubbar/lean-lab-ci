import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_high_small_delta
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_main_term_compare

/-!
Decomposition of `negative_bottom_gaussian_lower_window_high_small_delta_mid_main_term_approx`
from `LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_high_small_delta`.

The target bounds the relative error of the main term approximation for the Gaussian Mellin transform
at real part 1/2, ordinates u ∈ [−11/8, −1], and smoothing parameter δ with 1/2 ≤ |δ| ≤ 1.
The main term is Γ(s) (−2πiδ)^(-s) where s = 1/2 + iu.
The relative error is at most 1/(16δ²).

This follows the large-parameter asymptotics of the Mellin transform of the twisted Gaussian
e^(-t²/2) e(δt) in Helfgott P0014 and the book. The leaves break the estimate into an integral
representation of the error, a pointwise bound on the error integrand, an integral bound, and
a comparison with the main term.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: integral representation of the error between the Gaussian Mellin transform and its
main term. The Mellin transform is ∫₀^∞ t^(s-1) e^(-t²/2) e(δt) dt. Integration by parts at the
endpoint t=0 gives the main term Γ(s)(-2πiδ)^(-s) plus an integral of the derivative of the
Gaussian times an oscillatory factor. This is the first step of the large-parameter asymptotics
in Helfgott P0014 and the book. -/
theorem LEAF_error_integral_representation (δ : ℝ) (hδ : 1 / 2 ≤ |δ| ∧ |δ| ≤ 1) {u : ℝ} (hlo : -(11 / 8) ≤ u) (hhi : u ≤ -1) :
    gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) - Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I)) =
    ∫ t : ℝ, (t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ) * (e (δ * t) - 1) ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
  sorry

/-- LEAF: pointwise bound on the error integrand. For t > 0, the factor |e(δt) - 1| = 2|sin(πδt)| ≤ 2π|δ|t.
This gives a pointwise estimate of the difference between the twisted and untwisted Gaussian
integrands in terms of the parameter δ. -/
theorem LEAF_error_integrand_bound (δ : ℝ) (hδ : 1 / 2 ≤ |δ| ∧ |δ| ≤ 1) {u : ℝ} (hlo : -(11 / 8) ≤ u) (hhi : u ≤ -1) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ) * (e (δ * t) - 1)‖ ≤
      2 * Real.pi * |δ| * t * ‖(t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ)‖ := by
  sorry

/-- LEAF: integral bound for the error term. Using the pointwise bound and the rapid decay of the
Gaussian, the integral of the error integrand is bounded by a constant times the integral of the
main term integrand. The constant involves 1/δ² due to the integration of t against the Gaussian. -/
theorem LEAF_error_integral_bound (δ : ℝ) (hδ : 1 / 2 ≤ |δ| ∧ |δ| ≤ 1) {u : ℝ} (hlo : -(11 / 8) ≤ u) (hhi : u ≤ -1) :
    ‖∫ t : ℝ, (t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ) * (e (δ * t) - 1) ∂(volume.restrict (Set.Ioi (0 : ℝ)))‖ ≤
      (1 / (16 * δ ^ 2)) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  sorry

/-- LEAF: norm of the main term. The main term Γ(s)(-2πiδ)^(-s) has a norm that can be computed
explicitly using the reflection formula and properties of complex powers. This gives the denominator
in the relative error bound. -/
theorem LEAF_main_term_norm (δ : ℝ) (hδ : 1 / 2 ≤ |δ| ∧ |δ| ≤ 1) {u : ℝ} (hlo : -(11 / 8) ≤ u) (hhi : u ≤ -1) :
    0 < ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  sorry

/-- Assembly theorem: the relative error of the main term approximation for the Gaussian Mellin
transform is at most 1/(16δ²) for 1/2 ≤ |δ| ≤ 1 and u ∈ [−11/8, −1]. -/
theorem negative_bottom_gaussian_lower_window_high_small_delta_mid_main_term_approx_F8491 (δ : ℝ) (hδ : 1 / 2 ≤ |δ| ∧ |δ| ≤ 1) {u : ℝ} (hlo : -(11 / 8) ≤ u) (hhi : u ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) - Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ ≤
      (1 / (16 * δ ^ 2)) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
  have h₁ : gaussianMellin δ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) - Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I)) = ∫ t : ℝ, (t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ) * (e (δ * t) - 1) ∂(volume.restrict (Set.Ioi (0 : ℝ))) := by
    apply LEAF_error_integral_representation
  rw [h₁]
  have h₂ : ‖∫ t : ℝ, (t : ℂ) ^ ((1 / 2 : ℂ) + (u : ℝ) * Complex.I - 1) * (exp (-(t : ℝ) ^ 2 / 2) : ℂ) * (e (δ * t) - 1) ∂(volume.restrict (Set.Ioi (0 : ℝ)))‖ ≤ (1 / (16 * δ ^ 2)) * ‖Complex.Gamma ((1 / 2 : ℂ) + (u : ℝ) * Complex.I) * (-(2 * (π : ℂ) * (δ : ℂ) * Complex.I)) ^ (-((1 / 2 : ℂ) + (u : ℝ) * Complex.I))‖ := by
    apply LEAF_error_integral_bound
  exact h₂

end LeanLab.HelfgottMajor.Decomp431a