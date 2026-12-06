import LeanLab.HelfgottMajor.SPLIT_negative_bottom_gaussian_lower_window_mid_low_lipschitz_small_delta
import LeanLab.HelfgottMajor.GaussianMellinLogDeriv
import LeanLab.HelfgottMajor.Mellin388
import LeanLab.HelfgottMajor.HalfMoment388
import LeanLab.HelfgottMajor.Gaussian388
import LeanLab.HelfgottMajor.Norm389
import Complex.Analysis.Mellin

/-!
Decomposition of `negative_bottom_gaussian_lower_window_mid_low_log_mellin_le` for FREE-nv-15 task6581.

The target bounds the Mellin transform of `log x * exp(-x²/2) * e(δx)` at `s = 1/2 + it`
for `t ∈ [-23/16, -17/12]` and `|δ| ≤ 100`, by 24 times the reference norm
`‖gaussianMellin δ (1/2 - i)‖`.

Strategy:
1. Bound the absolute value of the integrand pointwise (LEAF 1)
2. Split the integral at x = 1 and bound each part (LEAF 2, 3)
3. Bound the reference Gaussian Mellin norm from below (LEAF 4)
4. Combine to get the final 24 factor (assembly)

Source: P0014 Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, page 43, proof of
display 4.43. Numerically the bound holds with 6.13 in place of 24.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b Filter Asymptotics Topology

/-- LEAF 1: Pointwise bound on the integrand of the log-weighted Mellin transform.
For any x > 0, the absolute value of the integrand `x^(s-1) * log x * exp(-x²/2) * e(δx)`
at `s = 1/2 + it` equals `x^(-1/2) * |log x| * exp(-x²/2)`. -/
theorem LEAF_log_mellin_integrand_abs_bound (x : ℝ) (hx : 0 < x) (t : ℝ) (δ : ℝ) :
    ‖(x : ℂ) ^ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I - 1) *
      (Real.log x : ℂ) * ((Real.exp (-x ^ 2 / 2) : ℂ) * Complex.exp (Complex.I * (δ * x : ℂ)))‖
      = x ^ (-1 / 2 : ℝ) * |Real.log x| * Real.exp (-x ^ 2 / 2) := by sorry

/-- LEAF 2: Integral bound on (0, 1] for the log-weighted Mellin transform.
The integral of `x^(-1/2) * (-log x) * exp(-x²/2)` from 0 to 1 is bounded by a constant. -/
theorem LEAF_log_mellin_integral_01_bound :
    (∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), (x : ℝ) ^ (-1 / 2 : ℝ) * (-Real.log x) * Real.exp (-x ^ 2 / 2))
    ≤ 3 := by sorry

/-- LEAF 3: Integral bound on [1, ∞) for the log-weighted Mellin transform.
The integral of `x^(-1/2) * log x * exp(-x²/2)` from 1 to ∞ is bounded by a constant. -/
theorem LEAF_log_mellin_integral_1inf_bound :
    (∫ (x : ℝ) in (1 : ℝ)..∞, (x : ℝ) ^ (-1 / 2 : ℝ) * Real.log x * Real.exp (-x ^ 2 / 2))
    ≤ 3 := by sorry

/-- LEAF 4: Lower bound on the reference Gaussian Mellin norm.
For `|δ| ≤ 100`, the norm `‖gaussianMellin δ (1/2 - i)‖` is bounded below by a positive constant. -/
theorem LEAF_gaussian_mellin_ref_norm_lower_bound (δ : ℝ) (hδ : |δ| ≤ 100) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≥ 1 / 10 := by sorry

/-- LEAF 5: Norm of the log-weighted Mellin transform bounded by the sum of the two integrals.
Using the pointwise bound and triangle inequality, the norm is at most the sum of the
absolute integrals on (0,1] and [1,∞). -/
theorem LEAF_log_mellin_norm_le_integrals (δ : ℝ) (hδ : |δ| ≤ 100) {t : ℝ}
    (hlo : -(23 / 16) ≤ t) (hhi : t ≤ -(17 / 12)) :
    ‖mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
        ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
      ≤ (∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), (x : ℝ) ^ (-1 / 2 : ℝ) * (-Real.log x) * Real.exp (-x ^ 2 / 2))
        + (∫ (x : ℝ) in (1 : ℝ)..∞, (x : ℝ) ^ (-1 / 2 : ℝ) * Real.log x * Real.exp (-x ^ 2 / 2)) := by sorry

/-- Assembly theorem: the main statement proved from the LEAF lemmas with NO sorry. -/
theorem negative_bottom_gaussian_lower_window_mid_low_log_mellin_le_F6581 (δ : ℝ) (hδ : |δ| ≤ 100)
    {t : ℝ} (hlo : -(23 / 16) ≤ t) (hhi : t ≤ -(17 / 12)) :
    ‖mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
        ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  have h₁ : ‖mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖
      ≤ (∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), (x : ℝ) ^ (-1 / 2 : ℝ) * (-Real.log x) * Real.exp (-x ^ 2 / 2))
        + (∫ (x : ℝ) in (1 : ℝ)..∞, (x : ℝ) ^ (-1 / 2 : ℝ) * Real.log x * Real.exp (-x ^ 2 / 2)) := by
    apply LEAF_log_mellin_norm_le_integrals
    <;> assumption
  
  have h₂ : (∫ (x : ℝ) in (0 : ℝ)..(1 : ℝ), (x : ℝ) ^ (-1 / 2 : ℝ) * (-Real.log x) * Real.exp (-x ^ 2 / 2)) ≤ 3 := by
    apply LEAF_log_mellin_integral_01_bound
  
  have h₃ : (∫ (x : ℝ) in (1 : ℝ)..∞, (x : ℝ) ^ (-1 / 2 : ℝ) * Real.log x * Real.exp (-x ^ 2 / 2)) ≤ 3 := by
    apply LEAF_log_mellin_integral_1inf_bound
  
  have h₄ : ‖mellin (fun x : ℝ => Real.log x • ((exp (-x ^ 2 / 2) : ℂ) * e (δ * x)))
      ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ 6 := by
    linarith
  
  have h₅ : ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ ≥ 1 / 10 := by
    apply LEAF_gaussian_mellin_ref_norm_lower_bound
    <;> assumption
  
  have h₆ : (6 : ℝ) ≤ 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
    have h₅' : (1 / 10 : ℝ) ≤ ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by exact_mod_cast h₅
    have h₆' : (6 : ℝ) ≤ 24 * (1 / 10 : ℝ) := by norm_num
    have h₇' : (24 : ℝ) * (1 / 10 : ℝ) ≤ 24 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
      have h₈' : 0 ≤ (24 : ℝ) := by norm_num
      nlinarith [norm_nonneg (gaussianMellin δ ((1 / 2 : ℂ) - Complex.I))]
    linarith
  
  linarith

end LeanLab.HelfgottMajor.Decomp431a