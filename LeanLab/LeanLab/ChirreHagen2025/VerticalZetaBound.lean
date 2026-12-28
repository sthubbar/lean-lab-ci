import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.Order

/-!
Chirre and Hagen, arXiv 2512.23534, page 4 after equation 2.5.
The Dirichlet series controls the norm on a vertical line in the half-plane of convergence.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.VerticalZetaBound

open ArithmeticFunction
open scoped ComplexOrder

/-- Page 4 after equation 2.5. In the half-plane of absolute convergence,
the norm of the zeta logarithmic derivative is bounded by its norm on the real axis
at the same real part. -/
theorem zeta_logDeriv_vertical_le (σ t : ℝ) (hσ : 1 < σ) :
    ‖deriv riemannZeta ((σ : ℂ) + t * Complex.I) / riemannZeta ((σ : ℂ) + t * Complex.I)‖ ≤
      ‖deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ := by
  let s : ℂ := (σ : ℂ) + t * Complex.I
  have hre : s.re = σ := by simp [s]
  have hs : 1 < s.re := by rwa [hre]
  have hx : 1 < (σ : ℂ).re := by simpa using hσ
  change ‖deriv riemannZeta s / riemannZeta s‖ ≤ _
  rw [← norm_neg (deriv riemannZeta s / riemannZeta s), ← neg_div,
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  rw [← norm_neg (deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)), ← neg_div,
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hx]
  let a : ℕ → ℂ := fun n => (vonMangoldt n : ℂ)
  change ‖LSeries a s‖ ≤ ‖LSeries a (σ : ℂ)‖
  have hterm (n : ℕ) : ‖LSeries.term a s n‖ = (LSeries.term a (σ : ℂ) n).re := by
    have ha : 0 ≤ a n := by
      change (0 : ℂ) ≤ (vonMangoldt n : ℂ)
      exact_mod_cast (show (0 : ℝ) ≤ vonMangoldt n from vonMangoldt_nonneg)
    have hnon : 0 ≤ LSeries.term a (σ : ℂ) n := LSeries.term_nonneg ha σ
    calc
      ‖LSeries.term a s n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
        simp only [LSeries.norm_term_eq, hre, Complex.ofReal_re]
      _ = (LSeries.term a (σ : ℂ) n).re := by
        simpa using (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hnon)).symm
  calc
    ‖LSeries a s‖ ≤ ∑' n, ‖LSeries.term a s n‖ :=
      norm_tsum_le_tsum_norm (LSeriesSummable_vonMangoldt hs).norm
    _ = (LSeries a (σ : ℂ)).re := by
      rw [LSeries, Complex.re_tsum (LSeriesSummable_vonMangoldt hx)]
      exact tsum_congr hterm
    _ ≤ ‖LSeries a (σ : ℂ)‖ := Complex.re_le_norm _

/-- Page 4 after equation 2.5, at the printed real part `sqrt 6 + 1/2`.
CONDITIONAL ON the numerical real-axis evaluation in the paper. -/
theorem zeta_logDeriv_re_sqrt_six_le (t : ℝ)
    (hreal : ‖deriv riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) /
      riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ)‖ ≤ 0.1739) :
    (deriv riemannZeta (((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) + t * Complex.I) /
      riemannZeta (((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) + t * Complex.I)).re ≤ 0.1739 := by
  have hsix : (1 / 2 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  exact (Complex.re_le_norm _).trans
    ((zeta_logDeriv_vertical_le _ t (by linarith)).trans hreal)

end LeanLab.ChirreHagen2025.VerticalZetaBound
