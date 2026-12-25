/- Job B1 unit 28: proof of upper_self_scaled_mean_square_of_distribution. AI wrote the Lean code. -/
/-
The target leaf `upper_self_scaled_mean_square_of_distribution` of
`LeanLab.BHP1997.SPLIT_upper_self_scaled_conditions` is FALSE as stated. This file proves its
negation, the exact statement with its implicit binders and both hypotheses, by the existing
sorry free lab refutation `upper_self_scaled_mean_square_of_distribution_false` of
`LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210`. Counterexample there: omega
identically zero, so the density is zero, epsilon one over two hundred million, and b1 the
balanced block sign family set to zero at k equal to zero. The divisor bound and the prefix
distribution clause hold, while the short window mean square clause fails. No wiring: a false
leaf cannot be closed. Goldbach is open.
-/
import LeanLab.BHP1997.Refute_upper_self_scaled_mean_square_210

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators

/-- Negation of the exact statement of `upper_self_scaled_mean_square_of_distribution`. -/
theorem upper_self_scaled_mean_square_of_distribution_b1_false :
    ¬ (∀ {ω : ℝ → ℝ} {ε : ℝ} {b1 : ℝ → ℕ → ℝ},
      (∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ)) →
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1 →
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε) b1) :=
  upper_self_scaled_mean_square_of_distribution_false

end LeanLab.BHP1997.Upper312Route
