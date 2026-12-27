/-
Teräväinen, arXiv:1611.08585v2, Section 10.5, pages 43 to 44.
Split leaves for the minor-arc linear model and prime convolution estimates.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. EASY. Step 1 of the linear minor-arc model bound: lower bound on the
distance of `-Q α` to an integer from the minor-arc frequency hypothesis.
Follows from `FreqAdapted false` and the non-divisibility argument in
`reciprocal_log_semilinear_minor_arc`. -/
theorem leaf_P06_minor_dist_lower_t352 {W : ℤ} {N Q A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hN : 2 ≤ N) (hQ : 1 ≤ Q) (hQlog : (Q : ℝ) ≤ Real.log N ^ B)
    (hWA : (W : ℝ) < Real.log N ^ A)
    (hNbig : 2 * (W : ℝ) * Real.log N ^ (101 * B) ≤ (N : ℝ))
    (hfreq : FreqAdapted false α W N A B Q) :
    0 < distInt (-((Q : ℝ) * α)) ∧
      1 / (2 * distInt (-((Q : ℝ) * α))) ≤ (N : ℝ) / Real.log N ^ (100 * B) := by
  sorry

/-- LEAF. EASY. Step 2 of the linear minor-arc model bound: partial summation
estimate for the reciprocal-logarithm exponential sum over `win X` using
`antitone_weighted_additive_sum_le`. -/
theorem leaf_P06_linArcDenominator_sum_le_t352 {K : ℤ} {X ℓ : ℕ} {ξ : ℝ}
    (hK : 1 ≤ K) (hX : 1 ≤ X) (hℓ : 1 ≤ ℓ) (hRatio : 2 * (ℓ : ℤ) ≤ K * (X : ℤ))
    (hξ : 0 < distInt ξ) :
    ‖∑ n ∈ win X, eC (ξ * n) / linArcDenominator K ℓ n‖ ≤
      1 / ((ℓ : ℝ) * Real.log ((K : ℝ) * X / ℓ) * (2 * distInt ξ)) := by
  sorry

/-- LEAF. MEDIUM. Step 3 of the linear minor-arc model bound: weighted divisor
sum bound for a convolution-type sequence `g` over `1 ≤ ℓ ≤ X^{9/10}`.
Follows from `convType_support_and_bound` and the five-step squaring bound
for `∑_{ℓ ≤ Y} τ(ℓ)^5 / ℓ`. -/
theorem leaf_P06_convType_weighted_sum_le_t352 {X : ℕ} {σ : ℝ} {g : ℕ → ℂ}
    (hX : 2 ≤ X) (hσ : 0 < σ) (hg : ConvType X σ g) :
    ∑ ℓ ∈ Icc 1 ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊, ‖g ℓ‖ / (ℓ : ℝ) ≤
      (1 + Real.log X) ^ 34 := by
  sorry

/-- LEAF. EASY. Step 4 of the linear minor-arc model bound: sum of the norms of
`linArcModelCoeff K c d` over `d ∈ linArcModuli K X ρ`.
Follows from `LeanLab.PNTPort.BV.sum_inv_totient_le` and `1 ≤ φ(K / δ)`. -/
theorem leaf_P06_linArcModelCoeff_sum_le_t352 :
    ∃ C : ℝ, 0 < C ∧ ∀ K c : ℤ, 1 ≤ K → ∀ X : ℕ, 1 ≤ X → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      ∑ d ∈ linArcModuli K X ρ, ‖linArcModelCoeff K c d‖ ≤
        C * (K : ℝ) * (1 + Real.log X) := by
  sorry

/-- LEAF. EASY. Step 1 of the linear minor-arc prime estimate: replace the
minor-arc phase `-Q α` by a frequency `θ` meeting the inverse-square
approximation `|θ - K a / q| ≤ 1 / (K q)^2` with a uniform pointwise error on
`win X`, using `display71_minor_arc_phase_choice`. -/
theorem leaf_P06_minor_phase_approx_t352 {W : ℤ} {N Q X A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hQ : 1 ≤ Q) (hX : 2 ≤ X) (h3QN : 3 * Q ≤ N)
    (hXhi : 3 * Q * X ≤ N + 3 * Q)
    (hfreq : FreqAdapted false α W N A B Q) :
    ∃ a : ℤ, ∃ q : ℕ, ∃ θ : ℝ,
      IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧ (q : ℝ) ≤ N / Real.log N ^ (100 * B) ∧
      Real.log N ^ A ≤ (q : ℝ) / (Nat.gcd q (Q ^ 2) : ℝ) ∧
      |θ - ((Q : ℝ) * W) * a / q| ≤ 1 / (((Q : ℝ) * W) * q) ^ 2 ∧
      ∀ m ∈ win X,
        ‖eC (-((Q : ℝ) * α) * m) - eC (θ * m)‖ ≤
          4 * Real.pi * ((W : ℝ) * Real.log N ^ (100 * B)) ^ 2 *
            ((Q : ℝ) * W) ^ 2 / X := by
  sorry

/-- LEAF. EASY. Step 2 of the linear minor-arc prime estimate: perturbation bound
for the linear prime convolution sum when the phase sequence changes by at most
`δ` on `win X`. Follows from `convType_support_and_bound` and the divisor bound
`τ(m) ≤ C m^{1/16}`. -/
theorem leaf_P06_linArcPrime_perturb_le_t352 :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ K c : ℤ, 1 ≤ K → 0 ≤ c → c < K →
      ∀ ρ σ : ℝ, 0 ≤ ρ → ρ ≤ 1 / 2 → 3 < σ → σ < 4 →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      ∀ u₁ u₂ : ℕ → ℂ, ∀ δ : ℝ, 0 ≤ δ → (∀ m ∈ win X, ‖u₁ m - u₂ m‖ ≤ δ) →
        ∑ d ∈ linArcModuli K X ρ,
          ‖(∑ ℓ ∈ linArcScales K c X d,
              g ℓ * ∑ n ∈ linArcPrimeIndices K c X ℓ d, u₁ n) -
            (∑ ℓ ∈ linArcScales K c X d,
              g ℓ * ∑ n ∈ linArcPrimeIndices K c X ℓ d, u₂ n)‖ ≤
          C * δ * ((K : ℝ) * (X : ℝ)) ^ ((3 : ℝ) / 2) := by
  sorry

/-- LEAF. MEDIUM. Step 3 of the linear minor-arc prime estimate: core Type II
bilinear prime convolution bound of Section 10.5, pages 43 to 44, for a
frequency `θ` already satisfying the inverse-square minor-arc approximation.
Uses `upper_linear_factorization` and the Type II square expansion. -/
theorem leaf_P06_linear_minor_prime_typeII_t352 :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ H : ℕ, ∃ A₀ : ℕ,
      ∃ Cst : ℝ, 0 ≤ Cst ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K c : ℤ, 1 ≤ K → (K : ℝ) ≤ (X : ℝ) ^ (ε / 100) → 0 ≤ c → c < K → Amenable K c →
      ∀ a : ℤ, ∀ q : ℕ, ∀ θ : ℝ,
        IsCoprime a (q : ℤ) → 1 ≤ q →
        Real.log X ^ A₀ ≤ (q : ℝ) / (Nat.gcd q (K.natAbs ^ 2) : ℝ) →
        (K : ℝ) ^ 4 * (q : ℝ) ≤ (X : ℝ) / Real.log X ^ A₀ →
        |θ - (K : ℝ) * a / q| ≤ 1 / ((K : ℝ) * q) ^ 2 →
      ∀ g : ℕ → ℂ, ConvType X (3 + ε) g →
        ∑ d ∈ linArcModuli K X (1 / 2 - 10 * ε),
          ‖∑ ℓ ∈ linArcScales K c X d,
            g ℓ * ∑ n ∈ linArcPrimeIndices K c X ℓ d, eC (θ * n)‖ ≤
          Cst * X / Real.log X ^ H := by
  sorry

end P06
end LeanLab.Teravainen2016
