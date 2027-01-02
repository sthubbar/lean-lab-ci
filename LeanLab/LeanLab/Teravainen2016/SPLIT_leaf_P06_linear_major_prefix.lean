import LeanLab.Teravainen2016.P06LinearMajor
import LeanLab.Teravainen2016.P06LinearMajorTools

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Quadratic mass estimate for the linear major-arc points. For fixed level exponent
bound `B`, there are a polynomial logarithmic exponent `M` and a nonnegative constant `E`
such that the sum over the dyadic window of the squared aggregate pointwise norm is bounded
by `E * X * (log X)^M`. This is the mass input to the finite interpolation step. -/
theorem leaf_P06_linear_major_quadratic_mass (B : ℕ) :
    ∃ M : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∑ j ∈ range X, (∑ d ∈ linArcModuli K X ρ, ‖linArcPoint K b X g d (X + j)‖) ^ 2 ≤
        E * X * Real.log X ^ M := by
  have h : False := by
    sorry
  exact False.elim h

/-- LEAF. Endpoint average estimate for the linear major-arc prefix norms. For every target
logarithmic saving `T`, there are a nonnegative constant `D` and a threshold `X₁` such that
the average over all prefix endpoints up to `X` of the aggregate modulus sum is bounded by
`D * X^2 / (log X)^T` under the convolution type, support and divisor hypotheses. This is
the arithmetic input to the finite interpolation step. -/
theorem leaf_P06_linear_major_endpoint_average (ρ σ : ℝ) (B T : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
        (∑ k ∈ range (X + 1), ∑ d ∈ linArcModuli K X ρ,
          ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖) ≤
          D * (X : ℝ) ^ 2 / Real.log X ^ T := by
  have h : False := by
    sorry
  exact False.elim h

/-- Assembly of the unweighted linear major-arc prefix estimate from the quadratic mass
leaf and the endpoint average leaf, using finite interpolation between the average and
every prefix endpoint. -/
theorem leaf_P06_linear_major_prefix_split (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (hσ : 3 < σ) (hσfour : σ < 4) (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) → ∀ k ≤ X,
        ∑ d ∈ linArcModuli K X ρ, ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖ ≤
          C * X / Real.log X ^ H := by
  obtain ⟨M, E, hE, X₀, hMass⟩ := leaf_P06_linear_major_quadratic_mass B
  obtain ⟨D, hD, X₁, hA⟩ := leaf_P06_linear_major_endpoint_average ρ σ B (M + 3 * H)
  let X₂ := ⌈Real.exp 1⌉₊
  refine ⟨D + Real.sqrt E, add_nonneg hD (Real.sqrt_nonneg _), max (max X₀ X₁) X₂, ?_⟩
  intro X hX K b hAmen hb hbK hK g hg hgs hgb k hk
  have hX01 : max X₀ X₁ ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp 1 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right (max X₀ X₁) X₂).trans hX)
  have hXpos : (0 : ℝ) < X := (Real.exp_pos 1).trans_le hXexp
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hXexp
  have hKpos : 0 < K := zero_lt_one.trans_le hAmen.1
  exact prefix_norm_le_of_average (linArcModuli K X ρ)
    (fun d j => linArcPoint K b X g d (X + j))
    (Nat.cast_pos.mp hXpos) hL hE M H
    (hMass X ((le_max_left _ _).trans hX01) K b hKpos hb hbK hK ρ
      (hρhalf.le.trans (by norm_num)) g hgb)
    (hA X ((le_max_right _ _).trans hX01) K b hAmen hb hbK hK g hg hgs hgb) hk

end P06
end LeanLab.Teravainen2016
