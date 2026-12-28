/-
Leaves of P06LinearMajor.leaf_P06_linear_major_prefix, split from Section 10.3
of Teräväinen, arXiv:1611.08585v2, pages 39 to 40 (Mathematika 64, pages 60 to 62).
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. MEDIUM. Step 1 of leaf_P06_linear_major_prefix, Section 10.3 page 61:
Prime Number Theorem and Riemann-sum comparison replacing the discrete reciprocal-logarithm
sum over `n ∈ Ico X (X + k)` by the prime count in the corresponding interval for `ℓ * p + 1`,
uniformly in `1 ≤ K ≤ (log X)^B`, `0 ≤ b < K`, `1 ≤ ℓ ≤ X^(9/10)` and `k ≤ X`. -/
theorem leaf_P06_linear_major_pnt_model_t357 (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ ⌊(X : ℝ) ^ ((9 : ℝ) / 10)⌋₊ → ∀ k ≤ X,
        |(((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
            p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
              (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℝ) -
          (K : ℝ) * ∑ n ∈ Ico X (X + k),
            1 / ((ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ))| ≤
          C * (K : ℝ) * X / ((ℓ : ℝ) * Real.log X ^ H) := by
  sorry

/-- LEAF. EASY. Step 2 of leaf_P06_linear_major_prefix, Section 10.3 pages 61 to 62:
Inserting the coprimality constraint `Nat.Coprime ((ℓ / δ) * p) ((K.natAbs / δ) * d)` into
the prime-count model drops only primes `p ∣ d` once `K < p`, contributing a power-saving
error after averaging over `d ∈ linArcModuli K X ρ` and `ℓ ∈ linArcScales K b X d`. -/
theorem leaf_P06_linear_major_coprime_insert_t357 (ρ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∀ k ≤ X,
        ∑ d ∈ linArcModuli K X ρ,
          ‖∑ ℓ ∈ linArcScales K b X d, g ℓ *
            ((((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
              ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                  p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                    (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
                    Nat.Coprime ((ℓ / Int.gcd (b - 1) K) * p)
                      ((K.natAbs / Int.gcd (b - 1) K) * d))).card : ℂ) -
                (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                  p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                    (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b)).card : ℂ)))‖ ≤
          C * X / Real.log X ^ H := by
  sorry

/-- LEAF. MEDIUM. Step 3 of leaf_P06_linear_major_prefix, Section 10.3 page 62 display 10.10:
Bombieri-Vinogradov estimate for convolutions of a ConvType sequence `g` with primes in
reduced residue classes `((ℓ / δ) * p ≡ c d [ZMOD (K / δ) * d])`, averaged over linear sieve
moduli `d ∈ linArcModuli K X ρ` with `ρ < 1/2`. -/
theorem leaf_P06_linear_major_bv_conv_t357 (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2)
    (hσ : 3 < σ) (hσfour : σ < 4) (B H : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ ((Nat.divisors ℓ).card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∀ c : ℕ → ℤ,
      (∀ d ∈ linArcModuli K X ρ, IsCoprime (c d) ((K / (Int.gcd (b - 1) K : ℤ)) * d)) →
      ∀ k ≤ X,
        ∑ d ∈ linArcModuli K X ρ,
          ‖∑ ℓ ∈ linArcScales K b X d, g ℓ *
            ((((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                  (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
                  (((ℓ / Int.gcd (b - 1) K : ℕ) : ℤ) * p ≡ c d
                    [ZMOD (K / (Int.gcd (b - 1) K : ℤ)) * d]))).card : ℂ) -
              (((1 : ℝ) / (Nat.totient ((K.natAbs / Int.gcd (b - 1) K) * d) : ℝ) : ℝ) : ℂ) *
                (((Ico 1 (2 * K.natAbs * X + K.natAbs)).filter (fun p : ℕ =>
                    p.Prime ∧ K * (X : ℤ) + b ≤ (ℓ : ℤ) * p + 1 ∧
                      (ℓ : ℤ) * p + 1 < K * ((X + k : ℕ) : ℤ) + b ∧
                      Nat.Coprime ((ℓ / Int.gcd (b - 1) K) * p)
                        ((K.natAbs / Int.gcd (b - 1) K) * d))).card : ℂ))‖ ≤
          C * X / Real.log X ^ H := by
  sorry

end P06
end LeanLab.Teravainen2016
