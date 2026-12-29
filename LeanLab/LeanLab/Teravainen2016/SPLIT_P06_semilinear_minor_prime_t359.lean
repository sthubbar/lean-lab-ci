/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 41 to 43.
Split of `leaf_P06_semilinear_minor_prime` into four self-contained leaves:
1. Reindexing and discrete Abel summation to von Mangoldt sums (EASY).
2. Vaughan's identity and dyadic decomposition into Type I and Type II sums (MEDIUM).
3. Type I minor-arc Bombieri-Vinogradov estimate (MEDIUM).
4. Type II minor-arc Bombieri-Vinogradov estimate (MEDIUM).
AI wrote the Lean code. Goldbach is open.
-/

import LeanLab.Teravainen2016.P06Hypotheses

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. EASY. Step 1 of `leaf_P06_semilinear_minor_prime`, Section 10.4, page 41.
Reindex `m ↦ K * m + c₁` from `win X` to `Ico (K * X) (2 * K * X)`, replace the prime
indicator by `Λ(n) / log n` up to proper prime powers, and apply discrete Abel summation
for `1 / log n` swapped with the outer sum over moduli `d ∈ S`. -/
theorem leaf_semArcPrime_to_vonMangoldt_t359 (K c₁ : ℤ) (X : ℕ) (ξ : ℝ) (S : Finset ℕ)
    (B_max : ℝ) (hK : 1 ≤ K) (hc₀ : 0 ≤ c₁) (hcK : c₁ < K) (hX : 3 ≤ X) (hB : 0 ≤ B_max)
    (hBound : ∀ t ∈ Finset.Icc (K.toNat * X) (2 * (K.toNat * X)),
      ∑ d ∈ S, ‖∑ n ∈ (Finset.Ico (K.toNat * X) t).filter
        (fun n : ℕ => (n : ℤ) ≡ c₁ [ZMOD K] ∧ (d : ℤ) ∣ (n : ℤ) - 1),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eC (ξ / (K : ℝ) * (n : ℝ))‖ ≤ B_max) :
    ∑ d ∈ S, ‖∑ n ∈ (win X).filter (fun n : ℕ =>
        (K * (n : ℤ) + c₁).toNat.Prime ∧ (d : ℤ) ∣ K * (n : ℤ) + c₁ - 1),
        eC (ξ * (n : ℝ))‖ ≤
      B_max / Real.log ((K.toNat * X : ℕ) : ℝ) +
        (S.card : ℝ) * (((Finset.Ico (K.toNat * X) (2 * (K.toNat * X))).filter
          (fun n : ℕ => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)).card : ℝ) := by
  sorry

/-- LEAF. MEDIUM. Step 2 of `leaf_P06_semilinear_minor_prime`, Section 10.4, page 41.
Vaughan's identity with cutoff `U = ⌈A^{1/3}⌉₊` and dyadic decomposition reduces the
von Mangoldt exponential sum over `Ico A t` (summed over moduli `d ∈ S`) to dyadic
Type I sums (`1 ≤ M ≤ 2 A^{1/3}`) and Type II sums (`A^{1/2} / 2 ≤ M ≤ 2 A^{2/3}`). -/
theorem leaf_vaughan_minor_decomp_t359 (A : ℕ) (K c₁ : ℤ) (θ : ℝ) (S : Finset ℕ)
    (t : ℕ) (B₁ B₂ : ℝ) (hA : 27 ≤ A) (htlo : A ≤ t) (hthi : t ≤ 2 * A)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hTypeI : ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ 2 * (A : ℝ) ^ ((1 : ℝ) / 3) →
      ∀ s ∈ Finset.Icc A (2 * A),
      ∀ αSeq : ℕ → ℂ, (∀ m, ‖αSeq m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (Real.log m + 1)) →
        ∑ d ∈ S, ‖∑ p ∈ (Finset.Ico M (2 * M) ×ˢ Finset.range (2 * A + 1)).filter
          (fun p : ℕ × ℕ => A ≤ p.1 * p.2 ∧ p.1 * p.2 < s ∧
            ((p.1 * p.2 : ℕ) : ℤ) ≡ c₁ [ZMOD K] ∧ (d : ℤ) ∣ ((p.1 * p.2 : ℕ) : ℤ) - 1),
          αSeq p.1 * eC (θ * ((p.1 * p.2 : ℕ) : ℝ))‖ ≤ B₁)
    (hTypeII : ∀ M : ℕ, (A : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (M : ℝ) →
      (M : ℝ) ≤ 2 * (A : ℝ) ^ ((2 : ℝ) / 3) →
      ∀ s ∈ Finset.Icc A (2 * A),
      ∀ αSeq βSeq : ℕ → ℂ,
        (∀ m, ‖αSeq m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (Real.log m + 1)) →
        (∀ n, ‖βSeq n‖ ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (Real.log n + 1)) →
        ∑ d ∈ S, ‖∑ p ∈ (Finset.Ico M (2 * M) ×ˢ Finset.range (2 * A + 1)).filter
          (fun p : ℕ × ℕ => A ≤ p.1 * p.2 ∧ p.1 * p.2 < s ∧
            ((p.1 * p.2 : ℕ) : ℤ) ≡ c₁ [ZMOD K] ∧ (d : ℤ) ∣ ((p.1 * p.2 : ℕ) : ℤ) - 1),
          αSeq p.1 * βSeq p.2 * eC (θ * ((p.1 * p.2 : ℕ) : ℝ))‖ ≤ B₂) :
    ∑ d ∈ S, ‖∑ n ∈ (Finset.Ico A t).filter
        (fun n : ℕ => (n : ℤ) ≡ c₁ [ZMOD K] ∧ (d : ℤ) ∣ (n : ℤ) - 1),
        (ArithmeticFunction.vonMangoldt n : ℂ) * eC (θ * (n : ℝ))‖
      ≤ 100 * (Real.log (2 * (A : ℝ)) + 1) ^ 2 * (B₁ + B₂) := by
  sorry

/-- LEAF. MEDIUM. Step 3 of `leaf_P06_semilinear_minor_prime`, Section 10.4, page 42.
Type I minor-arc Bombieri-Vinogradov bound (via Lemma 8.1) for dyadic Type I sums with
`1 ≤ M ≤ 2 (K X)^{1/3}`, summed over the lower semilinear sieve moduli of level
`X^{3/7 - 10ε}` and sifting parameter `X^{1/(3 + ε)}`. -/
theorem leaf_P06_semilinear_minor_typeI_t359 :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, 0 ≤ Cst ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ 2 * ((((Q : ℤ) * WW J w).toNat * X : ℕ) : ℝ) ^ ((1 : ℝ) / 3) →
    ∀ s ∈ Finset.Icc (((Q : ℤ) * WW J w).toNat * X) (2 * (((Q : ℤ) * WW J w).toNat * X)),
    ∀ αSeq : ℕ → ℂ, (∀ m, ‖αSeq m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (Real.log m + 1)) →
      ∑ d ∈ (Finset.range (⌊(X : ℝ) ^ (3 / 7 - 10 * ε)⌋₊ + 1)).filter (fun d : ℕ =>
          SemilinearSupport false ((X : ℝ) ^ (3 / 7 - 10 * ε)) ((X : ℝ) ^ (1 / (3 + ε))) d ∧
            IsCoprime (d : ℤ) ((Q : ℤ) * WW J w)),
        ‖∑ p ∈ (Finset.Ico M (2 * M) ×ˢ
            Finset.range (2 * (((Q : ℤ) * WW J w).toNat * X) + 1)).filter
          (fun p : ℕ × ℕ => ((Q : ℤ) * WW J w).toNat * X ≤ p.1 * p.2 ∧ p.1 * p.2 < s ∧
            ((p.1 * p.2 : ℕ) : ℤ) ≡ WW J w * c₀ + b [ZMOD (Q : ℤ) * WW J w] ∧
            (d : ℤ) ∣ ((p.1 * p.2 : ℕ) : ℤ) - 1),
          αSeq p.1 * eC ((-((Q : ℝ) * α)) / (((Q : ℤ) * WW J w : ℤ) : ℝ) *
            ((p.1 * p.2 : ℕ) : ℝ))‖
        ≤ Cst * X / Real.log X ^ 202 := by
  sorry

/-- LEAF. MEDIUM. Step 4 of `leaf_P06_semilinear_minor_prime`, Section 10.4, pages 42 to 43.
Type II minor-arc Bombieri-Vinogradov bound (via Lemma 9.2 and Lemma 8.2 in Cases 1, 2, 3)
for dyadic Type II sums with `(K X)^{1/2} / 2 ≤ M ≤ 2 (K X)^{2/3}`, summed over the lower
semilinear sieve moduli of level `X^{3/7 - 10ε}` and sifting parameter `X^{1/(3 + ε)}`. -/
theorem leaf_P06_semilinear_minor_typeII_t359 :
  ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → ∀ Cc : ℕ, ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A →
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∃ Cst : ℝ, 0 ≤ Cst ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ Q : ℕ, 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
    ∀ X : ℕ, N ≤ 3 * Q * (X + 1) → 3 * Q * X ≤ N + 3 * Q →
    ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ c₀ ∈ QRes Q (WW J w) b,
    ∀ α : ℝ, FreqAdapted false α (WW J w) N A (A * (3 * Cc) ^ Cc) Q →
    ∀ M : ℕ, ((((Q : ℤ) * WW J w).toNat * X : ℕ) : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (M : ℝ) →
      (M : ℝ) ≤ 2 * ((((Q : ℤ) * WW J w).toNat * X : ℕ) : ℝ) ^ ((2 : ℝ) / 3) →
    ∀ s ∈ Finset.Icc (((Q : ℤ) * WW J w).toNat * X) (2 * (((Q : ℤ) * WW J w).toNat * X)),
    ∀ αSeq βSeq : ℕ → ℂ,
      (∀ m, ‖αSeq m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * (Real.log m + 1)) →
      (∀ n, ‖βSeq n‖ ≤ ((Nat.divisors n).card : ℝ) ^ 2 * (Real.log n + 1)) →
      ∑ d ∈ (Finset.range (⌊(X : ℝ) ^ (3 / 7 - 10 * ε)⌋₊ + 1)).filter (fun d : ℕ =>
          SemilinearSupport false ((X : ℝ) ^ (3 / 7 - 10 * ε)) ((X : ℝ) ^ (1 / (3 + ε))) d ∧
            IsCoprime (d : ℤ) ((Q : ℤ) * WW J w)),
        ‖∑ p ∈ (Finset.Ico M (2 * M) ×ˢ
            Finset.range (2 * (((Q : ℤ) * WW J w).toNat * X) + 1)).filter
          (fun p : ℕ × ℕ => ((Q : ℤ) * WW J w).toNat * X ≤ p.1 * p.2 ∧ p.1 * p.2 < s ∧
            ((p.1 * p.2 : ℕ) : ℤ) ≡ WW J w * c₀ + b [ZMOD (Q : ℤ) * WW J w] ∧
            (d : ℤ) ∣ ((p.1 * p.2 : ℕ) : ℤ) - 1),
          αSeq p.1 * βSeq p.2 *
            eC ((-((Q : ℝ) * α)) / (((Q : ℤ) * WW J w : ℤ) : ℝ) * ((p.1 * p.2 : ℕ) : ℝ))‖
        ≤ Cst * X / Real.log X ^ 202 := by
  sorry

end P06
end LeanLab.Teravainen2016
