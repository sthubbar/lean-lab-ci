/-
SPLIT of `s208b_leaf_rough_long_32` for FREE-nv-1 task9689.

The argument on pages 20 and 21 first estimates the Dirichlet polynomial with von Mangoldt
weights by a contour shift. It then passes to prime weights and decomposes the rough polynomial
into prime products. Partial summation over the last prime and summation over the number of
prime factors give the square-root saving with every prescribed logarithmic power.

This new file isolates those three estimates as LEAF lemmas. The assembly has the exact target
statement and contains no sorry. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.S208bLemma32LongFactorSplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The contour estimate for the von Mangoldt polynomial. On every interval `(N, N']`
with `N' ≤ 2N`, its critical-line norm is bounded by `N^(1/2)` times every negative power of
`Real.log x`, uniformly in the modulus and height ranges. The lower cutoff on `N` supplies the
exponential saving on the vertical contour, while the residue and horizontal contours are
absorbed by the height lower cutoff. -/
theorem LEAF_f9689_vonMangoldt_contour {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: Removal of higher prime powers and partial summation in the logarithmic weight. If the
von Mangoldt polynomial has the contour bound above, then the unweighted prime polynomial on
the same intervals has the same square-root bound with a different constant and threshold.
Prime powers contribute only lower-order terms, and division by `Real.log p` is handled by
partial summation. -/
theorem LEAF_f9689_prime_from_vonMangoldt {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hΛ : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ n ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
              (1 : DirichletCharacter ℂ q) (n : ZMod q) /
              (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: The rough factorization and final partial summation. Assume the prime polynomial bound
on every admissible dyadic interval. Decompose a rough integer according to its ordered prime
factors, apply the assumed bound to the last prime, and sum the reciprocal square roots of the
possible cofactors. The resulting estimate for the rough polynomial has the same square-root
saving, with constants adjusted for the number of prime factors and the cofactor sum. -/
theorem LEAF_f9689_rough_from_prime {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hP : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ N N' : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ N → N < N' → N' ≤ 2 * N →
        N ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊N'⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ N < (n : ℝ) ∧ (n : ℝ) ≤ N'),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * N ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 →
        Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) →
        M ≤ u → u ≤ v → v ≤ 2 * M →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- Assembly of the rough long polynomial estimate from the three LEAF estimates. -/
theorem s208b_leaf_rough_long_32_F9689 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x → ∀ z M u v : ℝ, Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ z → z ≤ 2 * M + 1 → Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ M → M ≤ x ^ (11 / 20 + ε) → M ≤ u → u ≤ v → v ≤ 2 * M → ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) → ‖∑ m ∈ (Finset.range (⌊v⌋₊ + 1)).filter (fun n : ℕ => u < (n : ℝ) ∧ (n : ℝ) ≤ v), (upperRough m z : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ K * M ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  exact LEAF_f9689_rough_from_prime hε hε8
    (LEAF_f9689_prime_from_vonMangoldt hε hε8 (LEAF_f9689_vonMangoldt_contour hε hε8))

end LeanLab.BHP1997.DecompC165d
