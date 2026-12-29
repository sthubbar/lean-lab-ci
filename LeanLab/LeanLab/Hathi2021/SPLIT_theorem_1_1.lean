/-
Split of theorem_1_1 into two leaves: a weighted-count lower bound in the class
4 modulo 8 with twenty-nine powers of two, and the pointwise equivalence between
a positive weighted count and the existence of a representation with at most
twenty-nine powers of two.
-/
import LeanLab.Hathi2021.Statements

open Finset

namespace LeanLab.Hathi2021

/-- LEAF. Analytic lower bound step: for every sufficiently large `n` congruent
to `4` modulo `8`, the weighted count of tuples of four primes and at most
twenty-nine positive powers of two summing to `n` is strictly positive. -/
theorem fourSq_weighted_count_pos_fourMod8_v7q4 :
    ∃ N₀ : ℕ, ∀ n : ℕ, n % 8 = 4 → N₀ ≤ n →
      0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) := by
  sorry

/-- LEAF. Representation equivalence step: a positive weighted count of tuples
of four primes and at most twenty-nine positive powers of two summing to `n`
is equivalent to `n` being a sum of four prime squares and at most
twenty-nine powers of two. -/
theorem fourSq_weighted_count_pos_iff_v7q4 (n : ℕ) :
    0 < (∑ j ∈ Finset.range 30,
        ∑ x : (Fin 4 → Fin (n + 1)) × (Fin j → Fin (n + 1)),
          if (∀ i : Fin 4, (x.1 i).val.Prime) ∧
             (∀ i : Fin j, 1 ≤ (x.2 i).val) ∧
             n = (x.1 0).val ^ 2 + (x.1 1).val ^ 2 + (x.1 2).val ^ 2 +
                 (x.1 3).val ^ 2 + ∑ i : Fin j, 2 ^ (x.2 i).val
          then ∏ i : Fin 4, Real.log ((x.1 i).val : ℝ) else 0) ↔
      FourSqAtMost 29 n := by
  sorry

/-- Theorem 1.1 assembled from the two leaf steps. -/
theorem theorem_1_1_split : Theorem11 := by
  obtain ⟨N₀, hN⟩ := fourSq_weighted_count_pos_fourMod8_v7q4
  refine theorem11_of_fourMod8_29 ⟨N₀, fun n h8 hn => ?_⟩
  exact (fourSq_weighted_count_pos_iff_v7q4 n).mp (hN n h8 hn)

end LeanLab.Hathi2021
