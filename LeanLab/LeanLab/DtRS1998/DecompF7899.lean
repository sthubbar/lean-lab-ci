/-
SPLIT of `table2_row_26` from Decomp500a.

The row asks for at most 226 primes covering the 500000001 even offsets
from 10^260 through 10^260 + 10^9. The index range is cut into four
consecutive blocks. Their list budgets are 57, 57, 56 and 56. The assembly
concatenates the four lists and combines the four finite coverage checks.
It does not use the open parent theorem.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp500a

namespace LeanLab.DtRS1998.DecompF7899

open LeanLab Task71.Paper Decomp500a

/-- LEAF: The four block budgets add exactly to the row budget 226. -/
theorem leaf_budget_split : 57 + 57 + 56 + 56 = 226 := by
  norm_num

/-- LEAF: The offset domain size is 500000001, with indices from zero
through 500000000 inclusive. -/
theorem leaf_index_count : 10 ^ 9 / 2 + 1 = 500000001 := by
  norm_num

/-- LEAF: First coverage block. One list of at most 57 primes covers every
offset 10^260 + 2*j for j below 125000001. This is the first quarter of the
index domain and carries only its own share of the total list budget. -/
theorem leaf_block0 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF: Second coverage block. One list of at most 57 primes covers every
offset 10^260 + 2*j for 125000001 ≤ j < 250000001. This is the second
quarter of the index domain and carries only its own list budget. -/
theorem leaf_block1 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF: Third coverage block. One list of at most 56 primes covers every
offset 10^260 + 2*j for 250000001 ≤ j < 375000001. This is the third
quarter of the index domain and carries only its own list budget. -/
theorem leaf_block2 :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF: Fourth coverage block. One list of at most 56 primes covers every
offset 10^260 + 2*j for 375000001 ≤ j < 500000001. This is the last quarter
of the index domain and carries only its own list budget. -/
theorem leaf_block3 :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true) := by
  sorry

#eval decide (57 + 57 + 56 + 56 = 226)
#eval decide (10 ^ 9 / 2 + 1 = 500000001)

/-- Assembly of the four block certificates. The length bounds add to 226,
primality is inherited entry by entry, and the four cases exhaust the full
index range. There is no sorry in this proof. -/
theorem table2_row_26_F7899 : ∃ qs : List ℕ, qs.length ≤ 226 ∧ (∀ q ∈ qs, q.Prime) ∧ (List.range (10 ^ 9 / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime))) = true := by
  obtain ⟨qs0, h0len, h0p, h0c⟩ := leaf_block0
  obtain ⟨qs1, h1len, h1p, h1c⟩ := leaf_block1
  obtain ⟨qs2, h2len, h2p, h2c⟩ := leaf_block2
  obtain ⟨qs3, h3len, h3p, h3c⟩ := leaf_block3
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_, ?_⟩
  · rw [← leaf_budget_split]
    simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · rw [leaf_index_count, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [List.any_append, List.any_append, List.any_append]
    by_cases h0 : j < 125000001
    · rw [h0c j h0]
      simp
    · have h0' : 125000001 ≤ j := by omega
      by_cases h1 : j < 250000001
      · rw [h1c j h0' h1]
        simp
      · have h1' : 250000001 ≤ j := by omega
        by_cases h2 : j < 375000001
        · rw [h2c j h1' h2]
          simp
        · have h2' : 375000001 ≤ j := by omega
          rw [h3c j h2' hj]
          simp

#print axioms table2_row_26_F7899

end LeanLab.DtRS1998.DecompF7899
