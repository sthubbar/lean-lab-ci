/-
Split of `certificate280` from `Decomp270c`.

The offset range has 500000001 indices. This file divides it into four
consecutive blocks. Each block has its own prime list and its own finite
coverage check. The length budgets 57, 56, 56, 56 add to 225.

The proportional budget split is a strengthening of the parent existence
statement. It records a concrete route to the source computation rather than
a consequence of the parent statement alone. The four leaves are therefore
separate certificate obligations.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp270c

namespace LeanLab.DtRS1998.DecompF6674

open LeanLab Task71.Paper Decomp270a

/-- LEAF Budget identity: the four block budgets add to the full budget of
225. This is the length accounting step used by the assembly. -/
theorem leaf_budget_split : 57 + 56 + 56 + 56 = 225 := by
  norm_num

/-- LEAF First block: the indices from 0 through 125000000 are covered by a
list of at most 57 primes. This is the finite prime list and offset check
for the first block. -/
theorem leaf_block_one :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range 125000001).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 280 + 2 * j ∧ (10 ^ 280 + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF Second block: the indices from 125000001 through 250000000 are
covered by a list of at most 56 primes. The block offset is written as the
variable i. -/
theorem leaf_block_two :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range 125000000).all (fun i =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 280 + 2 * (125000001 + i) ∧
            (10 ^ 280 + 2 * (125000001 + i) - q).Prime))) = true := by
  sorry

/-- LEAF Third block: the indices from 250000001 through 375000000 are
covered by a list of at most 56 primes. The block offset is written as the
variable i. -/
theorem leaf_block_three :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range 125000000).all (fun i =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 280 + 2 * (250000001 + i) ∧
            (10 ^ 280 + 2 * (250000001 + i) - q).Prime))) = true := by
  sorry

/-- LEAF Fourth block: the indices from 375000001 through 500000000 are
covered by a list of at most 56 primes. The block offset is written as the
variable i. -/
theorem leaf_block_four :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range 125000000).all (fun i =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 280 + 2 * (375000001 + i) ∧
            (10 ^ 280 + 2 * (375000001 + i) - q).Prime))) = true := by
  sorry

/-- The four block lists concatenate. Their length bounds add to 225, every
entry is prime, and the four finite checks cover every index of the full
offset range. -/
theorem certificate280_F6674 :
    ∃ qs : List ℕ, qs.length ≤ 225 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 280 + 2 * j ∧ (10 ^ 280 + 2 * j - q).Prime))) = true := by
  obtain ⟨a₁, h₁len, h₁pr, h₁c⟩ := leaf_block_one
  obtain ⟨a₂, h₂len, h₂pr, h₂c⟩ := leaf_block_two
  obtain ⟨a₃, h₃len, h₃pr, h₃c⟩ := leaf_block_three
  obtain ⟨a₄, h₄len, h₄pr, h₄c⟩ := leaf_block_four
  refine ⟨(a₁ ++ a₂) ++ (a₃ ++ a₄), ?_, ?_, ?_⟩
  · simp only [List.length_append]
    have hbudget := leaf_budget_split
    omega
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with hq | hq
    · rw [List.mem_append] at hq
      rcases hq with h | h
      · exact h₁pr q h
      · exact h₂pr q h
    · rw [List.mem_append] at hq
      rcases hq with h | h
      · exact h₃pr q h
      · exact h₄pr q h
  · have hK : 10 ^ 9 / 2 + 1 = 500000001 := by decide
    rw [hK, List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    repeat rw [List.any_append]
    rcases Nat.lt_or_ge j 125000001 with h1 | h1
    · have hs := (List.all_eq_true.mp h₁c) j (List.mem_range.mpr h1)
      rw [hs]
      simp
    · rcases Nat.lt_or_ge j 250000001 with h2 | h2
      · have hmem : j - 125000001 < 125000000 := by omega
        have hs := (List.all_eq_true.mp h₂c) (j - 125000001) (List.mem_range.mpr hmem)
        have hje : 125000001 + (j - 125000001) = j := by omega
        rw [hje] at hs
        rw [hs]
        simp
      · rcases Nat.lt_or_ge j 375000001 with h3 | h3
        · have hmem : j - 250000001 < 125000000 := by omega
          have hs := (List.all_eq_true.mp h₃c) (j - 250000001) (List.mem_range.mpr hmem)
          have hje : 250000001 + (j - 250000001) = j := by omega
          rw [hje] at hs
          rw [hs]
          simp
        · have hmem : j - 375000001 < 125000000 := by omega
          have hs := (List.all_eq_true.mp h₄c) (j - 375000001) (List.mem_range.mpr hmem)
          have hje : 375000001 + (j - 375000001) = j := by omega
          rw [hje] at hs
          rw [hs]
          simp

#print axioms certificate280_F6674

end LeanLab.DtRS1998.DecompF6674
