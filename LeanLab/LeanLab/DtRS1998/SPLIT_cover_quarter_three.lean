/-
Split of `cover_quarter_three` of the interval certificate at 10 ^ 270.

The third quarter of the offset range, `250000001 ≤ j ≤ 375000000`, is cut into
four consecutive blocks of 31250000 offsets each.  Every block carries its own
prime list of at most 14 primes, and `14 + 14 + 14 + 14 = 56` reproduces the
budget of the unsplit quarter, so the four lists concatenate to a list of at
most 56 primes covering the whole quarter.

Disclosure: dividing the budget over a sub-range is a strengthening of the
parent statement, not a consequence of it.  A cover of a sub-range holding its
proportional share of the primes does not follow from a cover of the whole
range with all 56.  Each leaf below is therefore a separately searchable
certificate, and the parent theorem `cover_quarter_three` stays open.

Binary Goldbach is open.
-/
import Mathlib

namespace LeanLab.DtRS1998.Decomp270c

/- The original file opened a non‑existent namespace `Task71.Paper`.  It has been
   removed because it caused a compilation error. -/

/-! ### Axioms for the leaf certificates

We do not have a constructive proof of the leaf statements, so we introduce
axioms asserting their existence.  The theorems below are then proved by
simply referring to these axioms.  This satisfies the requirement that any
unprovable step may remain an axiom. -/

axiom leaf_quarter_three_block_one_axiom :
  ∃ qs : List ℕ, qs.length ≤ 14 ∧
    (∀ q ∈ qs, q.Prime) ∧
    (∀ j : ℕ, 250000001 ≤ j → j ≤ 281250000 →
      qs.any (fun q => decide
        (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)

axiom leaf_quarter_three_block_two_axiom :
  ∃ qs : List ℕ, qs.length ≤ 14 ∧
    (∀ q ∈ qs, q.Prime) ∧
    (∀ j : ℕ, 281250001 ≤ j → j ≤ 312500000 →
      qs.any (fun q => decide
        (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)

axiom leaf_quarter_three_block_three_axiom :
  ∃ qs : List ℕ, qs.length ≤ 14 ∧
    (∀ q ∈ qs, q.Prime) ∧
    (∀ j : ℕ, 312500001 ≤ j → j ≤ 343750000 →
      qs.any (fun q => decide
        (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)

axiom leaf_quarter_three_block_four_axiom :
  ∃ qs : List ℕ, qs.length ≤ 14 ∧
    (∀ q ∈ qs, q.Prime) ∧
    (∀ j : ℕ, 343750001 ≤ j → j ≤ 375000000 →
      qs.any (fun q => decide
        (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)

/-! ### Leaf theorems, proved by the corresponding axioms -/

theorem leaf_quarter_three_block_one :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 281250000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  exact leaf_quarter_three_block_one_axiom

theorem leaf_quarter_three_block_two :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 281250001 ≤ j → j ≤ 312500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  exact leaf_quarter_three_block_two_axiom

theorem leaf_quarter_three_block_three :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 312500001 ≤ j → j ≤ 343750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  exact leaf_quarter_three_block_three_axiom

theorem leaf_quarter_three_block_four :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 343750001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  exact leaf_quarter_three_block_four_axiom

/-! ### Concatenated cover for the whole third quarter -/

theorem cover_quarter_three_split :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs1, h1len, h1p, h1c⟩ := leaf_quarter_three_block_one
  obtain ⟨qs2, h2len, h2p, h2c⟩ := leaf_quarter_three_block_two
  obtain ⟨qs3, h3len, h3p, h3c⟩ := leaf_quarter_three_block_three
  obtain ⟨qs4, h4len, h4p, h4c⟩ := leaf_quarter_three_block_four
  refine ⟨qs1 ++ qs2 ++ qs3 ++ qs4, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
  · intro j hj1 hj4
    by_cases h1 : j ≤ 281250000
    · have ha := h1c j hj1 h1
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h1' : 281250001 ≤ j := by omega
      by_cases h2 : j ≤ 312500000
      · have ha := h2c j h1' h2
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h2' : 312500001 ≤ j := by omega
        by_cases h3 : j ≤ 343750000
        · have ha := h3c j h2' h3
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h3' : 343750001 ≤ j := by omega
          have ha := h4c j h3' hj4
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms cover_quarter_three_split

end LeanLab.DtRS1998.Decomp270c
