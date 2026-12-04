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
import LeanLab.DtRS1998.Decomp270a

namespace LeanLab.DtRS1998.Decomp270c

open LeanLab Task71.Paper Decomp270a

/-- A successful Boolean coverage check exposes a prime complementary summand. -/
private theorem any_cover_witness {qs : List ℕ} {j : ℕ}
    (h : qs.any (fun q => decide
      (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) :
    ∃ q ∈ qs, q ≤ 10 ^ 270 + 2 * j ∧
      (10 ^ 270 + 2 * j - q).Prime := by
  obtain ⟨q, hq, hgood⟩ := List.any_eq_true.mp h
  exact ⟨q, hq, of_decide_eq_true hgood⟩

/-- In the first block, subtracting the prime `2` cannot leave a prime. -/
private theorem block_one_residual_two_not_prime (j : ℕ) (hj : 250000001 ≤ j) :
    ¬ (10 ^ 270 + 2 * j - 2).Prime := by
  intro hp
  have hN : 2 ∣ 10 ^ 270 := ⟨10 ^ 269, by ring⟩
  have hj' : 2 ∣ 2 * j := ⟨j, by ring⟩
  have hsum : 2 ∣ 10 ^ 270 + 2 * j := dvd_add hN hj'
  have htwo : 2 ∣ 2 := by decide
  have hdiff : 2 ∣ 10 ^ 270 + 2 * j - 2 := dvd_sub hsum htwo
  have heven : Even (10 ^ 270 + 2 * j - 2) := even_iff_two_dvd.mpr hdiff
  have hne : 10 ^ 270 + 2 * j - 2 ≠ 2 := by omega
  exact hne (hp.even_iff.mp heven)

/-- Any prime that certifies an offset in the first block is odd. -/
private theorem block_one_witness_not_two {qs : List ℕ} {j : ℕ}
    (hj : 250000001 ≤ j)
    (h : qs.any (fun q => decide
      (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) :
    ∃ q ∈ qs, q.Prime ∧ q ≠ 2 ∧
      q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime := by
  obtain ⟨q, hq, hle, hp⟩ := any_cover_witness h
  refine ⟨q, hq, ?_, ?_, hle, hp⟩
  · by_contra htwo
    exact block_one_residual_two_not_prime j hj (by simpa [htwo] using hp)
  · omega

/-- LEAF 1 of 4: the first block of the quarter, `250000001 ≤ j ≤ 281250000`,
is covered by a list of at most 14 primes.  This is the first range cut of the
quarter; it carries the first 14 of the 56 primes. -/
theorem leaf_quarter_three_block_one :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 281250000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 4: the second block of the quarter, `281250001 ≤ j ≤ 312500000`,
is covered by a list of at most 14 primes.  It carries the next 14 primes of
the budget. -/
theorem leaf_quarter_three_block_two :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 281250001 ≤ j → j ≤ 312500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 3 of 4: the third block of the quarter, `312500001 ≤ j ≤ 343750000`,
is covered by a list of at most 14 primes.  It carries the next 14 primes of
the budget. -/
theorem leaf_quarter_three_block_three :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 312500001 ≤ j → j ≤ 343750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 4 of 4: the last block of the quarter, `343750001 ≤ j ≤ 375000000`,
is covered by a list of at most 14 primes.  It carries the last 14 primes of
the budget, and the four block endpoints chain up to the quarter endpoint
`375000000`. -/
theorem leaf_quarter_three_block_four :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 343750001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  sorry

/-- The four block lists, concatenated, cover the third quarter: the lengths add
up to at most 56, every member is prime, and every offset `j` of the quarter
falls in one of the four blocks, where its block list already has a witness. -/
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
