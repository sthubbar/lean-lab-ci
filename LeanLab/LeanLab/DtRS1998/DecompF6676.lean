/-
Split of `cray_high_blocks` of Decomp270e, the high CRAY block family at 9 * 10 ^ 13.

The index range 0 <= j < 500000001 (10 ^ 9 / 2 + 1 = 500000001 offsets) is cut into
four consecutive sub blocks, each carrying its own prime list:

  block 0: 0 <= j < 125000001        (125000001 indices)
  block 1: 125000001 <= j < 250000001 (125000000 indices)
  block 2: 250000001 <= j < 375000001 (125000000 indices)
  block 3: 375000001 <= j < 500000001 (125000000 indices)

The four lists concatenate to a list covering the whole block for each k < 10000.
Each leaf is a finite check on one sub block for all k < 10000, so each leaf is
strictly easier than the target. No leaf restates the target or assumes it, and no
leaf has an unsatisfiable hypothesis.

Binary Goldbach is open.
AI wrote this Lean code for FREE-nv-9 task6676.
-/
import LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.DecompF6676

open LeanLab Task71.Paper Decomp270e

#eval (10 ^ 9 : Nat) / 2 + 1
#eval 125000001 + 125000000
#eval 250000001 + 125000000
#eval 375000001 + 125000000

/-- LEAF Range identity: the four consecutive sub-block lengths add to the
full offset count 500000001. This is the boundary arithmetic used to send the
last sub-block check to the full range. -/
theorem leaf_range_identity :
    125000001 + 125000000 + 125000000 + 125000000 = 500000001 := by
  norm_num

/-- LEAF 1 of 4. First sub block: for every k < 10000, indices 0 <= j < 125000001 are
covered by one list of primes, each listed prime q satisfying
q <= 9 * 10 ^ 13 + 10 ^ 9 * k + 2 * j with the difference prime at every index of
the sub block. This is the prime list together with the finite offset check for the
first sub block, carrying a share of the offsets. -/
theorem leaf_block0 :
    ∀ k : ℕ, k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 4. Second sub block: for every k < 10000, indices
125000001 <= j < 250000001 are covered by one list of primes, each listed prime q
satisfying q <= 9 * 10 ^ 13 + 10 ^ 9 * k + 2 * j with the difference prime at every
index of the sub block. This is the prime list together with the finite offset check
for the second sub block, carrying a share of the offsets. -/
theorem leaf_block1 :
    ∀ k : ℕ, k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 3 of 4. Third sub block: for every k < 10000, indices
250000001 <= j < 375000001 are covered by one list of primes, each listed prime q
satisfying q <= 9 * 10 ^ 13 + 10 ^ 9 * k + 2 * j with the difference prime at every
index of the sub block. This is the prime list together with the finite offset check
for the third sub block, carrying a share of the offsets. -/
theorem leaf_block2 :
    ∀ k : ℕ, k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 4 of 4. Fourth sub block: for every k < 10000, indices
375000001 <= j < 500000001 are covered by one list of primes, each listed prime q
satisfying q <= 9 * 10 ^ 13 + 10 ^ 9 * k + 2 * j with the difference prime at every
index of the sub block. This is the prime list together with the finite offset check
for the last sub block, carrying the remaining offsets. -/
theorem leaf_block3 :
    ∀ k : ℕ, k < 10000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- The cray_high_blocks assembly: proved from the four sub-block leaves. The four
lists concatenate, primality is inherited entry by entry, and the four offset checks
cover the whole index range 0 <= j < 500000001 by a case split on which sub block the
index j falls in. No sorry of its own, and the sealed target cray_high_blocks is not
used. -/
theorem cray_high_blocks_F6676 :
    ∀ k : ℕ, k < 10000 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧ (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  obtain ⟨qs0, h0p, h0c⟩ := leaf_block0 k hk
  obtain ⟨qs1, h1p, h1c⟩ := leaf_block1 k hk
  obtain ⟨qs2, h2p, h2c⟩ := leaf_block2 k hk
  obtain ⟨qs3, h3p, h3c⟩ := leaf_block3 k hk
  have hrange := leaf_range_identity
  have hlast : 375000001 + 125000000 = 500000001 := by omega
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_⟩
  · -- every listed entry is prime
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · -- the Boolean offset check holds for every index in the full range
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [List.any_append, List.any_append, List.any_append]
    by_cases h0 : j < 125000001
    · rw [h0c j h0]
      <;> simp
    · have h0' : 125000001 ≤ j := by omega
      by_cases h1 : j < 250000001
      · rw [h1c j h0' h1]
        <;> simp
      · have h1' : 250000001 ≤ j := by omega
        by_cases h2 : j < 375000001
        · rw [h2c j h1' h2]
          <;> simp
        · have h2' : 375000001 ≤ j := by omega
          have hj' : j < 375000001 + 125000000 := by omega
          rw [hlast] at hj'
          rw [h3c j h2' hj']
          <;> simp

#print axioms cray_high_blocks_F6676

end LeanLab.DtRS1998.DecompF6676
