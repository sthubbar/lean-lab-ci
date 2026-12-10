-- Split of `cray_middle2_blocks` of Decomp270e, FREE-nv-10 task7880.
--
-- The 500000001 offsets (10 ^ 9 / 2 + 1) are cut into four consecutive
-- sub-blocks, each carrying its own prime list for every k < 20000:
--
--   block 0: 0 ≤ j < 125000001
--   block 1: 125000001 ≤ j < 250000001
--   block 2: 250000001 ≤ j < 375000001
--   block 3: 375000001 ≤ j < 500000001
--
-- The four lists concatenate; primality is inherited entry by entry and the
-- four offset checks cover the whole range by a case split on j.
-- Each leaf is a finite check on one sub-block, strictly easier than the
-- target. No leaf restates the target or assumes it.
--
-- Binary Goldbach is open. AI wrote this Lean code.
/- Split of cray_middle2_blocks of Decomp270e (P0037 Section 4.1 pages 209 and 210),
FREE-nv-10 task7880.

The index range 0 ≤ j < 500000001 (10 ^ 9 / 2 + 1 offsets) is cut into four
consecutive sub-blocks, each carrying its own prime list for every k < 20000.
The four lists concatenate; each leaf is a finite offset check on one
sub-block, strictly easier than the target. Binary Goldbach is open.
AI wrote this Lean code. -/
import LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.DecompF7880

open LeanLab Task71.Paper Decomp270a

/-- LEAF First sub-block: indices 0 ≤ j < 125000001 are covered by one prime
list for every k < 20000, each listed prime q satisfying
q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j with the difference prime at every
index of the sub-block. This is the finite offset check for the first
sub-block, carrying a quarter of the length budget. -/
theorem leaf_middle2_block0 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF Second sub-block: indices 125000001 ≤ j < 250000001 are covered by
one prime list for every k < 20000, each listed prime q satisfying
q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j with the difference prime at every
index of the sub-block. This is the finite offset check for the second
sub-block, carrying a quarter of the length budget. -/
theorem leaf_middle2_block1 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF Third sub-block: indices 250000001 ≤ j < 375000001 are covered by
one prime list for every k < 20000, each listed prime q satisfying
q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j with the difference prime at every
index of the sub-block. This is the finite offset check for the third
sub-block, carrying a quarter of the length budget. -/
theorem leaf_middle2_block2 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF Fourth sub-block: indices 375000001 ≤ j < 500000001 are covered by
one prime list for every k < 20000, each listed prime q satisfying
q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j with the difference prime at every
index of the sub-block. This is the finite offset check for the last
sub-block, carrying a quarter of the length budget. -/
theorem leaf_middle2_block3 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- The cray_middle2_blocks assembly: proved from the four sub-block leaves.
The four lists concatenate, primality is inherited entry by entry, and the
four offset checks cover the whole range by a case split on which sub-block
the index j falls in. No sorry of its own, and the sealed target
cray_middle2_blocks is not used. -/
theorem cray_middle2_blocks_F7880 :
    ∀ k : ℕ, k < 20000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (6 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  obtain ⟨qs0, h0p, h0c⟩ := leaf_middle2_block0 k hk
  obtain ⟨qs1, h1p, h1c⟩ := leaf_middle2_block1 k hk
  obtain ⟨qs2, h2p, h2c⟩ := leaf_middle2_block2 k hk
  obtain ⟨qs3, h3p, h3c⟩ := leaf_middle2_block3 k hk
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_, ?_⟩
  · -- every listed entry is prime, inherited entry by entry from the leaves
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · -- the offset check holds for every j by a case split on the sub-block
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    have hj' : j < (10 ^ 9 : ℕ) / 2 + 1 := by
      norm_num at hj ⊢
      <;> omega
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
          rw [h3c j h2' hj']
          simp

#print axioms cray_middle2_blocks_F7880

end LeanLab.DtRS1998.DecompF7880
