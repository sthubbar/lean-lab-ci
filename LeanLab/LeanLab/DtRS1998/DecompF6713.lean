/-
Split of leaf_k_300_399 from LeanLab.DtRS1998.DecompF769.

The hundred block indices are cut into five consecutive ranges of twenty.
Each range has its own finite prime list.  The five lists are concatenated,
and the range containing a block index selects its successful Boolean check.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- LEAF. First fifth of the block indices.  For every block index from 300
through 319, one finite prime list covers every even offset.  Some member q of
the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j, and the difference
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j - q is prime. -/
theorem leaf_F6713_k_300_319 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 300 ≤ k → k < 320 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Second fifth of the block indices.  For every block index from 320
through 339, one finite prime list covers every even offset.  Some member q of
the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j, and the difference
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j - q is prime. -/
theorem leaf_F6713_k_320_339 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 320 ≤ k → k < 340 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Third fifth of the block indices.  For every block index from 340
through 359, one finite prime list covers every even offset.  Some member q of
the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j, and the difference
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j - q is prime. -/
theorem leaf_F6713_k_340_359 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 340 ≤ k → k < 360 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Fourth fifth of the block indices.  For every block index from 360
through 379, one finite prime list covers every even offset.  Some member q of
the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j, and the difference
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j - q is prime. -/
theorem leaf_F6713_k_360_379 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 360 ≤ k → k < 380 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Last fifth of the block indices.  For every block index from 380
through 399, one finite prime list covers every even offset.  Some member q of
the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j, and the difference
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j - q is prime. -/
theorem leaf_F6713_k_380_399 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 380 ≤ k → k < 400 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- Assembly of the hundred block indices from the five fifths.  The five
lists are concatenated.  Every member of the concatenated list is prime, and
the fifth containing a block index supplies a successful offset check. -/
theorem leaf_k_300_399_F6713 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 300 ≤ k → k < 400 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨q0, hp0, hc0⟩ := leaf_F6713_k_300_319
  obtain ⟨q1, hp1, hc1⟩ := leaf_F6713_k_320_339
  obtain ⟨q2, hp2, hc2⟩ := leaf_F6713_k_340_359
  obtain ⟨q3, hp3, hc3⟩ := leaf_F6713_k_360_379
  obtain ⟨q4, hp4, hc4⟩ := leaf_F6713_k_380_399
  refine ⟨q0 ++ (q1 ++ (q2 ++ (q3 ++ q4))), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq
    · exact hp0 q hq
    · exact hp1 q hq
    · exact hp2 q hq
    · exact hp3 q hq
    · exact hp4 q hq
  · rw [List.all_eq_true]
    intro j hj
    by_cases h0 : k < 320
    · have h := hc0 k (by omega) h0
      simp only [List.any_append, h, Bool.true_or, Bool.or_true]
    · by_cases h1 : k < 340
      · have h := hc1 k (by omega) h1
        simp only [List.any_append, h, Bool.true_or, Bool.or_true]
      · by_cases h2 : k < 360
        · have h := hc2 k (by omega) h2
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]
        · by_cases h3 : k < 380
          · have h := hc3 k (by omega) h3
            simp only [List.any_append, h, Bool.true_or, Bool.or_true]
          · have h := hc4 k (by omega) (by omega)
            simp only [List.any_append, h, Bool.true_or, Bool.or_true]

#print axioms leaf_k_300_399_F6713

end LeanLab.DtRS1998.Decomp270e
