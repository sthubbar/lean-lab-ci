/-
Split of the open block certificate leaf_k_400_499 for task6714.

The assigned window has 100 block indices (k from 400 through 499) and
500000001 even offsets in each block.  The eight leaves partition the
offset indices into consecutive intervals.  Each leaf supplies one prime
list covering its interval for every block index in the window.  The
assembly concatenates the eight lists, proves their entries prime, and
chooses the list belonging to the interval containing each offset.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 0 through 62500000 for every block index from 400 through 499.  This leaf checks only the first one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block0 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 0 ≤ j → j < 62500001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Second offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 62500001 through 125000000 for every block index from 400 through 499.  This leaf checks only the second one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block1 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 62500001 ≤ j → j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Third offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 125000001 through 187500000 for every block index from 400 through 499.  This leaf checks only the third one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block2 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 125000001 ≤ j → j < 187500001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Fourth offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 187500001 through 250000000 for every block index from 400 through 499.  This leaf checks only the fourth one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block3 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 187500001 ≤ j → j < 250000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Fifth offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 250000001 through 312500000 for every block index from 400 through 499.  This leaf checks only the fifth one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block4 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 250000001 ≤ j → j < 312500001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Sixth offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 312500001 through 375000000 for every block index from 400 through 499.  This leaf checks only the sixth one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block5 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 312500001 ≤ j → j < 375000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Seventh offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 375000001 through 437500000 for every block index from 400 through 499.  This leaf checks only the seventh one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block6 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 375000001 ≤ j → j < 437500001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Eighth offset interval of the k = 400 to 499 window.  One prime list covers all offsets with index from 437500001 through 500000000 for every block index from 400 through 499.  This leaf checks only the last one of the eight consecutive offset intervals. -/
theorem leaf_k_400_499_F6714_block7 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      ∀ k : ℕ, 400 ≤ k → k < 500 →
      (∀ j : ℕ, 437500001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- Assembly of the k = 400 to 499 block certificate.  The eight offset intervals
are consecutive and cover the full finite range.  Their prime lists are
concatenated, and the interval containing an offset selects its successful
Boolean check. -/
theorem leaf_k_400_499_F6714 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 400 ≤ k → k < 500 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨q0, hp0, hc0⟩ := leaf_k_400_499_F6714_block0
  obtain ⟨q1, hp1, hc1⟩ := leaf_k_400_499_F6714_block1
  obtain ⟨q2, hp2, hc2⟩ := leaf_k_400_499_F6714_block2
  obtain ⟨q3, hp3, hc3⟩ := leaf_k_400_499_F6714_block3
  obtain ⟨q4, hp4, hc4⟩ := leaf_k_400_499_F6714_block4
  obtain ⟨q5, hp5, hc5⟩ := leaf_k_400_499_F6714_block5
  obtain ⟨q6, hp6, hc6⟩ := leaf_k_400_499_F6714_block6
  obtain ⟨q7, hp7, hc7⟩ := leaf_k_400_499_F6714_block7
  refine ⟨q0 ++ (q1 ++ (q2 ++ (q3 ++ (q4 ++ (q5 ++ (q6 ++ q7)))))), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
    · exact hp0 q hq
    · exact hp1 q hq
    · exact hp2 q hq
    · exact hp3 q hq
    · exact hp4 q hq
    · exact hp5 q hq
    · exact hp6 q hq
    · exact hp7 q hq
  · intro k hklo hkhi
    rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    by_cases h0 : j < 62500001
    · have h := hc0 k hklo hkhi j (by omega) h0
      simp only [List.any_append, h, Bool.true_or, Bool.or_true]
    · by_cases h1 : j < 125000001
      · have h := hc1 k hklo hkhi j (by omega) h1
        simp only [List.any_append, h, Bool.true_or, Bool.or_true]
      · by_cases h2 : j < 187500001
        · have h := hc2 k hklo hkhi j (by omega) h2
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]
        · by_cases h3 : j < 250000001
          · have h := hc3 k hklo hkhi j (by omega) h3
            simp only [List.any_append, h, Bool.true_or, Bool.or_true]
          · by_cases h4 : j < 312500001
            · have h := hc4 k hklo hkhi j (by omega) h4
              simp only [List.any_append, h, Bool.true_or, Bool.or_true]
            · by_cases h5 : j < 375000001
              · have h := hc5 k hklo hkhi j (by omega) h5
                simp only [List.any_append, h, Bool.true_or, Bool.or_true]
              · by_cases h6 : j < 437500001
                · have h := hc6 k hklo hkhi j (by omega) h6
                  simp only [List.any_append, h, Bool.true_or, Bool.or_true]
                · have h := hc7 k hklo hkhi j (by omega) (by omega)
                  simp only [List.any_append, h, Bool.true_or, Bool.or_true]

#print axioms leaf_k_400_499_F6714

end LeanLab.DtRS1998.Decomp270e
