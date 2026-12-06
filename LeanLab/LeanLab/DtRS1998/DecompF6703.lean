/-
Split of leaf_k_1600_1699 from LeanLab.DtRS1998.DecompF769.

The hundred block indices are cut into four consecutive groups of twenty five.
Each group has its own finite prime list.  The assembly concatenates the four
lists.  For a block index, the list from its group supplies the successful
Boolean offset check.

AI wrote the Lean code.  Binary Goldbach is open.
-/

import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First quarter of the block indices.  For every block with
1600 <= k < 1625, one finite list of primes passes the complete offset check.
For each offset index, some member q is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1600_1624_F6703 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1600 ≤ k → k < 1625 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Second quarter of the block indices.  For every block with
1625 <= k < 1650, one finite list of primes passes the complete offset check.
For each offset index, some member q is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1625_1649_F6703 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1625 ≤ k → k < 1650 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Third quarter of the block indices.  For every block with
1650 <= k < 1675, one finite list of primes passes the complete offset check.
For each offset index, some member q is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1650_1674_F6703 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1650 ≤ k → k < 1675 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- LEAF. Fourth quarter of the block indices.  For every block with
1675 <= k < 1700, one finite list of primes passes the complete offset check.
For each offset index, some member q is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1675_1699_F6703 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1675 ≤ k → k < 1700 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  sorry

/-- The assembled block certificate.  The four quarter lists are concatenated.
Every member is prime.  The quarter containing a block index supplies its
successful Boolean offset check. -/
theorem leaf_k_1600_1699_F6703 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 1600 ≤ k → k < 1700 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨q0, hp0, hc0⟩ := leaf_k_1600_1624_F6703
  obtain ⟨q1, hp1, hc1⟩ := leaf_k_1625_1649_F6703
  obtain ⟨q2, hp2, hc2⟩ := leaf_k_1650_1674_F6703
  obtain ⟨q3, hp3, hc3⟩ := leaf_k_1675_1699_F6703
  refine ⟨q0 ++ (q1 ++ (q2 ++ q3)), ?_, ?_⟩
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq | hq | hq
    · exact hp0 q hq
    · exact hp1 q hq
    · exact hp2 q hq
    · exact hp3 q hq
  · intro k hklo hkhi
    by_cases h0 : k < 1625
    · have h := hc0 k hklo h0
      simp only [List.any_append, h, Bool.true_or, Bool.or_true]
    · by_cases h1 : k < 1650
      · have h := hc1 k (by omega) h1
        simp only [List.any_append, h, Bool.true_or, Bool.or_true]
      · by_cases h2 : k < 1675
        · have h := hc2 k (by omega) h2
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]
        · have h := hc3 k (by omega) hkhi
          simp only [List.any_append, h, Bool.true_or, Bool.or_true]

#print axioms leaf_k_1600_1699_F6703

end LeanLab.DtRS1998.Decomp270e
