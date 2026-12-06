/-
Split of the open leaf_k_100_199 from LeanLab.DtRS1998.DecompF769.

The offsets of each block are cut into four consecutive quarters. Each quarter
has its own finite prime list. The four lists are concatenated, so the
assembly adds no computational input and checks only list concatenation and
the partition of the offset range.

AI wrote the Lean code. Binary Goldbach is open.
-/

import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First quarter of the offsets. For every block with 100 <= k < 200,
one finite list of primes covers every offset index j <= 125000000. Some
member q of the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the
difference is prime. The prime list and the finite check are open. -/
theorem leaf_k_100_199_F6698_quarter_one :
    ∀ k : ℕ, 100 ≤ k → k < 200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j ≤ 125000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Second quarter of the offsets. For every block with 100 <= k < 200,
one finite list of primes covers every offset index with 125000001 <= j <=
250000000. The prime list and the finite check are open. -/
theorem leaf_k_100_199_F6698_quarter_two :
    ∀ k : ℕ, 100 ≤ k → k < 200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j ≤ 250000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Third quarter of the offsets. For every block with 100 <= k < 200,
one finite list of primes covers every offset index with 250000001 <= j <=
375000000. The prime list and the finite check are open. -/
theorem leaf_k_100_199_F6698_quarter_three :
    ∀ k : ℕ, 100 ≤ k → k < 200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Fourth quarter of the offsets. For every block with 100 <= k < 200,
one finite list of primes covers every offset index with 375000001 <= j <=
500000000. The prime list and the finite check are open. -/
theorem leaf_k_100_199_F6698_quarter_four :
    ∀ k : ℕ, 100 ≤ k → k < 200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j ≤ 500000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- A successful check on the left summand survives appending a list on the
right. This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_left {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₁.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  rfl

/-- A successful check on the right summand survives appending a list on the
left. This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_right {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₂.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  cases l₁.any p <;> rfl

/-- Assembly of the k = 100 to 199 certificate. The four quarter lists of one
block, concatenated, pass the whole offset check. Every member is prime, and
every index in the target range belongs to one quarter. -/
theorem leaf_k_100_199_F6698 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 100 ≤ k → k < 200 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_100_199_F6698_quarter_one k hklo hkhi
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_100_199_F6698_quarter_two k hklo hkhi
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_100_199_F6698_quarter_three k hklo hkhi
  obtain ⟨qs4, h4p, h4c⟩ := leaf_k_100_199_F6698_quarter_four k hklo hkhi
  refine ⟨qs1 ++ qs2 ++ qs3 ++ qs4, ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ qs1 ∨ q ∈ qs2 ∨ q ∈ qs3 ∨ q ∈ qs4 := by
      simpa only [List.mem_append, or_assoc] using hq
    rcases hq' with h | h | h | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
  · rw [List.all_eq_true]
    intro j hj
    have hkN : 10 ^ 9 / 2 + 1 = 500000001 := by norm_num
    have hjlt : j < 500000001 := by
      simpa [hkN] using List.mem_range.mp hj
    have hjle : j ≤ 500000000 := by omega
    by_cases h1 : j ≤ 125000000
    · have ha := h1c j h1
      exact any_append_left (any_append_left (any_append_left ha))
    · have h1' : 125000001 ≤ j := by omega
      by_cases h2 : j ≤ 250000000
      · have ha := h2c j h1' h2
        exact any_append_left (any_append_left (any_append_right ha))
      · have h2' : 250000001 ≤ j := by omega
        by_cases h3 : j ≤ 375000000
        · have ha := h3c j h2' h3
          exact any_append_left (any_append_right ha)
        · have h3' : 375000001 ≤ j := by omega
          have ha := h4c j h3' hjle
          exact any_append_right ha

#print axioms leaf_k_100_199_F6698

end LeanLab.DtRS1998.Decomp270e
