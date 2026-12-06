/-
Split of the open block certificate `leaf_k_1300_1399` from
`LeanLab.DtRS1998.DecompF769`.

The 500000001 offset indices in each block are cut into four consecutive
quarters.  Each quarter has its own finite prime list.  The four lists are
concatenated, so the assembly adds no computational input and checks only
list concatenation and the partition of the offset range.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- LEAF. First quarter of the offsets.  For every block with
1300 <= k < 1400, one finite prime list covers every offset index from 0
through 125000000.  Some member q of the list is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1300_1399_F6701_offsets_0 :
    ∀ k : ℕ, 1300 ≤ k → k < 1400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j ≤ 125000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Second quarter of the offsets.  For every block with
1300 <= k < 1400, one finite prime list covers every offset index from
125000001 through 250000000.  Some member q of the list is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1300_1399_F6701_offsets_1 :
    ∀ k : ℕ, 1300 ≤ k → k < 1400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j ≤ 250000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Third quarter of the offsets.  For every block with
1300 <= k < 1400, one finite prime list covers every offset index from
250000001 through 375000000.  Some member q of the list is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1300_1399_F6701_offsets_2 :
    ∀ k : ℕ, 1300 ≤ k → k < 1400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF. Fourth quarter of the offsets.  For every block with
1300 <= k < 1400, one finite prime list covers every offset index from
375000001 through 500000000.  Some member q of the list is at most
4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the difference is prime.  The prime list
and the finite check are open. -/
theorem leaf_k_1300_1399_F6701_offsets_3 :
    ∀ k : ℕ, 1300 ≤ k → k < 1400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j ≤ 500000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-- A successful check on the left summand survives appending a list on the
right.  This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_left {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₁.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  rfl

/-- A successful check on the right summand survives appending a list on the
left.  This is Boolean bookkeeping for the concatenation. -/
private theorem any_append_right {p : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₂.any p = true) : (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  cases l₁.any p <;> rfl

/-- The four quarter lists of one block, concatenated, pass the whole offset
check.  Every member is prime, and every index in the target range belongs to
one quarter. -/
theorem leaf_k_1300_1399_F6701 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 1300 ≤ k → k < 1400 → (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  obtain ⟨qs0, h0p, h0c⟩ := leaf_k_1300_1399_F6701_offsets_0 k hklo hkhi
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_1300_1399_F6701_offsets_1 k hklo hkhi
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_1300_1399_F6701_offsets_2 k hklo hkhi
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_1300_1399_F6701_offsets_3 k hklo hkhi
  refine ⟨qs0 ++ (qs1 ++ (qs2 ++ qs3)), ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ qs0 ∨ q ∈ qs1 ∨ q ∈ qs2 ∨ q ∈ qs3 := by
      simpa only [List.mem_append, or_assoc] using hq
    rcases hq' with h | h | h | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hjle : j ≤ 500000000 := by
      have hN : (10 ^ 9) / 2 + 1 = 500000001 := by norm_num
      omega
    by_cases h0 : j ≤ 125000000
    · have ha := h0c j h0
      exact any_append_left ha
    · have h0' : 125000001 ≤ j := by omega
      by_cases h1 : j ≤ 250000000
      · have ha := h1c j h0' h1
        exact any_append_left (any_append_left ha)
      · have h1' : 250000001 ≤ j := by omega
        by_cases h2 : j ≤ 375000000
        · have ha := h2c j h1' h2
          exact any_append_left (any_append_right (any_append_left ha))
        · have h2' : 375000001 ≤ j := by omega
          have ha := h3c j h2' hjle
          exact any_append_left (any_append_right (any_append_right ha))

#print axioms leaf_k_1300_1399_F6701

end LeanLab.DtRS1998.Decomp270e
