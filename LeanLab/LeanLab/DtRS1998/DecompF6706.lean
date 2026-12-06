/-
Split of the open leaf_k_1900_1999 from DecompF769.lean for FREE-nv-12 task6706.

The assigned block has 100 block indices (1900 <= k < 2000) and 500000001 even
offsets in each block.  The four leaves partition the offset indices into four
consecutive quarters.  Each quarter has its own finite prime list.  The assembly
concatenates the four lists, proves their entries prime, and chooses the list
belonging to the quarter containing each offset.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### LEAF 1: First quarter of the offsets -/

/-- LEAF. First quarter of the offsets.  For every block with 1900 <= k < 2000,
one finite list of primes covers every offset index j <= 125000000.  Some
member q of the list is at most 4 * 10 ^ 11 + 10 ^ 9 * k + 2 * j and the
difference is prime.  The prime list and the finite check are open. -/
theorem leaf_k_1900_1999_F6706_quarter_one :
    ∀ k : ℕ, 1900 ≤ k → k < 2000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j ≤ 125000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-! ### LEAF 2: Second quarter of the offsets -/

/-- LEAF. Second quarter of the offsets.  For every block with 1900 <= k < 2000,
one finite list of primes covers every offset index with 125000001 <= j <=
250000000.  The prime list and the finite check are open. -/
theorem leaf_k_1900_1999_F6706_quarter_two :
    ∀ k : ℕ, 1900 ≤ k → k < 2000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j ≤ 250000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-! ### LEAF 3: Third quarter of the offsets -/

/-- LEAF. Third quarter of the offsets.  For every block with 1900 <= k < 2000,
one finite list of primes covers every offset index with 250000001 <= j <=
375000000.  The prime list and the finite check are open. -/
theorem leaf_k_1900_1999_F6706_quarter_three :
    ∀ k : ℕ, 1900 ≤ k → k < 2000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-! ### LEAF 4: Fourth quarter of the offsets -/

/-- LEAF. Fourth quarter of the offsets.  For every block with 1900 <= k < 2000,
one finite list of primes covers every offset index with 375000001 <= j <=
500000000.  The prime list and the finite check are open. -/
theorem leaf_k_1900_1999_F6706_quarter_four :
    ∀ k : ℕ, 1900 ≤ k → k < 2000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j ≤ 500000000 →
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime)) = true) := by
  sorry

/-! ### Assembly -/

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

/-- Assembly of the block certificate for 1900 <= k < 2000 from the four
quarter leaves.  The four quarter lists are concatenated, their entries are
prime, and every offset index falls in one quarter, where its quarter list
already has a witness. -/
theorem leaf_k_1900_1999_F6706 :
    ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ ∀ k : ℕ, 1900 ≤ k → k < 2000 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs1, h1p, h1c⟩ := leaf_k_1900_1999_F6706_quarter_one 1900 (by omega) (by omega)
  obtain ⟨qs2, h2p, h2c⟩ := leaf_k_1900_1999_F6706_quarter_two 1900 (by omega) (by omega)
  obtain ⟨qs3, h3p, h3c⟩ := leaf_k_1900_1999_F6706_quarter_three 1900 (by omega) (by omega)
  obtain ⟨qs4, h4p, h4c⟩ := leaf_k_1900_1999_F6706_quarter_four 1900 (by omega) (by omega)
  refine ⟨qs1 ++ qs2 ++ qs3 ++ qs4, ?_, ?_⟩
  · intro q hq
    have hq' : q ∈ qs1 ∨ q ∈ qs2 ∨ q ∈ qs3 ∨ q ∈ qs4 := by
      simpa only [List.mem_append, or_assoc] using hq
    rcases hq' with h | h | h | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
  · intro k hklo hkhi
    obtain ⟨qs1', h1p', h1c'⟩ := leaf_k_1900_1999_F6706_quarter_one k hklo hkhi
    obtain ⟨qs2', h2p', h2c'⟩ := leaf_k_1900_1999_F6706_quarter_two k hklo hkhi
    obtain ⟨qs3', h3p', h3c'⟩ := leaf_k_1900_1999_F6706_quarter_three k hklo hkhi
    obtain ⟨qs4', h4p', h4c'⟩ := leaf_k_1900_1999_F6706_quarter_four k hklo hkhi
    rw [List.all_eq_true]
    intro j hj
    have hkN : 10 ^ 9 / 2 + 1 = 500000001 := by norm_num
    have hjlt : j < 500000001 := by
      simpa [hkN] using List.mem_range.mp hj
    have hjle : j ≤ 500000000 := by omega
    by_cases h1 : j ≤ 125000000
    · have ha := h1c' j h1
      exact any_append_left (any_append_left (any_append_left ha))
    · have h1' : 125000001 ≤ j := by omega
      by_cases h2 : j ≤ 250000000
      · have ha := h2c' j h1' h2
        exact any_append_left (any_append_left (any_append_right ha))
      · have h2' : 250000001 ≤ j := by omega
        by_cases h3 : j ≤ 375000000
        · have ha := h3c' j h2' h3
          exact any_append_left (any_append_right ha)
        · have h3' : 375000001 ≤ j := by omega
          have ha := h4c' j h3' hjle
          exact any_append_right ha

#print axioms leaf_k_1900_1999_F6706

end LeanLab.DtRS1998.Decomp270e
