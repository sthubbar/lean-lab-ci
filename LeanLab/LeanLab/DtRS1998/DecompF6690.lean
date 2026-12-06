/-
Split of `table2_row_23` from Decomp500a, FREE-nv-5 task6690.

The full range `j ∈ [0, 500000000]` (500000001 even offsets) at base `10^230` with
prime budget 228 is cut into eight consecutive blocks of 62500000 offsets each.
The first block includes `j = 0` and has 62500001 offsets; the remaining seven
have 62500000 offsets each. The prime budget 228 is divided as 29+29+29+29+28+28+28+28 = 228.

Disclosure: dividing the budget over a sub-range is a strengthening of the
parent statement, not a consequence of it. A cover of a sub-range holding its
proportional share of the primes does not follow from a cover of the whole range
with all 228. Each leaf below is therefore a separately searchable certificate,
and the parent theorem `table2_row_23` stays open.

Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp500a

namespace LeanLab.DtRS1998.DecompF6690

open LeanLab.DtRS1998.Decomp500a

/-- LEAF 1 of 8: the first block `0 ≤ j ≤ 62500000` is covered by a list of at most 29 primes. -/
theorem table2_row_23_leaf_block_one :
    ∃ qs : List ℕ, qs.length ≤ 29 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, j ≤ 62500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 8: the second block `62500001 ≤ j ≤ 125000000` is covered by a list of at most 29 primes. -/
theorem table2_row_23_leaf_block_two :
    ∃ qs : List ℕ, qs.length ≤ 29 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 62500001 ≤ j → j ≤ 125000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 3 of 8: the third block `125000001 ≤ j ≤ 187500000` is covered by a list of at most 29 primes. -/
theorem table2_row_23_leaf_block_three :
    ∃ qs : List ℕ, qs.length ≤ 29 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 125000001 ≤ j → j ≤ 187500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 4 of 8: the fourth block `187500001 ≤ j ≤ 250000000` is covered by a list of at most 29 primes. -/
theorem table2_row_23_leaf_block_four :
    ∃ qs : List ℕ, qs.length ≤ 29 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 187500001 ≤ j → j ≤ 250000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 5 of 8: the fifth block `250000001 ≤ j ≤ 312500000` is covered by a list of at most 28 primes. -/
theorem table2_row_23_leaf_block_five :
    ∃ qs : List ℕ, qs.length ≤ 28 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 250000001 ≤ j → j ≤ 312500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 6 of 8: the sixth block `312500001 ≤ j ≤ 375000000` is covered by a list of at most 28 primes. -/
theorem table2_row_23_leaf_block_six :
    ∃ qs : List ℕ, qs.length ≤ 28 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 312500001 ≤ j → j ≤ 375000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 7 of 8: the seventh block `375000001 ≤ j ≤ 437500000` is covered by a list of at most 28 primes. -/
theorem table2_row_23_leaf_block_seven :
    ∃ qs : List ℕ, qs.length ≤ 28 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j ≤ 437500000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 8 of 8: the eighth block `437500001 ≤ j ≤ 500000000` is covered by a list of at most 28 primes, and the eight block endpoints chain up to the full range endpoint `500000000`. -/
theorem table2_row_23_leaf_block_eight :
    ∃ qs : List ℕ, qs.length ≤ 28 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 437500001 ≤ j → j ≤ 500000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
  sorry

/-- Assembly: the eight block lists, concatenated, cover the full range `0 ≤ j ≤ 500000000`.
The lengths add up to at most 228, every member is prime, and every offset `j`
of the full range falls in one of the eight blocks, where its block list already
has a witness. This statement is character-for-character identical to
`table2_row_23` in Decomp500a. -/
theorem table2_row_23_F6690 :
    ∃ qs : List ℕ, qs.length ≤ 228 ∧ (∀ q ∈ qs, q.Prime) ∧
      (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime))) = true := by
  obtain ⟨qs1, h1len, h1p, h1c⟩ := table2_row_23_leaf_block_one
  obtain ⟨qs2, h2len, h2p, h2c⟩ := table2_row_23_leaf_block_two
  obtain ⟨qs3, h3len, h3p, h3c⟩ := table2_row_23_leaf_block_three
  obtain ⟨qs4, h4len, h4p, h4c⟩ := table2_row_23_leaf_block_four
  obtain ⟨qs5, h5len, h5p, h5c⟩ := table2_row_23_leaf_block_five
  obtain ⟨qs6, h6len, h6p, h6c⟩ := table2_row_23_leaf_block_six
  obtain ⟨qs7, h7len, h7p, h7c⟩ := table2_row_23_leaf_block_seven
  obtain ⟨qs8, h8len, h8p, h8c⟩ := table2_row_23_leaf_block_eight
  
  have h_len : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).length ≤ 228 := by
    have h₁ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).length = qs1.length + qs2.length + qs3.length + qs4.length + qs5.length + qs6.length + qs7.length + qs8.length := by
      simp [List.length_append]
      <;> ring_nf
      <;> simp_all [List.length_append]
      <;> linarith
    rw [h₁]
    have h₂ : qs1.length ≤ 29 := h1len
    have h₃ : qs2.length ≤ 29 := h2len
    have h₄ : qs3.length ≤ 29 := h3len
    have h₅ : qs4.length ≤ 29 := h4len
    have h₆ : qs5.length ≤ 28 := h5len
    have h₇ : qs6.length ≤ 28 := h6len
    have h₈ : qs7.length ≤ 28 := h7len
    have h₉ : qs8.length ≤ 28 := h8len
    omega
  
  have h_prime : ∀ q ∈ qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8, q.Prime := by
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h | h | h | h | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
    · exact h5p q h
    · exact h6p q h
    · exact h7p q h
    · exact h8p q h
  
  have h_cover : (List.range (10 ^ 9 / 2 + 1)).all (fun j => (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
    have h₀ : 10 ^ 9 / 2 + 1 = 500000001 := by norm_num
    rw [h₀]
    have h₁ : (List.range 500000001).all (fun j => (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true) := by
      apply List.all_iff_forall_mem.mpr
      intro j hj
      have h₂ : j < 500000001 := by
        simp only [List.mem_range] at hj
        exact hj
      have h₃ : j ≤ 500000000 := by omega
      -- Now we need to show that for this j, the concatenated list has a witness
      -- We do case analysis on which block j falls into
      by_cases h₄ : j ≤ 62500000
      · -- Case 1: j ∈ [0, 62500000]
        have h₅ := h1c j h₄
        have h₆ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
          have h₇ : qs1.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₅
          have h₈ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
            rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
            simp_all
          exact h₈
        exact h₆
      · -- Case 2: j > 62500000
        have h₅ : 62500001 ≤ j := by omega
        by_cases h₆ : j ≤ 125000000
        · -- Case 2a: j ∈ [62500001, 125000000]
          have h₇ := h2c j h₅ h₆
          have h₈ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
            have h₉ : qs2.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₇
            have h₁₀ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
              rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
              simp_all
            exact h₁₀
          exact h₈
        · -- Case 2b: j > 125000000
          have h₇ : 125000001 ≤ j := by omega
          by_cases h₈ : j ≤ 187500000
          · -- Case 2b1: j ∈ [125000001, 187500000]
            have h₉ := h3c j h₇ h₈
            have h₁₀ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
              have h₁₁ : qs3.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₉
              have h₁₂ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                simp_all
              exact h₁₂
            exact h₁₀
          · -- Case 2b2: j > 187500000
            have h₉ : 187500001 ≤ j := by omega
            by_cases h₁₀ : j ≤ 250000000
            · -- Case 2b2a: j ∈ [187500001, 250000000]
              have h₁₁ := h4c j h₉ h₁₀
              have h₁₂ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                have h₁₃ : qs4.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₁₁
                have h₁₄ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                  rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                  simp_all
                exact h₁₄
              exact h₁₂
            · -- Case 2b2b: j > 250000000
              have h₁₁ : 250000001 ≤ j := by omega
              by_cases h₁₂ : j ≤ 312500000
              · -- Case 2b2b1: j ∈ [250000001, 312500000]
                have h₁₃ := h5c j h₁₁ h₁₂
                have h₁₄ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                  have h₁₅ : qs5.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₁₃
                  have h₁₆ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                    rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                    simp_all
                  exact h₁₆
                exact h₁₄
              · -- Case 2b2b2: j > 312500000
                have h₁₃ : 312500001 ≤ j := by omega
                by_cases h₁₄ : j ≤ 375000000
                · -- Case 2b2b2a: j ∈ [312500001, 375000000]
                  have h₁₅ := h6c j h₁₃ h₁₄
                  have h₁₆ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                    have h₁₇ : qs6.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₁₅
                    have h₁₈ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                      rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                      simp_all
                    exact h₁₈
                  exact h₁₆
                · -- Case 2b2b2b: j > 375000000
                  have h₁₅ : 375000001 ≤ j := by omega
                  by_cases h₁₆ : j ≤ 437500000
                  · -- Case 2b2b2b1: j ∈ [375000001, 437500000]
                    have h₁₇ := h7c j h₁₅ h₁₆
                    have h₁₈ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                      have h₁₉ : qs7.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₁₇
                      have h₂₀ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                        rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                        simp_all
                      exact h₂₀
                    exact h₁₈
                  · -- Case 2b2b2b2: j ∈ [437500001, 500000000]
                    have h₁₇ : 437500001 ≤ j := by omega
                    have h₁₈ := h8c j h₁₇ h₃
                    have h₁₉ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                      have h₂₀ : qs8.any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := h₁₈
                      have h₂₁ : (qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8).any (fun q => decide (q ≤ 10 ^ 230 + 2 * j ∧ (10 ^ 230 + 2 * j - q).Prime)) = true := by
                        rw [List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append, List.any_append] at *
                        simp_all
                      exact h₂₁
                    exact h₁₉
    exact h₁
  
  refine' ⟨qs1 ++ qs2 ++ qs3 ++ qs4 ++ qs5 ++ qs6 ++ qs7 ++ qs8, h_len, h_prime, h_cover⟩

#print axioms table2_row_23_F6690

end LeanLab.DtRS1998.DecompF6690