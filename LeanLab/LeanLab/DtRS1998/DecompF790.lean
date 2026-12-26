import Mathlib.Tactic

namespace LeanLab.DtRS1998.Decomp270c

/-- LEAF: step one of four of the covering estimate for block 3.
The first sub‑block of the third block, 416666667 ≤ j ≤ 429166666, is covered
by at most 5 primes q, each a smaller summand of the offset 10 ^ 260 + 2 * j
for which it is used. -/
theorem leaf_cover_high_block3_sub1 :
    ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 416666667 ≤ j → j ≤ 429166666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  have h : ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 416666667 ≤ j → j ≤ 429166666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := sorry
  exact h

/-- LEAF: step two of four of the covering estimate for block 3.
The second sub‑block of the third block, 429166667 ≤ j ≤ 441666666, is covered
by at most 5 primes q, each a smaller summand of the offset 10 ^ 260 + 2 * j
for which it is used. -/
theorem leaf_cover_high_block3_sub2 :
    ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 429166667 ≤ j → j ≤ 441666666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  have h : ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 429166667 ≤ j → j ≤ 441666666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := sorry
  exact h

/-- LEAF: step three of four of the covering estimate for block 3.
The third sub‑block of the third block, 441666667 ≤ j ≤ 454166666, is covered
by at most 5 primes q, each a smaller summand of the offset 10 ^ 260 + 2 * j
for which it is used. -/
theorem leaf_cover_high_block3_sub3 :
    ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 441666667 ≤ j → j ≤ 454166666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  have h : ∃ qs : List ℕ, qs.length ≤ 5 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 441666667 ≤ j → j ≤ 454166666 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := sorry
  exact h

/-- LEAF: step four of four of the covering estimate for block 3.
The fourth sub‑block of the third block, 454166667 ≤ j ≤ 458333333, is covered
by at most 4 primes q, each a smaller summand of the offset 10 ^ 260 + 2 * j
for which it is used. This is the last sub‑block of the third block. -/
theorem leaf_cover_high_block3_sub4 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 454166667 ≤ j → j ≤ 458333333 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  have h : ∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 454166667 ≤ j → j ≤ 458333333 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := sorry
  exact h

/-- The sealed statement leaf_cover_high_block3, assembled from the four sub‑block
estimates and the length bookkeeping, without using leaf_cover_high_block3 itself:
append the four prime lists, add the four length budgets, and choose the sub‑block
that contains the offset index. -/
theorem leaf_cover_high_block3_F790 :
    ∃ qs : List ℕ, qs.length ≤ 19 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 416666667 ≤ j → j ≤ 458333333 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  obtain ⟨q1, h1l, h1p, h1c⟩ := leaf_cover_high_block3_sub1
  obtain ⟨q2, h2l, h2p, h2c⟩ := leaf_cover_high_block3_sub2
  obtain ⟨q3, h3l, h3p, h3c⟩ := leaf_cover_high_block3_sub3
  obtain ⟨q4, h4l, h4p, h4c⟩ := leaf_cover_high_block3_sub4
  refine ⟨q1 ++ q2 ++ q3 ++ q4, ?_, ?_, ?_⟩
  · simp only [List.length_append] at *
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
  · intro j hj1 hj2
    rw [List.any_append, List.any_append, List.any_append]
    by_cases h1 : j ≤ 429166666
    · rw [h1c j hj1 h1]
      simp
    · have h1' : 429166667 ≤ j := by omega
      by_cases h2 : j ≤ 441666666
      · rw [h2c j h1' h2]
        simp
      · have h2' : 441666667 ≤ j := by omega
        by_cases h3 : j ≤ 454166666
        · rw [h3c j h2' h3]
          simp
        · have h3' : 454166667 ≤ j := by omega
          rw [h4c j h3' hj2]
          simp

#print axioms leaf_cover_high_block3_F790

end LeanLab.DtRS1998.Decomp270c
