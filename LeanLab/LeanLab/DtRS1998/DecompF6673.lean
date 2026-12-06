/-
SPLIT of the sealed statement certificate260 for FREE-nv-5 task6673.
AI wrote this Lean code; binary Goldbach is open.
The sealed statement asks for one prime list of at most 226 entries that
covers all 500000001 even offsets 10 ^ 260 + 2 * j with 0 <= j <= 500000000.
This split cuts the offset range into four consecutive blocks of 125000000
offsets each, each block carrying its own part of the length budget
(57 + 57 + 56 + 56 = 226). The assembly theorem concatenates the four prime
lists and splits any offset index into the block that contains it.
No ordering of a list is assumed anywhere.
-/
import LeanLab.DtRS1998.Decomp270c

namespace LeanLab.DtRS1998.Decomp270c

open LeanLab Task71.Paper Decomp270a

/-- A Boolean disjunction survives an append of lists on the left. -/
private theorem f6673_any_append_left {f : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₁.any f = true) : (l₁ ++ l₂).any f = true := by
  obtain ⟨x, hx, hfx⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨x, List.mem_append_left l₂ hx, hfx⟩

/-- A Boolean disjunction survives an append of lists on the right. -/
private theorem f6673_any_append_right {f : ℕ → Bool} {l₁ l₂ : List ℕ}
    (h : l₂.any f = true) : (l₁ ++ l₂).any f = true := by
  obtain ⟨x, hx, hfx⟩ := List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨x, List.mem_append_right l₁ hx, hfx⟩

/-- LEAF. Step one of four of the finite offset check: the first block of the
offsets. At most 57 primes, each prime and each a smaller summand, are
requested to cover every even offset 10 ^ 260 + 2 * j with 0 <= j <= 124999999.
The prime certificates and the finite coverage check are OPEN. -/
theorem f6673_leaf_block0 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, j ≤ 124999999 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  sorry

/-- LEAF. Step two of four of the finite offset check: the second block of the
offsets. At most 57 primes are requested to cover every even offset
10 ^ 260 + 2 * j with 125000000 <= j <= 249999999.
The prime certificates and the finite coverage check are OPEN. -/
theorem f6673_leaf_block1 :
    ∃ qs : List ℕ, qs.length ≤ 57 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 125000000 ≤ j → j ≤ 249999999 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  sorry

/-- LEAF. Step three of four of the finite offset check: the third block of the
offsets. At most 56 primes are requested to cover every even offset
10 ^ 260 + 2 * j with 250000000 <= j <= 374999999.
The prime certificates and the finite coverage check are OPEN. -/
theorem f6673_leaf_block2 :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 250000000 ≤ j → j ≤ 374999999 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  sorry

/-- LEAF. Step four of four of the finite offset check: the last block of the
offsets, which contains the final one at j = 500000000. At most 56 primes are
requested to cover every even offset 10 ^ 260 + 2 * j with
375000000 <= j <= 500000000.
The prime certificates and the finite coverage check are OPEN. -/
theorem f6673_leaf_block3 :
    ∃ qs : List ℕ, qs.length ≤ 56 ∧
      (∀ q ∈ qs, q.Prime) ∧
      ∀ j, 375000000 ≤ j → j ≤ 500000000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime)) = true := by
  sorry

/-- The sealed statement certificate260, assembled from the four offset blocks
without using the sealed theorem itself: append the four prime lists, add the
four length budgets, and choose the block that contains the offset index. -/
theorem certificate260_F6673 :
    ∃ qs : List ℕ, qs.length ≤ 226 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 260 + 2 * j ∧ (10 ^ 260 + 2 * j - q).Prime))) = true := by
  obtain ⟨q0, hl0, hp0, hc0⟩ := f6673_leaf_block0
  obtain ⟨q1, hl1, hp1, hc1⟩ := f6673_leaf_block1
  obtain ⟨q2, hl2, hp2, hc2⟩ := f6673_leaf_block2
  obtain ⟨q3, hl3, hp3, hc3⟩ := f6673_leaf_block3
  refine ⟨q0 ++ q1 ++ q2 ++ q3, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq | hq
    · exact hp0 q hq
    · exact hp1 q hq
    · exact hp2 q hq
    · exact hp3 q hq
  · apply List.all_eq_true.mpr
    intro j hj
    rw [List.mem_range] at hj
    have hbound : j < 500000001 := by
      norm_num at hj ⊢
      omega
    by_cases h1 : j ≤ 124999999
    · exact f6673_any_append_left (f6673_any_append_left (f6673_any_append_left (hc0 j h1)))
    by_cases h2 : j ≤ 249999999
    · exact f6673_any_append_left (f6673_any_append_left (f6673_any_append_right (hc1 j (by omega) h2)))
    by_cases h3 : j ≤ 374999999
    · exact f6673_any_append_left (f6673_any_append_right (f6673_any_append_right (hc2 j (by omega) h3)))
    · exact f6673_any_append_right (hc3 j (by omega) (by omega))

#print axioms certificate260_F6673

end LeanLab.DtRS1998.Decomp270c
