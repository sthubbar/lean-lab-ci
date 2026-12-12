/-
SPLIT of cover_chunk85 from Table2Band200Leaves.lean for FREE-nv-1 task8186.

P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The target is the union of twenty consecutive
shifted-bitmap windows, grouped here into five leaves of four windows each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk85_0 : ∀ x : ℕ, 850000000 ≤ x → x ≤ 851999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The second fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk85_1 : ∀ x : ℕ, 852000000 ≤ x → x ≤ 853999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk85_2 : ∀ x : ℕ, 854000000 ≤ x → x ≤ 855999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk85_3 : ∀ x : ℕ, 856000000 ≤ x → x ≤ 857999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fifth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk85_4 : ∀ x : ℕ, 858000000 ≤ x → x ≤ 859999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of cover_chunk85. The five fifth-range leaves cover the whole interval by four consecutive range comparisons. -/
theorem cover_chunk85_F8186 : ∀ x : ℕ, 850000000 ≤ x → x ≤ 859999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 851999998
  · exact leaf_chunk85_0 x hx0 h1 he
  · by_cases h2 : x ≤ 853999998
    · exact leaf_chunk85_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 855999998
      · exact leaf_chunk85_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 857999998
        · exact leaf_chunk85_3 x (by omega) h4 he
        · exact leaf_chunk85_4 x (by omega) hx1 he

#eval (850000000 / 500000, 851999998 / 500000, 850000000 % 2)
#eval (852000000 / 500000, 853999998 / 500000, 852000000 % 2)
#eval (854000000 / 500000, 855999998 / 500000, 854000000 % 2)
#eval (856000000 / 500000, 857999998 / 500000, 856000000 % 2)
#eval (858000000 / 500000, 859999998 / 500000, 858000000 % 2)

#print axioms leaf_chunk85_0
#print axioms leaf_chunk85_1
#print axioms leaf_chunk85_2
#print axioms leaf_chunk85_3
#print axioms leaf_chunk85_4
#print axioms cover_chunk85_F8186

end LeanLab.DtRS1998.Table2Band200
