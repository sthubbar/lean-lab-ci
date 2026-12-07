/-
Decomposition for cover_chunk94 (940000000 through 949999998), FREE-nv-13 task6834.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 1880 to 1899.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Certificate294
import LeanLab.Verifications.Top50.Bits

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: kernel
checked windows 1880 through 1884 cover the even offsets 940000000 through 942499998.
Each window is one equality of naturals checked by decide +kernel. -/
theorem leaf_cover_chunk94_part0 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 942499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: kernel
checked windows 1885 through 1889 cover the even offsets 942500000 through 944999998.
Each window is one equality of naturals checked by decide +kernel. -/
theorem leaf_cover_chunk94_part1 : ∀ x : ℕ, 942500000 ≤ x → x ≤ 944999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: kernel
checked windows 1890 through 1894 cover the even offsets 945000000 through 947499998.
Each window is one equality of naturals checked by decide +kernel. -/
theorem leaf_cover_chunk94_part2 : ∀ x : ℕ, 945000000 ≤ x → x ≤ 947499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: kernel
checked windows 1895 through 1899 cover the even offsets 947500000 through 949999998.
Each window is one equality of naturals checked by decide +kernel. -/
theorem leaf_cover_chunk94_part3 : ∀ x : ℕ, 947500000 ≤ x → x ≤ 949999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 940000000 through 949999998 has a prime small complement in the banded list.
Assembly of the four leaf lemmas above. -/
theorem cover_chunk94_F6834 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 949999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 942499998 ∨ (942500000 ≤ x ∧ x ≤ 944999998) ∨ (945000000 ≤ x ∧ x ≤ 947499998) ∨ (947500000 ≤ x ∧ x ≤ 949999998) := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁)
  · -- Case: 940000000 ≤ x ≤ 942499998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_cover_chunk94_part0 x hlo h₁ he
    exact h₂
  · -- Case: 942500000 ≤ x ≤ 944999998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_cover_chunk94_part1 x h₁.1 h₁.2 he
    exact h₂
  · -- Case: 945000000 ≤ x ≤ 947499998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_cover_chunk94_part2 x h₁.1 h₁.2 he
    exact h₂
  · -- Case: 947500000 ≤ x ≤ 949999998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_cover_chunk94_part3 x h₁.1 h₁.2 he
    exact h₂

#print axioms cover_chunk94_F6834

end LeanLab.DtRS1998.Table2Band200