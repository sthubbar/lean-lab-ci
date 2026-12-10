/-
SPLIT of window1561 from DecompF6817.lean, FREE-nv-12 task7953.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 780500000 through
780999998, split into 5 sub-windows of 100000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817

namespace LeanLab.DtRS1998.DecompF7953

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Sub-window 1 of window1561: every even offset from 780500000 through
780599998 has a prime small complement in the banded list. One kernel check. -/
theorem window1561_sub0 : ∀ x : ℕ, 780500000 ≤ x → x ≤ 780599998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-window 2 of window1561: every even offset from 780600000 through
780699998 has a prime small complement in the banded list. One kernel check. -/
theorem window1561_sub1 : ∀ x : ℕ, 780600000 ≤ x → x ≤ 780699998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-window 3 of window1561: every even offset from 780700000 through
780799998 has a prime small complement in the banded list. One kernel check. -/
theorem window1561_sub2 : ∀ x : ℕ, 780700000 ≤ x → x ≤ 780799998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-window 4 of window1561: every even offset from 780800000 through
780899998 has a prime small complement in the banded list. One kernel check. -/
theorem window1561_sub3 : ∀ x : ℕ, 780800000 ≤ x → x ≤ 780899998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-window 5 of window1561: every even offset from 780900000 through
780999998 has a prime small complement in the banded list. One kernel check. -/
theorem window1561_sub4 : ∀ x : ℕ, 780900000 ≤ x → x ≤ 780999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- Assembly of window1561 from the 5 sub-window leaves above.
P0037 page 207, the F recurrence, window 1561 of the banded list:
every even offset from 780500000 through 780999998 has a prime small complement
in the banded list. -/
theorem window1561_F7953 : ∀ x : ℕ, 780500000 ≤ x → x ≤ 780999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x / 100000 = 7805 ∨ x / 100000 = 7806 ∨ x / 100000 = 7807 ∨ x / 100000 = 7808 ∨ x / 100000 = 7809 := by
    have h₂ : 780500000 ≤ x := hlo
    have h₃ : x ≤ 780999998 := hhi
    have h₄ : x / 100000 ≥ 7805 := by
      omega
    have h₅ : x / 100000 ≤ 7809 := by
      omega
    interval_cases x / 100000 <;> norm_num at h₂ h₃ ⊢ <;> (try omega) <;> (try norm_num) <;> (try aesop)
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: x / 100000 = 7805, so 780500000 ≤ x ≤ 780599998
    have h₂ : x ≤ 780599998 := by
      by_contra h
      have h₃ : x ≥ 780599999 := by omega
      have h₄ : x / 100000 ≥ 7806 := by
        omega
      omega
    exact window1561_sub0 x hlo h₂ he
  · -- Case: x / 100000 = 7806, so 780600000 ≤ x ≤ 780699998
    have h₂ : 780600000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 780599999 := by omega
      have h₄ : x / 100000 ≤ 7805 := by
        omega
      omega
    have h₃ : x ≤ 780699998 := by
      by_contra h
      have h₄ : x ≥ 780699999 := by omega
      have h₅ : x / 100000 ≥ 7807 := by
        omega
      omega
    exact window1561_sub1 x h₂ h₃ he
  · -- Case: x / 100000 = 7807, so 780700000 ≤ x ≤ 780799998
    have h₂ : 780700000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 780699999 := by omega
      have h₄ : x / 100000 ≤ 7806 := by
        omega
      omega
    have h₃ : x ≤ 780799998 := by
      by_contra h
      have h₄ : x ≥ 780799999 := by omega
      have h₅ : x / 100000 ≥ 7808 := by
        omega
      omega
    exact window1561_sub2 x h₂ h₃ he
  · -- Case: x / 100000 = 7808, so 780800000 ≤ x ≤ 780899998
    have h₂ : 780800000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 780799999 := by omega
      have h₄ : x / 100000 ≤ 7807 := by
        omega
      omega
    have h₃ : x ≤ 780899998 := by
      by_contra h
      have h₄ : x ≥ 780899999 := by omega
      have h₅ : x / 100000 ≥ 7809 := by
        omega
      omega
    exact window1561_sub3 x h₂ h₃ he
  · -- Case: x / 100000 = 7809, so 780900000 ≤ x ≤ 780999998
    have h₂ : 780900000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 780899999 := by omega
      have h₄ : x / 100000 ≤ 7808 := by
        omega
      omega
    exact window1561_sub4 x h₂ hhi he

end LeanLab.DtRS1998.DecompF7953