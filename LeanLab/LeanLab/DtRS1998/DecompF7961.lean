/-
SPLIT of window1565 from DecompF6817.lean, FREE-nv-6 task7961.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The chunk covers even offsets 782500000 through
782999998, split into 4 sub-windows of 125000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF7961

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. P0037 page 207, the F recurrence, first quarter of window 1565:
every even offset from 782500000 through 782624998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1565_quarter1 : ∀ x : ℕ, 782500000 ≤ x → x ≤ 782624998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782500000) (x1 := 782624998) (lo := 782500189) (W := 524349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, second quarter of window 1565:
every even offset from 782625000 through 782749998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1565_quarter2 : ∀ x : ℕ, 782625000 ≤ x → x ≤ 782749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782625000) (x1 := 782749998) (lo := 782625189) (W := 524349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, third quarter of window 1565:
every even offset from 782750000 through 782874998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1565_quarter3 : ∀ x : ℕ, 782750000 ≤ x → x ≤ 782874998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782750000) (x1 := 782874998) (lo := 782750189) (W := 524349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF. P0037 page 207, the F recurrence, fourth quarter of window 1565:
every even offset from 782875000 through 782999998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1565_quarter4 : ∀ x : ℕ, 782875000 ≤ x → x ≤ 782999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782875000) (x1 := 782999998) (lo := 782875189) (W := 524349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of window1565 from the four quarter leaves above.
P0037 page 207, the F recurrence, window 1565 of the banded list:
every even offset from 782500000 through 782999998 has a prime small complement
in the banded list. -/
theorem window1565_F7961 : ∀ x : ℕ, 782500000 ≤ x → x ≤ 782999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x / 125000 = 6260 ∨ x / 125000 = 6261 ∨ x / 125000 = 6262 ∨ x / 125000 = 6263 := by
    have h₂ : 782500000 ≤ x := hlo
    have h₃ : x ≤ 782999998 := hhi
    have h₄ : x / 125000 = 6260 ∨ x / 125000 = 6261 ∨ x / 125000 = 6262 ∨ x / 125000 = 6263 := by
      have h₅ : 6260 ≤ x / 125000 := by
        omega
      have h₆ : x / 125000 ≤ 6263 := by
        omega
      interval_cases x / 125000 <;> norm_num at h₂ h₃ ⊢ <;> omega
    exact h₄
  rcases h₁ with (h₁ | h₁ | h₁ | h₁)
  · -- Case x / 125000 = 6260: x ∈ [782500000, 782624999]
    have h₂ : 782500000 ≤ x := hlo
    have h₃ : x ≤ 782624998 := by
      by_contra h
      have h₄ : x ≥ 782624999 := by omega
      have h₅ : x / 125000 ≥ 6261 := by
        omega
      omega
    exact window1565_quarter1 x h₂ h₃ he
  · -- Case x / 125000 = 6261: x ∈ [782625000, 782749999]
    have h₂ : 782625000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 782624999 := by omega
      have h₄ : x / 125000 ≤ 6260 := by
        omega
      omega
    have h₃ : x ≤ 782749998 := by
      by_contra h
      have h₄ : x ≥ 782749999 := by omega
      have h₅ : x / 125000 ≥ 6262 := by
        omega
      omega
    exact window1565_quarter2 x h₂ h₃ he
  · -- Case x / 125000 = 6262: x ∈ [782750000, 782874999]
    have h₂ : 782750000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 782749999 := by omega
      have h₄ : x / 125000 ≤ 6261 := by
        omega
      omega
    have h₃ : x ≤ 782874998 := by
      by_contra h
      have h₄ : x ≥ 782874999 := by omega
      have h₅ : x / 125000 ≥ 6263 := by
        omega
      omega
    exact window1565_quarter3 x h₂ h₃ he
  · -- Case x / 125000 = 6263: x ∈ [782875000, 782999999]
    have h₂ : 782875000 ≤ x := by
      by_contra h
      have h₃ : x ≤ 782874999 := by omega
      have h₄ : x / 125000 ≤ 6262 := by
        omega
      omega
    have h₃ : x ≤ 782999998 := hhi
    exact window1565_quarter4 x h₂ h₃ he

end LeanLab.DtRS1998.DecompF7961