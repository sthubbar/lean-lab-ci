/-
SPLIT of window1575 from DecompF6817.lean, FREE-nv-14 task7991.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 787500000 through
787999998, split into 5 sub-windows of 100000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompF7991

open LeanLab.DtRS1998.Table2Band200
open LeanLab.DtRS1998

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207 F recurrence, window 1575 sub-window 1. Every even offset
from 787500000 through 787599998 has a prime small complement in the banded list.
One kernel check. -/
theorem window1575_sub0 : ∀ x : ℕ, 787500000 ≤ x → x ≤ 787599998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787500000) (x1 := 787599998)
    (lo := 787500189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207 F recurrence, window 1575 sub-window 2. Every even offset
from 787600000 through 787699998 has a prime small complement in the banded list.
One kernel check. -/
theorem window1575_sub1 : ∀ x : ℕ, 787600000 ≤ x → x ≤ 787699998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787600000) (x1 := 787699998)
    (lo := 787600189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207 F recurrence, window 1575 sub-window 3. Every even offset
from 787700000 through 787799998 has a prime small complement in the banded list.
One kernel check. -/
theorem window1575_sub2 : ∀ x : ℕ, 787700000 ≤ x → x ≤ 787799998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787700000) (x1 := 787799998)
    (lo := 787700189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207 F recurrence, window 1575 sub-window 4. Every even offset
from 787800000 through 787899998 has a prime small complement in the banded list.
One kernel check. -/
theorem window1575_sub3 : ∀ x : ℕ, 787800000 ≤ x → x ≤ 787899998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787800000) (x1 := 787899998)
    (lo := 787800189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207 F recurrence, window 1575 sub-window 5. Every even offset
from 787900000 through 787999998 has a prime small complement in the banded list.
One kernel check. -/
theorem window1575_sub4 : ∀ x : ℕ, 787900000 ≤ x → x ≤ 787999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787900000) (x1 := 787999998)
    (lo := 787900189) (W := 500000) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel)
    (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of window1575 from the 5 sub-window leaves above.
P0037 page 207, the F recurrence, window 1575 of the banded list:
every even offset from 787500000 through 787999998 has a prime small complement
in the banded list. -/
theorem window1575_F7991 : ∀ x : ℕ, 787500000 ≤ x → x ≤ 787999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 787999998 := hhi
  have h₂ : 787500000 ≤ x := hlo
  -- Split into 5 cases based on which sub-window x falls into
  have h₃ : x ≤ 787599998 ∨ (787600000 ≤ x ∧ x ≤ 787699998) ∨ (787700000 ≤ x ∧ x ≤ 787799998) ∨ (787800000 ≤ x ∧ x ≤ 787899998) ∨ (787900000 ≤ x ∧ x ≤ 787999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃)
  · -- Case: 787500000 ≤ x ≤ 787599998
    exact window1575_sub0 x h₂ h₃ he
  · -- Case: 787600000 ≤ x ≤ 787699998
    exact window1575_sub1 x h₃.1 h₃.2 he
  · -- Case: 787700000 ≤ x ≤ 787799998
    exact window1575_sub2 x h₃.1 h₃.2 he
  · -- Case: 787800000 ≤ x ≤ 787899998
    exact window1575_sub3 x h₃.1 h₃.2 he
  · -- Case: 787900000 ≤ x ≤ 787999998
    exact window1575_sub4 x h₃.1 h₃.2 he

end LeanLab.DtRS1998.DecompF7991