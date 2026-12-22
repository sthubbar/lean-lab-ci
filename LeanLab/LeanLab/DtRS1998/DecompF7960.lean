/-
SPLIT of window1564 from DecompF6817.lean, FREE-nv-4 task7960.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 782000000 through
782499998.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817
import LeanLab.task7974.LeavesF7951F7960

namespace LeanLab.DtRS1998.DecompF7960

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, first sub-window of window 1564:
every even offset from 782000000 through 782099998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part0 : ∀ x : ℕ, 782000000 ≤ x → x ≤ 782099998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.LeavesF7951F7960.window1564_part0_F7974

/-- LEAF: P0037 page 207, the F recurrence, second sub-window of window 1564:
every even offset from 782100000 through 782199998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1 : ∀ x : ℕ, 782100000 ≤ x → x ≤ 782199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.LeavesF7951F7960.window1564_part1_F7974

/-- LEAF: P0037 page 207, the F recurrence, third sub-window of window 1564:
every even offset from 782200000 through 782299998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part2 : ∀ x : ℕ, 782200000 ≤ x → x ≤ 782299998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.LeavesF7951F7960.window1564_part2_F7974

/-- LEAF: P0037 page 207, the F recurrence, fourth sub-window of window 1564:
every even offset from 782300000 through 782399998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part3 : ∀ x : ℕ, 782300000 ≤ x → x ≤ 782399998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.LeavesF7951F7960.window1564_part3_F7974

/-- LEAF: P0037 page 207, the F recurrence, fifth sub-window of window 1564:
every even offset from 782400000 through 782499998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part4 : ∀ x : ℕ, 782400000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.LeavesF7951F7960.window1564_part4_F7974

/-- Assembly of window1564 from the 5 sub-window leaves above.
P0037 page 207, the F recurrence, window 1564 of the banded list:
every even offset from 782000000 through 782499998 has a prime small complement
in the banded list. -/
theorem window1564_F7960 : ∀ x : ℕ, 782000000 ≤ x → x ≤ 782499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 782499998 := hhi
  have h₂ : 782000000 ≤ x := hlo
  -- Split into 5 sub-windows of 100000 each
  have h₃ : x < 782100000 ∨ 782100000 ≤ x ∧ x < 782200000 ∨ 782200000 ≤ x ∧ x < 782300000 ∨ 782300000 ≤ x ∧ x < 782400000 ∨ 782400000 ≤ x := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃)
  · -- Case: 782000000 ≤ x < 782100000
    have h₄ : 782000000 ≤ x := h₂
    have h₅ : x ≤ 782099998 := by omega
    exact window1564_part0 x h₄ h₅ he
  · -- Case: 782100000 ≤ x < 782200000
    have h₄ : 782100000 ≤ x := h₃.1
    have h₅ : x ≤ 782199998 := by omega
    exact window1564_part1 x h₄ h₅ he
  · -- Case: 782200000 ≤ x < 782300000
    have h₄ : 782200000 ≤ x := h₃.1
    have h₅ : x ≤ 782299998 := by omega
    exact window1564_part2 x h₄ h₅ he
  · -- Case: 782300000 ≤ x < 782400000
    have h₄ : 782300000 ≤ x := h₃.1
    have h₅ : x ≤ 782399998 := by omega
    exact window1564_part3 x h₄ h₅ he
  · -- Case: 782400000 ≤ x
    have h₄ : 782400000 ≤ x := h₃
    have h₅ : x ≤ 782499998 := h₁
    exact window1564_part4 x h₄ h₅ he

end LeanLab.DtRS1998.DecompF7960