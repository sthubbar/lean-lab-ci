/-
SPLIT of window1564_part1 from DecompF7960.lean, FREE-nv-9 task8242.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 782100000 through
782199998.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF7960
import LeanLab.task7974.DecompLeavesB7974

namespace LeanLab.DtRS1998.DecompF8242

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, first sub-window of window1564_part1:
every even offset from 782100000 through 782119998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1_0 : ∀ x : ℕ, 782100000 ≤ x → x ≤ 782119998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 782100000) (x1 := 782119998) (lo := 782100189) (W := 419349)
        (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, second sub-window of window1564_part1:
every even offset from 782120000 through 782139998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1_1 : ∀ x : ℕ, 782120000 ≤ x → x ≤ 782139998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.window1564_part1_1_F7974

/-- LEAF: P0037 page 207, the F recurrence, third sub-window of window1564_part1:
every even offset from 782140000 through 782159998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1_2 : ∀ x : ℕ, 782140000 ≤ x → x ≤ 782159998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.window1564_part1_2_F7974

/-- LEAF: P0037 page 207, the F recurrence, fourth sub-window of window1564_part1:
every even offset from 782160000 through 782179998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1_3 : ∀ x : ℕ, 782160000 ≤ x → x ≤ 782179998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.window1564_part1_3_F7974

/-- LEAF: P0037 page 207, the F recurrence, fifth sub-window of window1564_part1:
every even offset from 782180000 through 782199998 has a prime small complement
in the banded list. One kernel check. -/
theorem window1564_part1_4 : ∀ x : ℕ, 782180000 ≤ x → x ≤ 782199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesB7974.window1564_part1_4_F7974

/-- Assembly of window1564_part1 from the 5 sub-window leaves above.
P0037 page 207, the F recurrence, window 1564 part 1 of the banded list:
every even offset from 782100000 through 782199998 has a prime small complement
in the banded list. -/
theorem window1564_part1_F8242 : ∀ x : ℕ, 782100000 ≤ x → x ≤ 782199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 782199998 := hhi
  have h₂ : 782100000 ≤ x := hlo
  -- Split into 5 sub-windows of 20000 each
  have h₃ : x < 782120000 ∨ 782120000 ≤ x ∧ x < 782140000 ∨ 782140000 ≤ x ∧ x < 782160000 ∨ 782160000 ≤ x ∧ x < 782180000 ∨ 782180000 ≤ x := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃)
  · -- Case: 782100000 ≤ x < 782120000
    have h₄ : 782100000 ≤ x := h₂
    have h₅ : x ≤ 782119998 := by omega
    exact window1564_part1_0 x h₄ h₅ he
  · -- Case: 782120000 ≤ x < 782140000
    have h₄ : 782120000 ≤ x := h₃.1
    have h₅ : x ≤ 782139998 := by omega
    exact window1564_part1_1 x h₄ h₅ he
  · -- Case: 782140000 ≤ x < 782160000
    have h₄ : 782140000 ≤ x := h₃.1
    have h₅ : x ≤ 782159998 := by omega
    exact window1564_part1_2 x h₄ h₅ he
  · -- Case: 782160000 ≤ x < 782180000
    have h₄ : 782160000 ≤ x := h₃.1
    have h₅ : x ≤ 782179998 := by omega
    exact window1564_part1_3 x h₄ h₅ he
  · -- Case: 782180000 ≤ x
    have h₄ : 782180000 ≤ x := h₃
    have h₅ : x ≤ 782199998 := h₁
    exact window1564_part1_4 x h₄ h₅ he

end LeanLab.DtRS1998.DecompF8242