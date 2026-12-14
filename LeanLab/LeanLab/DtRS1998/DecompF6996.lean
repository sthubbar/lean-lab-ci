/-
Split of leaf_chunk50_3 (FREE-or-1 task6996).
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6769

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: Window 1012 of the banded list covers even offsets 506000000 through 506499998. -/
theorem leaf_chunk50_3_window1012 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 506499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 506000000) (x1 := 506499998) (lo := 506000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: Window 1013 of the banded list covers even offsets 506500000 through 506999998. -/
theorem leaf_chunk50_3_window1013 : ∀ x : ℕ, 506500000 ≤ x → x ≤ 506999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 506500000) (x1 := 506999998) (lo := 506500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: Window 1014 of the banded list covers even offsets 507000000 through 507499998. -/
theorem leaf_chunk50_3_window1014 : ∀ x : ℕ, 507000000 ≤ x → x ≤ 507499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 507000000) (x1 := 507499998) (lo := 507000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF: Window 1015 of the banded list covers even offsets 507500000 through 507999998. -/
theorem leaf_chunk50_3_window1015 : ∀ x : ℕ, 507500000 ≤ x → x ≤ 507999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 507500000) (x1 := 507999998) (lo := 507500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- Assembly theorem for leaf_chunk50_3: every even offset from 506000000 through 507999998 has a prime small complement in the banded list. Proved from the 4 window leaves above. -/
theorem leaf_chunk50_3_F6996 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 507999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 507999998 := hhi
  have h₂ : 506000000 ≤ x := hlo
  -- Split into the 4 window ranges
  have h₃ : x ≤ 506499998 ∨ (506500000 ≤ x ∧ x ≤ 506999998) ∨ (507000000 ≤ x ∧ x ≤ 507499998) ∨ (507500000 ≤ x ∧ x ≤ 507999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃)
  · -- Case: 506000000 ≤ x ≤ 506499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_3_window1012 x h₂ h₃ he
    exact h₄
  · -- Case: 506500000 ≤ x ≤ 506999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_3_window1013 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 507000000 ≤ x ≤ 507499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_3_window1014 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 507500000 ≤ x ≤ 507999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_3_window1015 x h₃.1 h₃.2 he
    exact h₄

end LeanLab.DtRS1998.Table2Band200