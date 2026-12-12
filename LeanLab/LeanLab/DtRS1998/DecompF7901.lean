/-
Split of leaf_chunk50_2 from DecompF6769.lean (FREE-nv-4 task7901).
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.

Repair of the branch free-nv-4/task7901: the four window leaves this file
carried as sorries are now proved, each by the kernel-checked certificate
Certificate294.offset_window at its own offsets, the same route the windows in
Table2Band200Windows0.lean take. All five statements are unchanged, the
namespace and the import are unchanged, and the file has no sorry left, so the
assembly leaf_chunk50_2_F7901 is now a proof of main's leaf_chunk50_2 statement
under the suffix name rather than a re-cut that cites open leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6769

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 504000000 through 504499998 has a prime small complement in the banded list. Window 10008, proved by Certificate294.offset_window at lo = 504000189. -/
theorem leaf_chunk50_2_window0 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 504499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504000000) (x1 := 504499998) (lo := 504000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 504500000 through 504999998 has a prime small complement in the banded list. Window 10009, proved by Certificate294.offset_window at lo = 504500189. -/
theorem leaf_chunk50_2_window1 : ∀ x : ℕ, 504500000 ≤ x → x ≤ 504999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504500000) (x1 := 504999998) (lo := 504500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 505000000 through 505499998 has a prime small complement in the banded list. Window 10010, proved by Certificate294.offset_window at lo = 505000189. -/
theorem leaf_chunk50_2_window2 : ∀ x : ℕ, 505000000 ≤ x → x ≤ 505499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 505000000) (x1 := 505499998) (lo := 505000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 505500000 through 505999998 has a prime small complement in the banded list. Window 10011, proved by Certificate294.offset_window at lo = 505500189. -/
theorem leaf_chunk50_2_window3 : ∀ x : ℕ, 505500000 ≤ x → x ≤ 505999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 505500000) (x1 := 505999998) (lo := 505500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly theorem for leaf_chunk50_2: every even offset from 504000000 through 505999998 has a prime small complement in the banded list. Proved from the 4 window leaves above. -/
theorem leaf_chunk50_2_F7901 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 505999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 505999998 := hhi
  have h₂ : 504000000 ≤ x := hlo
  -- Split into the 4 window ranges
  have h₃ : x ≤ 504499998 ∨ (504500000 ≤ x ∧ x ≤ 504999998) ∨ (505000000 ≤ x ∧ x ≤ 505499998) ∨ (505500000 ≤ x ∧ x ≤ 505999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃)
  · -- Case: 504000000 ≤ x ≤ 504499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_2_window0 x h₂ h₃ he
    exact h₄
  · -- Case: 504500000 ≤ x ≤ 504999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_2_window1 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 505000000 ≤ x ≤ 505499998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_2_window2 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 505500000 ≤ x ≤ 505999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_2_window3 x h₃.1 h₃.2 he
    exact h₄

end LeanLab.DtRS1998.Table2Band200