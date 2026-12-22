/-
Decomposition for cover_chunk50 (FREE-nv-6 task6769).
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.DecompLeavesA7974

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 500000000 through 501999998 has a prime small complement in the banded list. Union of windows 10000-10003. -/
theorem leaf_chunk50_0 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 501999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk50_0_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 502000000 through 503999998 has a prime small complement in the banded list. Union of windows 10004-10007. -/
theorem leaf_chunk50_1 : ∀ x : ℕ, 502000000 ≤ x → x ≤ 503999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk50_1_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 504000000 through 505999998 has a prime small complement in the banded list. Union of windows 10008-10011. -/
theorem leaf_chunk50_2 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 505999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hlo hhi he
      have hsplit : x ≤ 504499998 ∨
          (504500000 ≤ x ∧ x ≤ 504999998) ∨
          (505000000 ≤ x ∧ x ≤ 505499998) ∨
          (505500000 ≤ x ∧ x ≤ 505999998) := by
        omega
      rcases hsplit with h | h | h | h
      · exact Certificate294.offset_window (x0 := 504000000) (x1 := 504499998)
          (lo := 504000189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hlo h (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 504500000) (x1 := 504999998)
          (lo := 504500189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h.1 h.2 (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 505000000) (x1 := 505499998)
          (lo := 505000189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h.1 h.2 (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 505500000) (x1 := 505999998)
          (lo := 505500189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) h.1 h.2 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 506000000 through 507999998 has a prime small complement in the banded list. Union of windows 10012-10015. -/
theorem leaf_chunk50_3 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 507999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk50_3_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 508000000 through 509999998 has a prime small complement in the banded list. Union of windows 10016-10019. -/
theorem leaf_chunk50_4 : ∀ x : ℕ, 508000000 ≤ x → x ≤ 509999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk50_4_F7974

/-- Assembly theorem for cover_chunk50: every even offset from 500000000 through 509999998 has a prime small complement in the banded list. Proved from the 5 leaves above. -/
theorem cover_chunk50_F6769 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 509999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 509999998 := hhi
  have h₂ : 500000000 ≤ x := hlo
  -- Split into the 5 leaf ranges
  have h₃ : x ≤ 501999998 ∨ (502000000 ≤ x ∧ x ≤ 503999998) ∨ (504000000 ≤ x ∧ x ≤ 505999998) ∨ (506000000 ≤ x ∧ x ≤ 507999998) ∨ (508000000 ≤ x ∧ x ≤ 509999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃)
  · -- Case: 500000000 ≤ x ≤ 501999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_0 x h₂ h₃ he
    exact h₄
  · -- Case: 502000000 ≤ x ≤ 503999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_1 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 504000000 ≤ x ≤ 505999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_2 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 506000000 ≤ x ≤ 507999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_3 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 508000000 ≤ x ≤ 509999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk50_4 x h₃.1 h₃.2 he
    exact h₄

end LeanLab.DtRS1998.Table2Band200