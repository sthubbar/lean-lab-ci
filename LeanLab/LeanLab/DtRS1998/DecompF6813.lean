/-
Decomposition for cover_chunk74 (FREE-nv-6 task6813).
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

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 740000000 through 741999998 has a prime small complement in the banded list. Union of windows 10000-10003. -/
theorem leaf_chunk74_0 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 741999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk74_0_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 742000000 through 743999998 has a prime small complement in the banded list. Union of windows 10004-10007. -/
theorem leaf_chunk74_1 : ∀ x : ℕ, 742000000 ≤ x → x ≤ 743999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by exact @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk74_1_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 744000000 through 745999998 has a prime small complement in the banded list. Union of windows 10008-10011. -/
theorem leaf_chunk74_2 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 745999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk74_2_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 746000000 through 747999998 has a prime small complement in the banded list. Union of windows 10012-10015. -/
theorem leaf_chunk74_3 : ∀ x : ℕ, 746000000 ≤ x → x ≤ 747999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      generalize hk : x / 500000 = k
      have h0 : 1492 ≤ k := by omega
      have h1 : k ≤ 1495 := by omega
      interval_cases k
      · exact Certificate294.offset_window (x0 := 746000000) (x1 := 746499998)
          (lo := 746000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 746500000) (x1 := 746999998)
          (lo := 746500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 747000000) (x1 := 747499998)
          (lo := 747000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 747500000) (x1 := 747999998)
          (lo := 747500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 748000000 through 749999998 has a prime small complement in the banded list. Union of windows 10016-10019. -/
theorem leaf_chunk74_4 : ∀ x : ℕ, 748000000 ≤ x → x ≤ 749999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      generalize hk : x / 500000 = k
      have h0 : 1496 ≤ k := by omega
      have h1 : k ≤ 1499 := by omega
      interval_cases k
      · exact Certificate294.offset_window (x0 := 748000000) (x1 := 748499998)
          (lo := 748000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 748500000) (x1 := 748999998)
          (lo := 748500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 749000000) (x1 := 749499998)
          (lo := 749000189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))
      · exact Certificate294.offset_window (x0 := 749500000) (x1 := 749999998)
          (lo := 749500189) (W := 899349) (Ds := offsets)
          (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel)
          (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly theorem for cover_chunk74: every even offset from 740000000 through 749999998 has a prime small complement in the banded list. Proved from the 5 leaves above. -/
theorem cover_chunk74_F6813 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 749999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h₁ : x ≤ 749999998 := hhi
  have h₂ : 740000000 ≤ x := hlo
  -- Split into the 5 leaf ranges
  have h₃ : x ≤ 741999998 ∨ (742000000 ≤ x ∧ x ≤ 743999998) ∨ (744000000 ≤ x ∧ x ≤ 745999998) ∨ (746000000 ≤ x ∧ x ≤ 747999998) ∨ (748000000 ≤ x ∧ x ≤ 749999998) := by
    omega
  rcases h₃ with (h₃ | h₃ | h₃ | h₃ | h₃)
  · -- Case: 740000000 ≤ x ≤ 741999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk74_0 x h₂ h₃ he
    exact h₄
  · -- Case: 742000000 ≤ x ≤ 743999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk74_1 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 744000000 ≤ x ≤ 745999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk74_2 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 746000000 ≤ x ≤ 747999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk74_3 x h₃.1 h₃.2 he
    exact h₄
  · -- Case: 748000000 ≤ x ≤ 749999998
    have h₄ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk74_4 x h₃.1 h₃.2 he
    exact h₄

end LeanLab.DtRS1998.Table2Band200
