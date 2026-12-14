/-
SPLIT of window1560 from DecompF6817.lean, FREE-nv-11 task7951.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 780000000 through
780499998. This file cuts that interval into five consecutive leaves of
100000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817

namespace LeanLab.DtRS1998.DecompF7951

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: Step 1 of 5. Every even offset from 780000000 through 780099998 has a prime small complement in the banded list. -/
theorem leaf_window1560_1 :
    ∀ x : ℕ, 780000000 ≤ x → x ≤ 780099998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 780000000) (x1 := 780099998) (lo := 780000189)
    (W := 499349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 2 of 5. Every even offset from 780100000 through 780199998 has a prime small complement in the banded list. -/
theorem leaf_window1560_2 :
    ∀ x : ℕ, 780100000 ≤ x → x ≤ 780199998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 780100000) (x1 := 780199998) (lo := 780100189)
    (W := 499349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 3 of 5. Every even offset from 780200000 through 780299998 has a prime small complement in the banded list. -/
theorem leaf_window1560_3 :
    ∀ x : ℕ, 780200000 ≤ x → x ≤ 780299998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 780200000) (x1 := 780299998) (lo := 780200189)
    (W := 499349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 4 of 5. Every even offset from 780300000 through 780399998 has a prime small complement in the banded list. -/
theorem leaf_window1560_4 :
    ∀ x : ℕ, 780300000 ≤ x → x ≤ 780399998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 780300000) (x1 := 780399998) (lo := 780300189)
    (W := 499349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 5 of 5. Every even offset from 780400000 through 780499998 has a prime small complement in the banded list. -/
theorem leaf_window1560_5 :
    ∀ x : ℕ, 780400000 ≤ x → x ≤ 780499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 780400000) (x1 := 780499998) (lo := 780400189)
    (W := 499349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of window1560. The five consecutive leaves cover every
even offset from 780000000 through 780499998. -/
theorem window1560_F7951 : ∀ x : ℕ, 780000000 ≤ x → x ≤ 780499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 780099998
  · exact leaf_window1560_1 x hx0 h1 he
  · by_cases h2 : x ≤ 780199998
    · exact leaf_window1560_2 x (by omega) h2 he
    · by_cases h3 : x ≤ 780299998
      · exact leaf_window1560_3 x (by omega) h3 he
      · by_cases h4 : x ≤ 780399998
        · exact leaf_window1560_4 x (by omega) h4 he
        · exact leaf_window1560_5 x (by omega) hx1 he

#print axioms window1560_F7951

end LeanLab.DtRS1998.DecompF7951
