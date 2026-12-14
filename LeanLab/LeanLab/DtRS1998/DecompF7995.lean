/-
SPLIT of window1576 from DecompF6817.lean, FREE-nv-4 task7995.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 788000000 through
788499998, split into five leaves of width 100000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817

namespace LeanLab.DtRS1998.DecompF7995

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First fifth of window 1576: every even offset from 788000000 through 788099998 has a prime small complement in the banded list. One kernel check on a sub-range strictly smaller than the target window. -/
theorem leaf_window1576_first_fifth : ∀ x : ℕ, 788000000 ≤ x → x ≤ 788099998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 788000000) (x1 := 788099998) (lo := 788000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Second fifth of window 1576: every even offset from 788100000 through 788199998 has a prime small complement in the banded list. One kernel check on a sub-range strictly smaller than the target window. -/
theorem leaf_window1576_second_fifth : ∀ x : ℕ, 788100000 ≤ x → x ≤ 788199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 788100000) (x1 := 788199998) (lo := 788100189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Third fifth of window 1576: every even offset from 788200000 through 788299998 has a prime small complement in the banded list. One kernel check on a sub-range strictly smaller than the target window. -/
theorem leaf_window1576_third_fifth : ∀ x : ℕ, 788200000 ≤ x → x ≤ 788299998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 788200000) (x1 := 788299998) (lo := 788200189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Fourth fifth of window 1576: every even offset from 788300000 through 788399998 has a prime small complement in the banded list. One kernel check on a sub-range strictly smaller than the target window. -/
theorem leaf_window1576_fourth_fifth : ∀ x : ℕ, 788300000 ≤ x → x ≤ 788399998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 788300000) (x1 := 788399998) (lo := 788300189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Fifth fifth of window 1576: every even offset from 788400000 through 788499998 has a prime small complement in the banded list. One kernel check on a sub-range strictly smaller than the target window. -/
theorem leaf_window1576_fifth_fifth : ∀ x : ℕ, 788400000 ≤ x → x ≤ 788499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 788400000) (x1 := 788499998) (lo := 788400189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the split of window1576: the five fifth-range leaves cover the whole window by four consecutive range comparisons. -/
theorem window1576_F7995 : ∀ x : ℕ, 788000000 ≤ x → x ≤ 788499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 788099998
  · exact leaf_window1576_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 788199998
    · exact leaf_window1576_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 788299998
      · exact leaf_window1576_third_fifth x (by omega) h3 he
      · by_cases h4 : x ≤ 788399998
        · exact leaf_window1576_fourth_fifth x (by omega) h4 he
        · exact leaf_window1576_fifth_fifth x (by omega) hx1 he

#print axioms window1576_F7995

end LeanLab.DtRS1998.DecompF7995
