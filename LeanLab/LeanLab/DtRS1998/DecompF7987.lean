/-
SPLIT of window1574 from LeanLab.DtRS1998.DecompF6817, FREE-nv-15 task7987.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The window covers even offsets 787000000 through
787499998, split into 5 sub-windows of 100000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6817

namespace LeanLab.DtRS1998.DecompF7987

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. Sub-window 0 of window1574: every even offset from 787000000 through
787099998 has a prime small complement in the banded list. One kernel check. -/
theorem window1574_sub0 : ∀ x : ℕ, 787000000 ≤ x → x ≤ 787099998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787000000) (x1 := 787099998)
    (lo := 787000189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-window 1 of window1574: every even offset from 787100000 through
787199998 has a prime small complement in the banded list. One kernel check. -/
theorem window1574_sub1 : ∀ x : ℕ, 787100000 ≤ x → x ≤ 787199998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787100000) (x1 := 787199998)
    (lo := 787100189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-window 2 of window1574: every even offset from 787200000 through
787299998 has a prime small complement in the banded list. One kernel check. -/
theorem window1574_sub2 : ∀ x : ℕ, 787200000 ≤ x → x ≤ 787299998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787200000) (x1 := 787299998)
    (lo := 787200189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-window 3 of window1574: every even offset from 787300000 through
787399998 has a prime small complement in the banded list. One kernel check. -/
theorem window1574_sub3 : ∀ x : ℕ, 787300000 ≤ x → x ≤ 787399998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787300000) (x1 := 787399998)
    (lo := 787300189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-window 4 of window1574: every even offset from 787400000 through
787499998 has a prime small complement in the banded list. One kernel check. -/
theorem window1574_sub4 : ∀ x : ℕ, 787400000 ≤ x → x ≤ 787499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 787400000) (x1 := 787499998)
    (lo := 787400189) (W := 899349) (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2]) (by decide +kernel)
    (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of window1574 from the 5 sub-window leaves above.
P0037 page 207, the F recurrence, window 1574 of the banded list:
every even offset from 787000000 through 787499998 has a prime small complement
in the banded list. -/
theorem window1574_F7987 : ∀ x : ℕ, 787000000 ≤ x → x ≤ 787499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 100000 = k
  have h1 : 7870 ≤ k := by omega
  have h2 : k ≤ 7874 := by omega
  interval_cases k
  · exact window1574_sub0 x (by omega) (by omega) he
  · exact window1574_sub1 x (by omega) (by omega) he
  · exact window1574_sub2 x (by omega) (by omega) he
  · exact window1574_sub3 x (by omega) (by omega) he
  · exact window1574_sub4 x (by omega) (by omega) he

end LeanLab.DtRS1998.DecompF7987
