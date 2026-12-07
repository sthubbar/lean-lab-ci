/-
Split of `Table2Band200Leaves.cover_chunk69`.

The target asks for a prime complement from the banded list for every even number
from 690000000 through 699999998. This file cuts that interval into eight
consecutive coverage windows. Each window is a separate finite estimate, and the
assembly selects the unique window containing the input.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: the first coverage estimate. Every even number from 690000000 through
691249998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window1 :
    ∀ x : ℕ, 690000000 ≤ x → x ≤ 691249998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 690000000) (x1 := 691249998) (lo := 690000189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the second coverage estimate. Every even number from 691250000 through
692499998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window2 :
    ∀ x : ℕ, 691250000 ≤ x → x ≤ 692499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 691250000) (x1 := 692499998) (lo := 691250189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the third coverage estimate. Every even number from 692500000 through
693749998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window3 :
    ∀ x : ℕ, 692500000 ≤ x → x ≤ 693749998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 692500000) (x1 := 693749998) (lo := 692500189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the fourth coverage estimate. Every even number from 693750000 through
694999998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window4 :
    ∀ x : ℕ, 693750000 ≤ x → x ≤ 694999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 693750000) (x1 := 694999998) (lo := 693750189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the fifth coverage estimate. Every even number from 695000000 through
696249998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window5 :
    ∀ x : ℕ, 695000000 ≤ x → x ≤ 696249998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 695000000) (x1 := 696249998) (lo := 695000189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the sixth coverage estimate. Every even number from 696250000 through
697499998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window6 :
    ∀ x : ℕ, 696250000 ≤ x → x ≤ 697499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 696250000) (x1 := 697499998) (lo := 696250189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the seventh coverage estimate. Every even number from 697500000 through
698749998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window7 :
    ∀ x : ℕ, 697500000 ≤ x → x ≤ 698749998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 697500000) (x1 := 698749998) (lo := 697500189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: the eighth coverage estimate. Every even number from 698750000 through
699999998 has a prime complement in the banded list. -/
theorem leaf_chunk69_window8 :
    ∀ x : ℕ, 698750000 ≤ x → x ≤ 699999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 698750000) (x1 := 699999998) (lo := 698750189) (W := 1649349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly of the eight window estimates. Their intervals are consecutive, so
every even number in the target interval is handled by exactly one window. -/
theorem cover_chunk69_F6807 : ∀ x : ℕ, 690000000 ≤ x → x ≤ 699999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 691249998
  · exact leaf_chunk69_window1 x (by omega) (by omega) he
  · by_cases h2 : x ≤ 692499998
    · exact leaf_chunk69_window2 x (by omega) (by omega) he
    · by_cases h3 : x ≤ 693749998
      · exact leaf_chunk69_window3 x (by omega) (by omega) he
      · by_cases h4 : x ≤ 694999998
        · exact leaf_chunk69_window4 x (by omega) (by omega) he
        · by_cases h5 : x ≤ 696249998
          · exact leaf_chunk69_window5 x (by omega) (by omega) he
          · by_cases h6 : x ≤ 697499998
            · exact leaf_chunk69_window6 x (by omega) (by omega) he
            · by_cases h7 : x ≤ 698749998
              · exact leaf_chunk69_window7 x (by omega) (by omega) he
              · exact leaf_chunk69_window8 x (by omega) (by omega) he

#print axioms cover_chunk69_F6807

end LeanLab.DtRS1998.Table2Band200
