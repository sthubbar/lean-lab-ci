/-
SPLIT of Table2Band200.cover_chunk28 for FREE-nv-7 task6726.
P0037 Section 2 page 207 and Table 2 page 214 row 200.
AI wrote the Lean code. Binary Goldbach is open.

The ten million offset range is divided into four consecutive blocks of
2500000 integers. Each block contains five of the 500000 integer windows
used by the shifted prime sieve. The assembly selects a block by comparing
the input with the three internal endpoints.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6726

open LeanLab LeanLab.DtRS1998.DQ3
open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked window 560 of the shifted prime sieve: even offsets
280000000 through 280499998. -/
theorem w560 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 280499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 280000000) (x1 := 280499998) (lo := 280000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 561 of the shifted prime sieve: even offsets
280500000 through 280999998. -/
theorem w561 : ∀ x : ℕ, 280500000 ≤ x → x ≤ 280999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 280500000) (x1 := 280999998) (lo := 280500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 562 of the shifted prime sieve: even offsets
281000000 through 281499998. -/
theorem w562 : ∀ x : ℕ, 281000000 ≤ x → x ≤ 281499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 281000000) (x1 := 281499998) (lo := 281000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 563 of the shifted prime sieve: even offsets
281500000 through 281999998. -/
theorem w563 : ∀ x : ℕ, 281500000 ≤ x → x ≤ 281999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 281500000) (x1 := 281999998) (lo := 281500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 564 of the shifted prime sieve: even offsets
282000000 through 282499998. -/
theorem w564 : ∀ x : ℕ, 282000000 ≤ x → x ≤ 282499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 282000000) (x1 := 282499998) (lo := 282000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 565 of the shifted prime sieve: even offsets
282500000 through 282999998. -/
theorem w565 : ∀ x : ℕ, 282500000 ≤ x → x ≤ 282999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 282500000) (x1 := 282999998) (lo := 282500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 566 of the shifted prime sieve: even offsets
283000000 through 283499998. -/
theorem w566 : ∀ x : ℕ, 283000000 ≤ x → x ≤ 283499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 283000000) (x1 := 283499998) (lo := 283000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 567 of the shifted prime sieve: even offsets
283500000 through 283999998. -/
theorem w567 : ∀ x : ℕ, 283500000 ≤ x → x ≤ 283999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 283500000) (x1 := 283999998) (lo := 283500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 568 of the shifted prime sieve: even offsets
284000000 through 284499998. -/
theorem w568 : ∀ x : ℕ, 284000000 ≤ x → x ≤ 284499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 284000000) (x1 := 284499998) (lo := 284000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 569 of the shifted prime sieve: even offsets
284500000 through 284999998. -/
theorem w569 : ∀ x : ℕ, 284500000 ≤ x → x ≤ 284999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 284500000) (x1 := 284999998) (lo := 284500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 570 of the shifted prime sieve: even offsets
285000000 through 285499998. -/
theorem w570 : ∀ x : ℕ, 285000000 ≤ x → x ≤ 285499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 285000000) (x1 := 285499998) (lo := 285000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 571 of the shifted prime sieve: even offsets
285500000 through 285999998. -/
theorem w571 : ∀ x : ℕ, 285500000 ≤ x → x ≤ 285999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 285500000) (x1 := 285999998) (lo := 285500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 572 of the shifted prime sieve: even offsets
286000000 through 286499998. -/
theorem w572 : ∀ x : ℕ, 286000000 ≤ x → x ≤ 286499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 286000000) (x1 := 286499998) (lo := 286000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 573 of the shifted prime sieve: even offsets
286500000 through 286999998. -/
theorem w573 : ∀ x : ℕ, 286500000 ≤ x → x ≤ 286999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 286500000) (x1 := 286999998) (lo := 286500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 574 of the shifted prime sieve: even offsets
287000000 through 287499998. -/
theorem w574 : ∀ x : ℕ, 287000000 ≤ x → x ≤ 287499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 287000000) (x1 := 287499998) (lo := 287000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 575 of the shifted prime sieve: even offsets
287500000 through 287999998. -/
theorem w575 : ∀ x : ℕ, 287500000 ≤ x → x ≤ 287999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 287500000) (x1 := 287999998) (lo := 287500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 576 of the shifted prime sieve: even offsets
288000000 through 288499998. -/
theorem w576 : ∀ x : ℕ, 288000000 ≤ x → x ≤ 288499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 288000000) (x1 := 288499998) (lo := 288000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 577 of the shifted prime sieve: even offsets
288500000 through 288999998. -/
theorem w577 : ∀ x : ℕ, 288500000 ≤ x → x ≤ 288999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 288500000) (x1 := 288999998) (lo := 288500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 578 of the shifted prime sieve: even offsets
289000000 through 289499998. -/
theorem w578 : ∀ x : ℕ, 289000000 ≤ x → x ≤ 289499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 289000000) (x1 := 289499998) (lo := 289000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked window 579 of the shifted prime sieve: even offsets
289500000 through 289999998. -/
theorem w579 : ∀ x : ℕ, 289500000 ≤ x → x ≤ 289999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 289500000) (x1 := 289999998) (lo := 289500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF. First five sieve windows: every even x from 280000000 through
282499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_block0 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 282499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 280499998
  · exact w560 x hlo h1 he
  by_cases h2 : x ≤ 280999998
  · exact w561 x (by omega) h2 he
  by_cases h3 : x ≤ 281499998
  · exact w562 x (by omega) h3 he
  by_cases h4 : x ≤ 281999998
  · exact w563 x (by omega) h4 he
  exact w564 x (by omega) hhi he

/-- LEAF. Second five sieve windows: every even x from 282500000 through
284999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_block1 : ∀ x : ℕ, 282500000 ≤ x → x ≤ 284999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 282999998
  · exact w565 x hlo h1 he
  by_cases h2 : x ≤ 283499998
  · exact w566 x (by omega) h2 he
  by_cases h3 : x ≤ 283999998
  · exact w567 x (by omega) h3 he
  by_cases h4 : x ≤ 284499998
  · exact w568 x (by omega) h4 he
  exact w569 x (by omega) hhi he

/-- LEAF. Third five sieve windows: every even x from 285000000 through
287499998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_block2 : ∀ x : ℕ, 285000000 ≤ x → x ≤ 287499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 285499998
  · exact w570 x hlo h1 he
  by_cases h2 : x ≤ 285999998
  · exact w571 x (by omega) h2 he
  by_cases h3 : x ≤ 286499998
  · exact w572 x (by omega) h3 he
  by_cases h4 : x ≤ 286999998
  · exact w573 x (by omega) h4 he
  exact w574 x (by omega) hhi he

/-- LEAF. Last five sieve windows: every even x from 287500000 through
289999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_block3 : ∀ x : ℕ, 287500000 ≤ x → x ≤ 289999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 287999998
  · exact w575 x hlo h1 he
  by_cases h2 : x ≤ 288499998
  · exact w576 x (by omega) h2 he
  by_cases h3 : x ≤ 288999998
  · exact w577 x (by omega) h3 he
  by_cases h4 : x ≤ 289499998
  · exact w578 x (by omega) h4 he
  exact w579 x (by omega) hhi he

/-- The four consecutive blocks cover the original ten million offset range. -/
theorem cover_chunk28_F6726 : ∀ x : ℕ, 280000000 ≤ x → x ≤ 289999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h0 : x ≤ 282499998
  · exact leaf_block0 x hlo h0 he
  by_cases h1 : x ≤ 284999998
  · exact leaf_block1 x (by omega) h1 he
  by_cases h2 : x ≤ 287499998
  · exact leaf_block2 x (by omega) h2 he
  exact leaf_block3 x (by omega) hhi he

#print axioms cover_chunk28_F6726

end LeanLab.DtRS1998.DecompF6726
