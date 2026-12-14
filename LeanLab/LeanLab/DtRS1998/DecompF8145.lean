/-
SPLIT of cover_chunk55 from Table2Band200Leaves.lean, FREE-nv-5 task8145.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. The chunk covers even offsets 550000000 through
559999998. This file cuts that interval into five consecutive leaves of
2000000 each.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8145

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked coverage of even offsets 550000000 through 551999998,
using one shifted prime bitmap window. -/
private theorem window_f8145_0 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 551999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 550000000) (x1 := 551999998) (lo := 550000189) (W := 2399349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage of even offsets 552000000 through 553999998,
using one shifted prime bitmap window. -/
private theorem window_f8145_1 : ∀ x : ℕ, 552000000 ≤ x → x ≤ 553999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 552000000) (x1 := 553999998) (lo := 552000189) (W := 2399349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage of even offsets 554000000 through 555999998,
using one shifted prime bitmap window. -/
private theorem window_f8145_2 : ∀ x : ℕ, 554000000 ≤ x → x ≤ 555999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 554000000) (x1 := 555999998) (lo := 554000189) (W := 2399349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage of even offsets 556000000 through 557999998,
using one shifted prime bitmap window. -/
private theorem window_f8145_3 : ∀ x : ℕ, 556000000 ≤ x → x ≤ 557999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 556000000) (x1 := 557999998) (lo := 556000189) (W := 2399349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked coverage of even offsets 558000000 through 559999998,
using one shifted prime bitmap window. -/
private theorem window_f8145_4 : ∀ x : ℕ, 558000000 ≤ x → x ≤ 559999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 558000000) (x1 := 559999998) (lo := 558000189) (W := 2399349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: Step 1 of 5. Every even offset from 550000000 through 551999998 has a prime small complement in the banded list. -/
theorem leaf_chunk55_1 :
    ∀ x : ℕ, 550000000 ≤ x → x ≤ 551999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact window_f8145_0 x hx0 hx1 he

/-- LEAF: Step 2 of 5. Every even offset from 552000000 through 553999998 has a prime small complement in the banded list. -/
theorem leaf_chunk55_2 :
    ∀ x : ℕ, 552000000 ≤ x → x ≤ 553999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact window_f8145_1 x hx0 hx1 he

/-- LEAF: Step 3 of 5. Every even offset from 554000000 through 555999998 has a prime small complement in the banded list. -/
theorem leaf_chunk55_3 :
    ∀ x : ℕ, 554000000 ≤ x → x ≤ 555999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact window_f8145_2 x hx0 hx1 he

/-- LEAF: Step 4 of 5. Every even offset from 556000000 through 557999998 has a prime small complement in the banded list. -/
theorem leaf_chunk55_4 :
    ∀ x : ℕ, 556000000 ≤ x → x ≤ 557999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact window_f8145_3 x hx0 hx1 he

/-- LEAF: Step 5 of 5. Every even offset from 558000000 through 559999998 has a prime small complement in the banded list. -/
theorem leaf_chunk55_5 :
    ∀ x : ℕ, 558000000 ≤ x → x ≤ 559999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact window_f8145_4 x hx0 hx1 he

/-- Assembly of the split of cover_chunk55. The five consecutive leaves cover
every even offset from 550000000 through 559999998. -/
theorem cover_chunk55_F8145 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 559999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 551999998
  · exact leaf_chunk55_1 x hx0 h1 he
  · by_cases h2 : x ≤ 553999998
    · exact leaf_chunk55_2 x (by omega) h2 he
    · by_cases h3 : x ≤ 555999998
      · exact leaf_chunk55_3 x (by omega) h3 he
      · by_cases h4 : x ≤ 557999998
        · exact leaf_chunk55_4 x (by omega) h4 he
        · exact leaf_chunk55_5 x (by omega) hx1 he

#print axioms cover_chunk55_F8145

end LeanLab.DtRS1998.DecompF8145
