/-
SPLIT of `cover_chunk37` from `Table2Band200Leaves.lean` for FREE-nv-3 task8107.

The ten million offset range is divided into five consecutive blocks of
2000000 integers. Each block contains four of the 500000 integer windows
used by the shifted prime sieve. The assembly selects a block by comparing
the input with the four internal endpoints.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF. First four sieve windows: every even x from 370000000 through
371999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk37_0 : ∀ x : ℕ, 370000000 ≤ x → x ≤ 371999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 740 ≤ k := by omega
  have h1 : k ≤ 743 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 370000000) (x1 := 370499998)
      (lo := 370000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 370500000) (x1 := 370999998)
      (lo := 370500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 371000000) (x1 := 371499998)
      (lo := 371000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 371500000) (x1 := 371999998)
      (lo := 371500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk37_0

/-- LEAF. Second four sieve windows: every even x from 372000000 through
373999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk37_1 : ∀ x : ℕ, 372000000 ≤ x → x ≤ 373999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 744 ≤ k := by omega
  have h1 : k ≤ 747 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 372000000) (x1 := 372499998)
      (lo := 372000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 372500000) (x1 := 372999998)
      (lo := 372500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 373000000) (x1 := 373499998)
      (lo := 373000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 373500000) (x1 := 373999998)
      (lo := 373500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk37_1

/-- LEAF. Third four sieve windows: every even x from 374000000 through
375999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk37_2 : ∀ x : ℕ, 374000000 ≤ x → x ≤ 375999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 748 ≤ k := by omega
  have h1 : k ≤ 751 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 374000000) (x1 := 374499998)
      (lo := 374000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 374500000) (x1 := 374999998)
      (lo := 374500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 375000000) (x1 := 375499998)
      (lo := 375000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 375500000) (x1 := 375999998)
      (lo := 375500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk37_2

/-- LEAF. Fourth four sieve windows: every even x from 376000000 through
377999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk37_3 : ∀ x : ℕ, 376000000 ≤ x → x ≤ 377999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 752 ≤ k := by omega
  have h1 : k ≤ 755 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 376000000) (x1 := 376499998)
      (lo := 376000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 376500000) (x1 := 376999998)
      (lo := 376500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 377000000) (x1 := 377499998)
      (lo := 377000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 377500000) (x1 := 377999998)
      (lo := 377500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk37_3

/-- LEAF. Last four sieve windows: every even x from 378000000 through
379999998 has an offset in the banded list whose sum with x is prime. -/
theorem leaf_chunk37_4 : ∀ x : ℕ, 378000000 ≤ x → x ≤ 379999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 756 ≤ k := by omega
  have h1 : k ≤ 759 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 378000000) (x1 := 378499998)
      (lo := 378000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 378500000) (x1 := 378999998)
      (lo := 378500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 379000000) (x1 := 379499998)
      (lo := 379000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 379500000) (x1 := 379999998)
      (lo := 379500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

#print axioms leaf_chunk37_4

/-- Assembly of the split of `cover_chunk37`: the five block leaves cover the
whole range by four consecutive range comparisons. -/
theorem cover_chunk37_F8107 : ∀ x : ℕ, 370000000 ≤ x → x ≤ 379999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 371999998
  · exact leaf_chunk37_0 x hlo h1 he
  · by_cases h2 : x ≤ 373999998
    · exact leaf_chunk37_1 x (by omega) h2 he
    · by_cases h3 : x ≤ 375999998
      · exact leaf_chunk37_2 x (by omega) h3 he
      · by_cases h4 : x ≤ 377999998
        · exact leaf_chunk37_3 x (by omega) h4 he
        · exact leaf_chunk37_4 x (by omega) hhi he

#print axioms cover_chunk37_F8107

end LeanLab.DtRS1998.Table2Band200
