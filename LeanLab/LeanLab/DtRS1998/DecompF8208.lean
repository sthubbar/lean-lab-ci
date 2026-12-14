/-
Decomposition of `cover_chunk93` from `Table2Band200Leaves.lean` into five
consecutive coverage leaves for FREE-nv-10 task8208.

The shifted bitmap method on page 207 checks each half-million interval.
The five leaves use four such intervals each.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel checked window covers the even offsets 930000000 through 930499998. -/
theorem window93_0 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 930499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 930000000) (x1 := 930499998) (lo := 930000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel checked window covers the even offsets 930500000 through 930999998. -/
theorem window93_1 : ∀ x : ℕ, 930500000 ≤ x → x ≤ 930999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 930500000) (x1 := 930999998) (lo := 930500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel checked window covers the even offsets 931000000 through 931499998. -/
theorem window93_2 : ∀ x : ℕ, 931000000 ≤ x → x ≤ 931499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 931000000) (x1 := 931499998) (lo := 931000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel checked window covers the even offsets 931500000 through 931999998. -/
theorem window93_3 : ∀ x : ℕ, 931500000 ≤ x → x ≤ 931999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 931500000) (x1 := 931999998) (lo := 931500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_first_fifth : ∀ x : ℕ, 930000000 ≤ x → x ≤ 931999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1860 ≤ k := by omega
  have h2 : k ≤ 1863 := by omega
  interval_cases k <;> norm_num at hk ⊢ <;>
    (try omega) <;>
    (try
      {
        exact window93_0 x (by omega) (by omega) he
      }) <;>
    (try
      {
        exact window93_1 x (by omega) (by omega) he
      }) <;>
    (try
      {
        exact window93_2 x (by omega) (by omega) he
      }) <;>
    (try
      {
        exact window93_3 x (by omega) (by omega) he
      })

/-- LEAF: The second fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_second_fifth : ∀ x : ℕ, 932000000 ≤ x → x ≤ 933999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The third fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_third_fifth : ∀ x : ℕ, 934000000 ≤ x → x ≤ 935999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_fourth_fifth : ∀ x : ℕ, 936000000 ≤ x → x ≤ 937999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fifth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_fifth_fifth : ∀ x : ℕ, 938000000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly of the split of `cover_chunk93`: the five fifth-range leaves cover the whole interval by four consecutive range comparisons. -/
theorem cover_chunk93_F8208 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 931999998
  · exact leaf_chunk93_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 933999998
    · exact leaf_chunk93_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 935999998
      · exact leaf_chunk93_third_fifth x (by omega) h3 he
      · by_cases h4 : x ≤ 937999998
        · exact leaf_chunk93_fourth_fifth x (by omega) h4 he
        · exact leaf_chunk93_fifth_fifth x (by omega) hx1 he

#print axioms cover_chunk93_F8208

end LeanLab.DtRS1998.Table2Band200
