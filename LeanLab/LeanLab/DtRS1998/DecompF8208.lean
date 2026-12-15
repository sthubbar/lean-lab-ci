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

/-- Private helper: kernel checked window, the even offsets 932000000 through 932499998. -/
private theorem win93_4 : ∀ x : ℕ, 932000000 ≤ x → x ≤ 932499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 932000000) (x1 := 932499998) (lo := 932000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 932500000 through 932999998. -/
private theorem win93_5 : ∀ x : ℕ, 932500000 ≤ x → x ≤ 932999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 932500000) (x1 := 932999998) (lo := 932500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 933000000 through 933499998. -/
private theorem win93_6 : ∀ x : ℕ, 933000000 ≤ x → x ≤ 933499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 933000000) (x1 := 933499998) (lo := 933000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 933500000 through 933999998. -/
private theorem win93_7 : ∀ x : ℕ, 933500000 ≤ x → x ≤ 933999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 933500000) (x1 := 933999998) (lo := 933500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 934000000 through 934499998. -/
private theorem win93_8 : ∀ x : ℕ, 934000000 ≤ x → x ≤ 934499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 934000000) (x1 := 934499998) (lo := 934000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 934500000 through 934999998. -/
private theorem win93_9 : ∀ x : ℕ, 934500000 ≤ x → x ≤ 934999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 934500000) (x1 := 934999998) (lo := 934500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 935000000 through 935499998. -/
private theorem win93_10 : ∀ x : ℕ, 935000000 ≤ x → x ≤ 935499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 935000000) (x1 := 935499998) (lo := 935000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 935500000 through 935999998. -/
private theorem win93_11 : ∀ x : ℕ, 935500000 ≤ x → x ≤ 935999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 935500000) (x1 := 935999998) (lo := 935500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 936000000 through 936499998. -/
private theorem win93_12 : ∀ x : ℕ, 936000000 ≤ x → x ≤ 936499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 936000000) (x1 := 936499998) (lo := 936000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 936500000 through 936999998. -/
private theorem win93_13 : ∀ x : ℕ, 936500000 ≤ x → x ≤ 936999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 936500000) (x1 := 936999998) (lo := 936500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 937000000 through 937499998. -/
private theorem win93_14 : ∀ x : ℕ, 937000000 ≤ x → x ≤ 937499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 937000000) (x1 := 937499998) (lo := 937000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 937500000 through 937999998. -/
private theorem win93_15 : ∀ x : ℕ, 937500000 ≤ x → x ≤ 937999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 937500000) (x1 := 937999998) (lo := 937500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 938000000 through 938499998. -/
private theorem win93_16 : ∀ x : ℕ, 938000000 ≤ x → x ≤ 938499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 938000000) (x1 := 938499998) (lo := 938000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 938500000 through 938999998. -/
private theorem win93_17 : ∀ x : ℕ, 938500000 ≤ x → x ≤ 938999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 938500000) (x1 := 938999998) (lo := 938500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 939000000 through 939499998. -/
private theorem win93_18 : ∀ x : ℕ, 939000000 ≤ x → x ≤ 939499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 939000000) (x1 := 939499998) (lo := 939000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Private helper: kernel checked window, the even offsets 939500000 through 939999998. -/
private theorem win93_19 : ∀ x : ℕ, 939500000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 939500000) (x1 := 939999998) (lo := 939500189) (W := 899349)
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
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 932499998
  · exact win93_4 x hx0 h1 he
  · by_cases h2 : x ≤ 932999998
    · exact win93_5 x (by omega) h2 he
    · by_cases h3 : x ≤ 933499998
      · exact win93_6 x (by omega) h3 he
      · exact win93_7 x (by omega) hx1 he

/-- LEAF: The third fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_third_fifth : ∀ x : ℕ, 934000000 ≤ x → x ≤ 935999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 934499998
  · exact win93_8 x hx0 h1 he
  · by_cases h2 : x ≤ 934999998
    · exact win93_9 x (by omega) h2 he
    · by_cases h3 : x ≤ 935499998
      · exact win93_10 x (by omega) h3 he
      · exact win93_11 x (by omega) hx1 he

/-- LEAF: The fourth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_fourth_fifth : ∀ x : ℕ, 936000000 ≤ x → x ≤ 937999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 936499998
  · exact win93_12 x hx0 h1 he
  · by_cases h2 : x ≤ 936999998
    · exact win93_13 x (by omega) h2 he
    · by_cases h3 : x ≤ 937499998
      · exact win93_14 x (by omega) h3 he
      · exact win93_15 x (by omega) hx1 he

/-- LEAF: The fifth fifth of the target range uses four consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk93_fifth_fifth : ∀ x : ℕ, 938000000 ≤ x → x ≤ 939999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 938499998
  · exact win93_16 x hx0 h1 he
  · by_cases h2 : x ≤ 938999998
    · exact win93_17 x (by omega) h2 he
    · by_cases h3 : x ≤ 939499998
      · exact win93_18 x (by omega) h3 he
      · exact win93_19 x (by omega) hx1 he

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
