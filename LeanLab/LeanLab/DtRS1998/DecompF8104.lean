/-
SPLIT of cover_chunk35 for FREE-nv-7 task8104.
AI wrote this Lean code. Binary Goldbach is open.

This file splits the chunk-35 coverage statement into five banded-list windows and re-assembles it.
The windows are LEAF lemmas (left open for the other workers); the assembly is proved from them.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 350000000 through 350499998. It proves primality
of small complements only. -/
private theorem window0_0 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 350499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 350000000) (x1 := 350499998) (lo := 350000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 350500000 through 350999998. It proves primality
of small complements only. -/
private theorem window0_1 : ∀ x : ℕ, 350500000 ≤ x → x ≤ 350999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 350500000) (x1 := 350999998) (lo := 350500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 351000000 through 351499998. It proves primality
of small complements only. -/
private theorem window0_2 : ∀ x : ℕ, 351000000 ≤ x → x ≤ 351499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 351000000) (x1 := 351499998) (lo := 351000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 351500000 through 351999998. It proves primality
of small complements only. -/
private theorem window0_3 : ∀ x : ℕ, 351500000 ≤ x → x ≤ 351999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 351500000) (x1 := 351999998) (lo := 351500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: banded-list coverage of the even offsets from 350000000 through 351999998, the first sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3500 :
  ∀ x : ℕ, 350000000 ≤ x → x ≤ 351999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 350499998 ∨
      (350500000 ≤ x ∧ x ≤ 350999998) ∨
      (351000000 ≤ x ∧ x ≤ 351499998) ∨
      (351500000 ≤ x ∧ x ≤ 351999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact window0_0 x hlo h he
  · exact window0_1 x h.1 h.2 he
  · exact window0_2 x h.1 h.2 he
  · exact window0_3 x h.1 h.2 he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 352000000 through 352499998. It proves primality
of small complements only. -/
private theorem window1_0 : ∀ x : ℕ, 352000000 ≤ x → x ≤ 352499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 352000000) (x1 := 352499998) (lo := 352000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 352500000 through 352999998. It proves primality
of small complements only. -/
private theorem window1_1 : ∀ x : ℕ, 352500000 ≤ x → x ≤ 352999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 352500000) (x1 := 352999998) (lo := 352500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 353000000 through 353499998. It proves primality
of small complements only. -/
private theorem window1_2 : ∀ x : ℕ, 353000000 ≤ x → x ≤ 353499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 353000000) (x1 := 353499998) (lo := 353000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 353500000 through 353999998. It proves primality
of small complements only. -/
private theorem window1_3 : ∀ x : ℕ, 353500000 ≤ x → x ≤ 353999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 353500000) (x1 := 353999998) (lo := 353500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: banded-list coverage of the even offsets from 352000000 through 353999998, the second sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3501 :
  ∀ x : ℕ, 352000000 ≤ x → x ≤ 353999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 352499998 ∨
      (352500000 ≤ x ∧ x ≤ 352999998) ∨
      (353000000 ≤ x ∧ x ≤ 353499998) ∨
      (353500000 ≤ x ∧ x ≤ 353999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact window1_0 x hlo h he
  · exact window1_1 x h.1 h.2 he
  · exact window1_2 x h.1 h.2 he
  · exact window1_3 x h.1 h.2 he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 354000000 through 354499998. It proves primality
of small complements only. -/
private theorem window2_0 : ∀ x : ℕ, 354000000 ≤ x → x ≤ 354499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 354000000) (x1 := 354499998) (lo := 354000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 354500000 through 354999998. It proves primality
of small complements only. -/
private theorem window2_1 : ∀ x : ℕ, 354500000 ≤ x → x ≤ 354999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 354500000) (x1 := 354999998) (lo := 354500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 355000000 through 355499998. It proves primality
of small complements only. -/
private theorem window2_2 : ∀ x : ℕ, 355000000 ≤ x → x ≤ 355499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 355000000) (x1 := 355499998) (lo := 355000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 355500000 through 355999998. It proves primality
of small complements only. -/
private theorem window2_3 : ∀ x : ℕ, 355500000 ≤ x → x ≤ 355999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 355500000) (x1 := 355999998) (lo := 355500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: banded-list coverage of the even offsets from 354000000 through 355999998, the third sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3502 :
  ∀ x : ℕ, 354000000 ≤ x → x ≤ 355999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 354499998 ∨
      (354500000 ≤ x ∧ x ≤ 354999998) ∨
      (355000000 ≤ x ∧ x ≤ 355499998) ∨
      (355500000 ≤ x ∧ x ≤ 355999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact window2_0 x hlo h he
  · exact window2_1 x h.1 h.2 he
  · exact window2_2 x h.1 h.2 he
  · exact window2_3 x h.1 h.2 he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 356000000 through 356499998. It proves primality
of small complements only. -/
private theorem window3_0 : ∀ x : ℕ, 356000000 ≤ x → x ≤ 356499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 356000000) (x1 := 356499998) (lo := 356000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 356500000 through 356999998. It proves primality
of small complements only. -/
private theorem window3_1 : ∀ x : ℕ, 356500000 ≤ x → x ≤ 356999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 356500000) (x1 := 356999998) (lo := 356500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 357000000 through 357499998. It proves primality
of small complements only. -/
private theorem window3_2 : ∀ x : ℕ, 357000000 ≤ x → x ≤ 357499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 357000000) (x1 := 357499998) (lo := 357000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 357500000 through 357999998. It proves primality
of small complements only. -/
private theorem window3_3 : ∀ x : ℕ, 357500000 ≤ x → x ≤ 357999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 357500000) (x1 := 357999998) (lo := 357500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: banded-list coverage of the even offsets from 356000000 through 357999998, the fourth sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3503 :
  ∀ x : ℕ, 356000000 ≤ x → x ≤ 357999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 356499998 ∨
      (356500000 ≤ x ∧ x ≤ 356999998) ∨
      (357000000 ≤ x ∧ x ≤ 357499998) ∨
      (357500000 ≤ x ∧ x ≤ 357999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact window3_0 x hlo h he
  · exact window3_1 x h.1 h.2 he
  · exact window3_2 x h.1 h.2 he
  · exact window3_3 x h.1 h.2 he

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 358000000 through 358499998. It proves primality
of small complements only. -/
private theorem window4_0 : ∀ x : ℕ, 358000000 ≤ x → x ≤ 358499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 358000000) (x1 := 358499998) (lo := 358000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 358500000 through 358999998. It proves primality
of small complements only. -/
private theorem window4_1 : ∀ x : ℕ, 358500000 ≤ x → x ≤ 358999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 358500000) (x1 := 358999998) (lo := 358500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 359000000 through 359499998. It proves primality
of small complements only. -/
private theorem window4_2 : ∀ x : ℕ, 359000000 ≤ x → x ≤ 359499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 359000000) (x1 := 359499998) (lo := 359000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 359500000 through 359999998. It proves primality
of small complements only. -/
private theorem window4_3 : ∀ x : ℕ, 359500000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 359500000) (x1 := 359999998) (lo := 359500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: banded-list coverage of the even offsets from 358000000 through 359999998, the fifth sub-range of the chunk-35 target; strictly easier than the full range. -/
theorem leaf_cover_3504 :
  ∀ x : ℕ, 358000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 358499998 ∨
      (358500000 ≤ x ∧ x ≤ 358999998) ∨
      (359000000 ≤ x ∧ x ≤ 359499998) ∨
      (359500000 ≤ x ∧ x ≤ 359999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact window4_0 x hlo h he
  · exact window4_1 x h.1 h.2 he
  · exact window4_2 x h.1 h.2 he
  · exact window4_3 x h.1 h.2 he

/-- Assembly: the chunk-35 statement, proved from the five banded-list coverage leaves by a range split; no sorry. -/
theorem cover_chunk35_F8104 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 359999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit :
      x ≤ 351999998 ∨
      (352000000 ≤ x ∧ x ≤ 353999998) ∨
      (354000000 ≤ x ∧ x ≤ 355999998) ∨
      (356000000 ≤ x ∧ x ≤ 357999998) ∨
      (358000000 ≤ x ∧ x ≤ 359999998) := by
    omega
  rcases hsplit with (h | h | h | h | h)
  · exact leaf_cover_3500 x hlo h he
  · exact leaf_cover_3501 x h.1 h.2 he
  · exact leaf_cover_3502 x h.1 h.2 he
  · exact leaf_cover_3503 x h.1 h.2 he
  · exact leaf_cover_3504 x h.1 h.2 he

end LeanLab.DtRS1998.Table2Band200
