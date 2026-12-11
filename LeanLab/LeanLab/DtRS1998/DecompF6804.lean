/-
SPLIT of cover_chunk67, FREE-nv-8 task6804, burst 20261207.
Target: LeanLab/LeanLab/DtRS1998/Table2Band200Leaves.lean, theorem cover_chunk67:
  ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime
The range 670000000 through 679999998 is cut into twenty kernel checked windows of
500000 offsets each, then into four quarter ranges of five windows each. The four
quarter theorems leaf67_quarter0 to leaf67_quarter3 are the split of the target and
cover_chunk67_F6804 is the target statement copied character for character, proved
from them. Every step below is closed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 670000000 through 670499998. It proves primality
of small complements only. -/
theorem window67_00 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 670499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 670000000) (x1 := 670499998) (lo := 670000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 670500000 through 670999998. It proves primality
of small complements only. -/
theorem window67_01 : ∀ x : ℕ, 670500000 ≤ x → x ≤ 670999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 670500000) (x1 := 670999998) (lo := 670500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 671000000 through 671499998. It proves primality
of small complements only. -/
theorem window67_02 : ∀ x : ℕ, 671000000 ≤ x → x ≤ 671499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 671000000) (x1 := 671499998) (lo := 671000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 671500000 through 671999998. It proves primality
of small complements only. -/
theorem window67_03 : ∀ x : ℕ, 671500000 ≤ x → x ≤ 671999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 671500000) (x1 := 671999998) (lo := 671500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 672000000 through 672499998. It proves primality
of small complements only. -/
theorem window67_04 : ∀ x : ℕ, 672000000 ≤ x → x ≤ 672499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 672000000) (x1 := 672499998) (lo := 672000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 672500000 through 672999998. It proves primality
of small complements only. -/
theorem window67_05 : ∀ x : ℕ, 672500000 ≤ x → x ≤ 672999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 672500000) (x1 := 672999998) (lo := 672500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 673000000 through 673499998. It proves primality
of small complements only. -/
theorem window67_06 : ∀ x : ℕ, 673000000 ≤ x → x ≤ 673499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 673000000) (x1 := 673499998) (lo := 673000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 673500000 through 673999998. It proves primality
of small complements only. -/
theorem window67_07 : ∀ x : ℕ, 673500000 ≤ x → x ≤ 673999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 673500000) (x1 := 673999998) (lo := 673500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 674000000 through 674499998. It proves primality
of small complements only. -/
theorem window67_08 : ∀ x : ℕ, 674000000 ≤ x → x ≤ 674499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 674000000) (x1 := 674499998) (lo := 674000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 674500000 through 674999998. It proves primality
of small complements only. -/
theorem window67_09 : ∀ x : ℕ, 674500000 ≤ x → x ≤ 674999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 674500000) (x1 := 674999998) (lo := 674500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 675000000 through 675499998. It proves primality
of small complements only. -/
theorem window67_10 : ∀ x : ℕ, 675000000 ≤ x → x ≤ 675499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 675000000) (x1 := 675499998) (lo := 675000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 675500000 through 675999998. It proves primality
of small complements only. -/
theorem window67_11 : ∀ x : ℕ, 675500000 ≤ x → x ≤ 675999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 675500000) (x1 := 675999998) (lo := 675500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 676000000 through 676499998. It proves primality
of small complements only. -/
theorem window67_12 : ∀ x : ℕ, 676000000 ≤ x → x ≤ 676499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 676000000) (x1 := 676499998) (lo := 676000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 676500000 through 676999998. It proves primality
of small complements only. -/
theorem window67_13 : ∀ x : ℕ, 676500000 ≤ x → x ≤ 676999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 676500000) (x1 := 676999998) (lo := 676500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 677000000 through 677499998. It proves primality
of small complements only. -/
theorem window67_14 : ∀ x : ℕ, 677000000 ≤ x → x ≤ 677499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 677000000) (x1 := 677499998) (lo := 677000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 677500000 through 677999998. It proves primality
of small complements only. -/
theorem window67_15 : ∀ x : ℕ, 677500000 ≤ x → x ≤ 677999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 677500000) (x1 := 677999998) (lo := 677500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 678000000 through 678499998. It proves primality
of small complements only. -/
theorem window67_16 : ∀ x : ℕ, 678000000 ≤ x → x ≤ 678499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 678000000) (x1 := 678499998) (lo := 678000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 678500000 through 678999998. It proves primality
of small complements only. -/
theorem window67_17 : ∀ x : ℕ, 678500000 ≤ x → x ≤ 678999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 678500000) (x1 := 678999998) (lo := 678500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 679000000 through 679499998. It proves primality
of small complements only. -/
theorem window67_18 : ∀ x : ℕ, 679000000 ≤ x → x ≤ 679499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 679000000) (x1 := 679499998) (lo := 679000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 679500000 through 679999998. It proves primality
of small complements only. -/
theorem window67_19 : ∀ x : ℕ, 679500000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 679500000) (x1 := 679999998) (lo := 679500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- PROVED 2026-12-10, first quarter of the split of cover_chunk67: every even offset from
670000000 through 672499998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, proved here by five kernel checked windows of 500000 offsets. -/
theorem leaf67_quarter0 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 672499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1340 ≤ k := by omega
  have h2 : k ≤ 1344 := by omega
  interval_cases k
  · exact window67_00 x (by omega) (by omega) he
  · exact window67_01 x (by omega) (by omega) he
  · exact window67_02 x (by omega) (by omega) he
  · exact window67_03 x (by omega) (by omega) he
  · exact window67_04 x (by omega) (by omega) he

/-- PROVED 2026-12-10, second quarter of the split of cover_chunk67: every even offset from
672500000 through 674999998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, proved here by five kernel checked windows of 500000 offsets. -/
theorem leaf67_quarter1 : ∀ x : ℕ, 672500000 ≤ x → x ≤ 674999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1345 ≤ k := by omega
  have h2 : k ≤ 1349 := by omega
  interval_cases k
  · exact window67_05 x (by omega) (by omega) he
  · exact window67_06 x (by omega) (by omega) he
  · exact window67_07 x (by omega) (by omega) he
  · exact window67_08 x (by omega) (by omega) he
  · exact window67_09 x (by omega) (by omega) he

/-- PROVED 2026-12-10, third quarter of the split of cover_chunk67: every even offset from
675000000 through 677499998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, proved here by five kernel checked windows of 500000 offsets. -/
theorem leaf67_quarter2 : ∀ x : ℕ, 675000000 ≤ x → x ≤ 677499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1350 ≤ k := by omega
  have h2 : k ≤ 1354 := by omega
  interval_cases k
  · exact window67_10 x (by omega) (by omega) he
  · exact window67_11 x (by omega) (by omega) he
  · exact window67_12 x (by omega) (by omega) he
  · exact window67_13 x (by omega) (by omega) he
  · exact window67_14 x (by omega) (by omega) he

/-- PROVED 2026-12-10, fourth quarter of the split of cover_chunk67: every even offset from
677500000 through 679999998 has a prime small complement in the banded list.
One inequality-range step of the coverage argument, proved here by five kernel checked windows of 500000 offsets. -/
theorem leaf67_quarter3 : ∀ x : ℕ, 677500000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1355 ≤ k := by omega
  have h2 : k ≤ 1359 := by omega
  interval_cases k
  · exact window67_15 x (by omega) (by omega) he
  · exact window67_16 x (by omega) (by omega) he
  · exact window67_17 x (by omega) (by omega) he
  · exact window67_18 x (by omega) (by omega) he
  · exact window67_19 x (by omega) (by omega) he

/-- Assembly of the SPLIT of cover_chunk67: the statement of
Table2Band200Leaves.cover_chunk67 copied character for character, proved from the
four quarter leaves. -/
theorem cover_chunk67_F6804 : ∀ x : ℕ, 670000000 ≤ x → x ≤ 679999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 268 ≤ k := by omega
  have h2 : k ≤ 271 := by omega
  interval_cases k
  · exact leaf67_quarter0 x (by omega) (by omega) he
  · exact leaf67_quarter1 x (by omega) (by omega) he
  · exact leaf67_quarter2 x (by omega) (by omega) he
  · exact leaf67_quarter3 x (by omega) (by omega) he

end LeanLab.DtRS1998.Table2Band200
