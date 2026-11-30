/-
Table 2 row 200, banded list, coverage chunk 2, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 40 to 59 of the banded
list and their union, the even offsets 20000000 through 29999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 20000000 through 20499998. It proves primality
of small complements only. -/
theorem window40 : ∀ x : ℕ, 20000000 ≤ x → x ≤ 20499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 20000000) (x1 := 20499998) (lo := 20000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 20500000 through 20999998. It proves primality
of small complements only. -/
theorem window41 : ∀ x : ℕ, 20500000 ≤ x → x ≤ 20999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 20500000) (x1 := 20999998) (lo := 20500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 21000000 through 21499998. It proves primality
of small complements only. -/
theorem window42 : ∀ x : ℕ, 21000000 ≤ x → x ≤ 21499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 21000000) (x1 := 21499998) (lo := 21000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 21500000 through 21999998. It proves primality
of small complements only. -/
theorem window43 : ∀ x : ℕ, 21500000 ≤ x → x ≤ 21999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 21500000) (x1 := 21999998) (lo := 21500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 22000000 through 22499998. It proves primality
of small complements only. -/
theorem window44 : ∀ x : ℕ, 22000000 ≤ x → x ≤ 22499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 22000000) (x1 := 22499998) (lo := 22000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 22500000 through 22999998. It proves primality
of small complements only. -/
theorem window45 : ∀ x : ℕ, 22500000 ≤ x → x ≤ 22999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 22500000) (x1 := 22999998) (lo := 22500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 23000000 through 23499998. It proves primality
of small complements only. -/
theorem window46 : ∀ x : ℕ, 23000000 ≤ x → x ≤ 23499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 23000000) (x1 := 23499998) (lo := 23000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 23500000 through 23999998. It proves primality
of small complements only. -/
theorem window47 : ∀ x : ℕ, 23500000 ≤ x → x ≤ 23999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 23500000) (x1 := 23999998) (lo := 23500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 24000000 through 24499998. It proves primality
of small complements only. -/
theorem window48 : ∀ x : ℕ, 24000000 ≤ x → x ≤ 24499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 24000000) (x1 := 24499998) (lo := 24000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 24500000 through 24999998. It proves primality
of small complements only. -/
theorem window49 : ∀ x : ℕ, 24500000 ≤ x → x ≤ 24999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 24500000) (x1 := 24999998) (lo := 24500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 25000000 through 25499998. It proves primality
of small complements only. -/
theorem window50 : ∀ x : ℕ, 25000000 ≤ x → x ≤ 25499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 25000000) (x1 := 25499998) (lo := 25000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 25500000 through 25999998. It proves primality
of small complements only. -/
theorem window51 : ∀ x : ℕ, 25500000 ≤ x → x ≤ 25999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 25500000) (x1 := 25999998) (lo := 25500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 26000000 through 26499998. It proves primality
of small complements only. -/
theorem window52 : ∀ x : ℕ, 26000000 ≤ x → x ≤ 26499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 26000000) (x1 := 26499998) (lo := 26000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 26500000 through 26999998. It proves primality
of small complements only. -/
theorem window53 : ∀ x : ℕ, 26500000 ≤ x → x ≤ 26999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 26500000) (x1 := 26999998) (lo := 26500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 27000000 through 27499998. It proves primality
of small complements only. -/
theorem window54 : ∀ x : ℕ, 27000000 ≤ x → x ≤ 27499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 27000000) (x1 := 27499998) (lo := 27000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 27500000 through 27999998. It proves primality
of small complements only. -/
theorem window55 : ∀ x : ℕ, 27500000 ≤ x → x ≤ 27999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 27500000) (x1 := 27999998) (lo := 27500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 28000000 through 28499998. It proves primality
of small complements only. -/
theorem window56 : ∀ x : ℕ, 28000000 ≤ x → x ≤ 28499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 28000000) (x1 := 28499998) (lo := 28000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 28500000 through 28999998. It proves primality
of small complements only. -/
theorem window57 : ∀ x : ℕ, 28500000 ≤ x → x ≤ 28999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 28500000) (x1 := 28999998) (lo := 28500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 29000000 through 29499998. It proves primality
of small complements only. -/
theorem window58 : ∀ x : ℕ, 29000000 ≤ x → x ≤ 29499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 29000000) (x1 := 29499998) (lo := 29000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 29500000 through 29999998. It proves primality
of small complements only. -/
theorem window59 : ∀ x : ℕ, 29500000 ≤ x → x ≤ 29999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 29500000) (x1 := 29999998) (lo := 29500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 20000000 through 29999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk2_windows : ∀ x : ℕ, 20000000 ≤ x → x ≤ 29999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 40 ≤ k := by omega
  have h2 : k ≤ 59 := by omega
  interval_cases k
  · exact window40 x (by omega) (by omega) he
  · exact window41 x (by omega) (by omega) he
  · exact window42 x (by omega) (by omega) he
  · exact window43 x (by omega) (by omega) he
  · exact window44 x (by omega) (by omega) he
  · exact window45 x (by omega) (by omega) he
  · exact window46 x (by omega) (by omega) he
  · exact window47 x (by omega) (by omega) he
  · exact window48 x (by omega) (by omega) he
  · exact window49 x (by omega) (by omega) he
  · exact window50 x (by omega) (by omega) he
  · exact window51 x (by omega) (by omega) he
  · exact window52 x (by omega) (by omega) he
  · exact window53 x (by omega) (by omega) he
  · exact window54 x (by omega) (by omega) he
  · exact window55 x (by omega) (by omega) he
  · exact window56 x (by omega) (by omega) he
  · exact window57 x (by omega) (by omega) he
  · exact window58 x (by omega) (by omega) he
  · exact window59 x (by omega) (by omega) he

#print axioms chunk2_windows

end LeanLab.DtRS1998.Table2Band200
