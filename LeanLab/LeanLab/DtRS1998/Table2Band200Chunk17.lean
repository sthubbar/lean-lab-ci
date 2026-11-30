/-
Table 2 row 200, banded list, coverage chunk 17, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 340 to 359 of the banded
list and their union, the even offsets 170000000 through 179999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 170000000 through 170499998. It proves primality
of small complements only. -/
theorem window340 : ∀ x : ℕ, 170000000 ≤ x → x ≤ 170499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 170000000) (x1 := 170499998) (lo := 170000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 170500000 through 170999998. It proves primality
of small complements only. -/
theorem window341 : ∀ x : ℕ, 170500000 ≤ x → x ≤ 170999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 170500000) (x1 := 170999998) (lo := 170500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 171000000 through 171499998. It proves primality
of small complements only. -/
theorem window342 : ∀ x : ℕ, 171000000 ≤ x → x ≤ 171499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 171000000) (x1 := 171499998) (lo := 171000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 171500000 through 171999998. It proves primality
of small complements only. -/
theorem window343 : ∀ x : ℕ, 171500000 ≤ x → x ≤ 171999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 171500000) (x1 := 171999998) (lo := 171500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 172000000 through 172499998. It proves primality
of small complements only. -/
theorem window344 : ∀ x : ℕ, 172000000 ≤ x → x ≤ 172499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 172000000) (x1 := 172499998) (lo := 172000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 172500000 through 172999998. It proves primality
of small complements only. -/
theorem window345 : ∀ x : ℕ, 172500000 ≤ x → x ≤ 172999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 172500000) (x1 := 172999998) (lo := 172500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 173000000 through 173499998. It proves primality
of small complements only. -/
theorem window346 : ∀ x : ℕ, 173000000 ≤ x → x ≤ 173499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 173000000) (x1 := 173499998) (lo := 173000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 173500000 through 173999998. It proves primality
of small complements only. -/
theorem window347 : ∀ x : ℕ, 173500000 ≤ x → x ≤ 173999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 173500000) (x1 := 173999998) (lo := 173500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 174000000 through 174499998. It proves primality
of small complements only. -/
theorem window348 : ∀ x : ℕ, 174000000 ≤ x → x ≤ 174499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 174000000) (x1 := 174499998) (lo := 174000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 174500000 through 174999998. It proves primality
of small complements only. -/
theorem window349 : ∀ x : ℕ, 174500000 ≤ x → x ≤ 174999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 174500000) (x1 := 174999998) (lo := 174500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 175000000 through 175499998. It proves primality
of small complements only. -/
theorem window350 : ∀ x : ℕ, 175000000 ≤ x → x ≤ 175499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 175000000) (x1 := 175499998) (lo := 175000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 175500000 through 175999998. It proves primality
of small complements only. -/
theorem window351 : ∀ x : ℕ, 175500000 ≤ x → x ≤ 175999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 175500000) (x1 := 175999998) (lo := 175500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 176000000 through 176499998. It proves primality
of small complements only. -/
theorem window352 : ∀ x : ℕ, 176000000 ≤ x → x ≤ 176499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 176000000) (x1 := 176499998) (lo := 176000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 176500000 through 176999998. It proves primality
of small complements only. -/
theorem window353 : ∀ x : ℕ, 176500000 ≤ x → x ≤ 176999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 176500000) (x1 := 176999998) (lo := 176500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 177000000 through 177499998. It proves primality
of small complements only. -/
theorem window354 : ∀ x : ℕ, 177000000 ≤ x → x ≤ 177499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 177000000) (x1 := 177499998) (lo := 177000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 177500000 through 177999998. It proves primality
of small complements only. -/
theorem window355 : ∀ x : ℕ, 177500000 ≤ x → x ≤ 177999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 177500000) (x1 := 177999998) (lo := 177500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 178000000 through 178499998. It proves primality
of small complements only. -/
theorem window356 : ∀ x : ℕ, 178000000 ≤ x → x ≤ 178499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 178000000) (x1 := 178499998) (lo := 178000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 178500000 through 178999998. It proves primality
of small complements only. -/
theorem window357 : ∀ x : ℕ, 178500000 ≤ x → x ≤ 178999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 178500000) (x1 := 178999998) (lo := 178500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 179000000 through 179499998. It proves primality
of small complements only. -/
theorem window358 : ∀ x : ℕ, 179000000 ≤ x → x ≤ 179499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 179000000) (x1 := 179499998) (lo := 179000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 179500000 through 179999998. It proves primality
of small complements only. -/
theorem window359 : ∀ x : ℕ, 179500000 ≤ x → x ≤ 179999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 179500000) (x1 := 179999998) (lo := 179500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 170000000 through 179999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk17_windows : ∀ x : ℕ, 170000000 ≤ x → x ≤ 179999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 340 ≤ k := by omega
  have h2 : k ≤ 359 := by omega
  interval_cases k
  · exact window340 x (by omega) (by omega) he
  · exact window341 x (by omega) (by omega) he
  · exact window342 x (by omega) (by omega) he
  · exact window343 x (by omega) (by omega) he
  · exact window344 x (by omega) (by omega) he
  · exact window345 x (by omega) (by omega) he
  · exact window346 x (by omega) (by omega) he
  · exact window347 x (by omega) (by omega) he
  · exact window348 x (by omega) (by omega) he
  · exact window349 x (by omega) (by omega) he
  · exact window350 x (by omega) (by omega) he
  · exact window351 x (by omega) (by omega) he
  · exact window352 x (by omega) (by omega) he
  · exact window353 x (by omega) (by omega) he
  · exact window354 x (by omega) (by omega) he
  · exact window355 x (by omega) (by omega) he
  · exact window356 x (by omega) (by omega) he
  · exact window357 x (by omega) (by omega) he
  · exact window358 x (by omega) (by omega) he
  · exact window359 x (by omega) (by omega) he

#print axioms chunk17_windows

end LeanLab.DtRS1998.Table2Band200
