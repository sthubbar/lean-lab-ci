/-
Table 2 row 200, banded list, coverage chunk 3, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 60 to 79 of the banded
list and their union, the even offsets 30000000 through 39999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 30000000 through 30499998. It proves primality
of small complements only. -/
theorem window60 : ∀ x : ℕ, 30000000 ≤ x → x ≤ 30499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 30000000) (x1 := 30499998) (lo := 30000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 30500000 through 30999998. It proves primality
of small complements only. -/
theorem window61 : ∀ x : ℕ, 30500000 ≤ x → x ≤ 30999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 30500000) (x1 := 30999998) (lo := 30500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 31000000 through 31499998. It proves primality
of small complements only. -/
theorem window62 : ∀ x : ℕ, 31000000 ≤ x → x ≤ 31499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 31000000) (x1 := 31499998) (lo := 31000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 31500000 through 31999998. It proves primality
of small complements only. -/
theorem window63 : ∀ x : ℕ, 31500000 ≤ x → x ≤ 31999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 31500000) (x1 := 31999998) (lo := 31500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 32000000 through 32499998. It proves primality
of small complements only. -/
theorem window64 : ∀ x : ℕ, 32000000 ≤ x → x ≤ 32499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 32000000) (x1 := 32499998) (lo := 32000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 32500000 through 32999998. It proves primality
of small complements only. -/
theorem window65 : ∀ x : ℕ, 32500000 ≤ x → x ≤ 32999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 32500000) (x1 := 32999998) (lo := 32500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 33000000 through 33499998. It proves primality
of small complements only. -/
theorem window66 : ∀ x : ℕ, 33000000 ≤ x → x ≤ 33499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 33000000) (x1 := 33499998) (lo := 33000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 33500000 through 33999998. It proves primality
of small complements only. -/
theorem window67 : ∀ x : ℕ, 33500000 ≤ x → x ≤ 33999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 33500000) (x1 := 33999998) (lo := 33500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 34000000 through 34499998. It proves primality
of small complements only. -/
theorem window68 : ∀ x : ℕ, 34000000 ≤ x → x ≤ 34499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 34000000) (x1 := 34499998) (lo := 34000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 34500000 through 34999998. It proves primality
of small complements only. -/
theorem window69 : ∀ x : ℕ, 34500000 ≤ x → x ≤ 34999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 34500000) (x1 := 34999998) (lo := 34500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 35000000 through 35499998. It proves primality
of small complements only. -/
theorem window70 : ∀ x : ℕ, 35000000 ≤ x → x ≤ 35499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 35000000) (x1 := 35499998) (lo := 35000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 35500000 through 35999998. It proves primality
of small complements only. -/
theorem window71 : ∀ x : ℕ, 35500000 ≤ x → x ≤ 35999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 35500000) (x1 := 35999998) (lo := 35500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 36000000 through 36499998. It proves primality
of small complements only. -/
theorem window72 : ∀ x : ℕ, 36000000 ≤ x → x ≤ 36499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 36000000) (x1 := 36499998) (lo := 36000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 36500000 through 36999998. It proves primality
of small complements only. -/
theorem window73 : ∀ x : ℕ, 36500000 ≤ x → x ≤ 36999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 36500000) (x1 := 36999998) (lo := 36500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 37000000 through 37499998. It proves primality
of small complements only. -/
theorem window74 : ∀ x : ℕ, 37000000 ≤ x → x ≤ 37499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 37000000) (x1 := 37499998) (lo := 37000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 37500000 through 37999998. It proves primality
of small complements only. -/
theorem window75 : ∀ x : ℕ, 37500000 ≤ x → x ≤ 37999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 37500000) (x1 := 37999998) (lo := 37500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 38000000 through 38499998. It proves primality
of small complements only. -/
theorem window76 : ∀ x : ℕ, 38000000 ≤ x → x ≤ 38499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 38000000) (x1 := 38499998) (lo := 38000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 38500000 through 38999998. It proves primality
of small complements only. -/
theorem window77 : ∀ x : ℕ, 38500000 ≤ x → x ≤ 38999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 38500000) (x1 := 38999998) (lo := 38500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 39000000 through 39499998. It proves primality
of small complements only. -/
theorem window78 : ∀ x : ℕ, 39000000 ≤ x → x ≤ 39499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 39000000) (x1 := 39499998) (lo := 39000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 39500000 through 39999998. It proves primality
of small complements only. -/
theorem window79 : ∀ x : ℕ, 39500000 ≤ x → x ≤ 39999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 39500000) (x1 := 39999998) (lo := 39500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 30000000 through 39999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk3_windows : ∀ x : ℕ, 30000000 ≤ x → x ≤ 39999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 60 ≤ k := by omega
  have h2 : k ≤ 79 := by omega
  interval_cases k
  · exact window60 x (by omega) (by omega) he
  · exact window61 x (by omega) (by omega) he
  · exact window62 x (by omega) (by omega) he
  · exact window63 x (by omega) (by omega) he
  · exact window64 x (by omega) (by omega) he
  · exact window65 x (by omega) (by omega) he
  · exact window66 x (by omega) (by omega) he
  · exact window67 x (by omega) (by omega) he
  · exact window68 x (by omega) (by omega) he
  · exact window69 x (by omega) (by omega) he
  · exact window70 x (by omega) (by omega) he
  · exact window71 x (by omega) (by omega) he
  · exact window72 x (by omega) (by omega) he
  · exact window73 x (by omega) (by omega) he
  · exact window74 x (by omega) (by omega) he
  · exact window75 x (by omega) (by omega) he
  · exact window76 x (by omega) (by omega) he
  · exact window77 x (by omega) (by omega) he
  · exact window78 x (by omega) (by omega) he
  · exact window79 x (by omega) (by omega) he

#print axioms chunk3_windows

end LeanLab.DtRS1998.Table2Band200
