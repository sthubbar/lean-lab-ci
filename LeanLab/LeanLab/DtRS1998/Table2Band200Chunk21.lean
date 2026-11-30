/-
Table 2 row 200, banded list, coverage chunk 21, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 420 to 439 of the banded
list and their union, the even offsets 210000000 through 219999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 210000000 through 210499998. It proves primality
of small complements only. -/
theorem window420 : ∀ x : ℕ, 210000000 ≤ x → x ≤ 210499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 210000000) (x1 := 210499998) (lo := 210000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 210500000 through 210999998. It proves primality
of small complements only. -/
theorem window421 : ∀ x : ℕ, 210500000 ≤ x → x ≤ 210999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 210500000) (x1 := 210999998) (lo := 210500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 211000000 through 211499998. It proves primality
of small complements only. -/
theorem window422 : ∀ x : ℕ, 211000000 ≤ x → x ≤ 211499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 211000000) (x1 := 211499998) (lo := 211000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 211500000 through 211999998. It proves primality
of small complements only. -/
theorem window423 : ∀ x : ℕ, 211500000 ≤ x → x ≤ 211999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 211500000) (x1 := 211999998) (lo := 211500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 212000000 through 212499998. It proves primality
of small complements only. -/
theorem window424 : ∀ x : ℕ, 212000000 ≤ x → x ≤ 212499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 212000000) (x1 := 212499998) (lo := 212000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 212500000 through 212999998. It proves primality
of small complements only. -/
theorem window425 : ∀ x : ℕ, 212500000 ≤ x → x ≤ 212999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 212500000) (x1 := 212999998) (lo := 212500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 213000000 through 213499998. It proves primality
of small complements only. -/
theorem window426 : ∀ x : ℕ, 213000000 ≤ x → x ≤ 213499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 213000000) (x1 := 213499998) (lo := 213000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 213500000 through 213999998. It proves primality
of small complements only. -/
theorem window427 : ∀ x : ℕ, 213500000 ≤ x → x ≤ 213999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 213500000) (x1 := 213999998) (lo := 213500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 214000000 through 214499998. It proves primality
of small complements only. -/
theorem window428 : ∀ x : ℕ, 214000000 ≤ x → x ≤ 214499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 214000000) (x1 := 214499998) (lo := 214000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 214500000 through 214999998. It proves primality
of small complements only. -/
theorem window429 : ∀ x : ℕ, 214500000 ≤ x → x ≤ 214999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 214500000) (x1 := 214999998) (lo := 214500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 215000000 through 215499998. It proves primality
of small complements only. -/
theorem window430 : ∀ x : ℕ, 215000000 ≤ x → x ≤ 215499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 215000000) (x1 := 215499998) (lo := 215000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 215500000 through 215999998. It proves primality
of small complements only. -/
theorem window431 : ∀ x : ℕ, 215500000 ≤ x → x ≤ 215999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 215500000) (x1 := 215999998) (lo := 215500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 216000000 through 216499998. It proves primality
of small complements only. -/
theorem window432 : ∀ x : ℕ, 216000000 ≤ x → x ≤ 216499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 216000000) (x1 := 216499998) (lo := 216000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 216500000 through 216999998. It proves primality
of small complements only. -/
theorem window433 : ∀ x : ℕ, 216500000 ≤ x → x ≤ 216999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 216500000) (x1 := 216999998) (lo := 216500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 217000000 through 217499998. It proves primality
of small complements only. -/
theorem window434 : ∀ x : ℕ, 217000000 ≤ x → x ≤ 217499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 217000000) (x1 := 217499998) (lo := 217000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 217500000 through 217999998. It proves primality
of small complements only. -/
theorem window435 : ∀ x : ℕ, 217500000 ≤ x → x ≤ 217999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 217500000) (x1 := 217999998) (lo := 217500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 218000000 through 218499998. It proves primality
of small complements only. -/
theorem window436 : ∀ x : ℕ, 218000000 ≤ x → x ≤ 218499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 218000000) (x1 := 218499998) (lo := 218000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 218500000 through 218999998. It proves primality
of small complements only. -/
theorem window437 : ∀ x : ℕ, 218500000 ≤ x → x ≤ 218999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 218500000) (x1 := 218999998) (lo := 218500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 219000000 through 219499998. It proves primality
of small complements only. -/
theorem window438 : ∀ x : ℕ, 219000000 ≤ x → x ≤ 219499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 219000000) (x1 := 219499998) (lo := 219000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 219500000 through 219999998. It proves primality
of small complements only. -/
theorem window439 : ∀ x : ℕ, 219500000 ≤ x → x ≤ 219999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 219500000) (x1 := 219999998) (lo := 219500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 210000000 through 219999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk21_windows : ∀ x : ℕ, 210000000 ≤ x → x ≤ 219999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 420 ≤ k := by omega
  have h2 : k ≤ 439 := by omega
  interval_cases k
  · exact window420 x (by omega) (by omega) he
  · exact window421 x (by omega) (by omega) he
  · exact window422 x (by omega) (by omega) he
  · exact window423 x (by omega) (by omega) he
  · exact window424 x (by omega) (by omega) he
  · exact window425 x (by omega) (by omega) he
  · exact window426 x (by omega) (by omega) he
  · exact window427 x (by omega) (by omega) he
  · exact window428 x (by omega) (by omega) he
  · exact window429 x (by omega) (by omega) he
  · exact window430 x (by omega) (by omega) he
  · exact window431 x (by omega) (by omega) he
  · exact window432 x (by omega) (by omega) he
  · exact window433 x (by omega) (by omega) he
  · exact window434 x (by omega) (by omega) he
  · exact window435 x (by omega) (by omega) he
  · exact window436 x (by omega) (by omega) he
  · exact window437 x (by omega) (by omega) he
  · exact window438 x (by omega) (by omega) he
  · exact window439 x (by omega) (by omega) he

#print axioms chunk21_windows

end LeanLab.DtRS1998.Table2Band200
