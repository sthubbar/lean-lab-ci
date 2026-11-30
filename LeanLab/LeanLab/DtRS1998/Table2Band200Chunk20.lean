/-
Table 2 row 200, banded list, coverage chunk 20, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 400 to 419 of the banded
list and their union, the even offsets 200000000 through 209999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 200000000 through 200499998. It proves primality
of small complements only. -/
theorem window400 : ∀ x : ℕ, 200000000 ≤ x → x ≤ 200499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 200000000) (x1 := 200499998) (lo := 200000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 200500000 through 200999998. It proves primality
of small complements only. -/
theorem window401 : ∀ x : ℕ, 200500000 ≤ x → x ≤ 200999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 200500000) (x1 := 200999998) (lo := 200500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 201000000 through 201499998. It proves primality
of small complements only. -/
theorem window402 : ∀ x : ℕ, 201000000 ≤ x → x ≤ 201499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 201000000) (x1 := 201499998) (lo := 201000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 201500000 through 201999998. It proves primality
of small complements only. -/
theorem window403 : ∀ x : ℕ, 201500000 ≤ x → x ≤ 201999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 201500000) (x1 := 201999998) (lo := 201500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 202000000 through 202499998. It proves primality
of small complements only. -/
theorem window404 : ∀ x : ℕ, 202000000 ≤ x → x ≤ 202499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 202000000) (x1 := 202499998) (lo := 202000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 202500000 through 202999998. It proves primality
of small complements only. -/
theorem window405 : ∀ x : ℕ, 202500000 ≤ x → x ≤ 202999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 202500000) (x1 := 202999998) (lo := 202500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 203000000 through 203499998. It proves primality
of small complements only. -/
theorem window406 : ∀ x : ℕ, 203000000 ≤ x → x ≤ 203499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 203000000) (x1 := 203499998) (lo := 203000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 203500000 through 203999998. It proves primality
of small complements only. -/
theorem window407 : ∀ x : ℕ, 203500000 ≤ x → x ≤ 203999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 203500000) (x1 := 203999998) (lo := 203500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 204000000 through 204499998. It proves primality
of small complements only. -/
theorem window408 : ∀ x : ℕ, 204000000 ≤ x → x ≤ 204499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 204000000) (x1 := 204499998) (lo := 204000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 204500000 through 204999998. It proves primality
of small complements only. -/
theorem window409 : ∀ x : ℕ, 204500000 ≤ x → x ≤ 204999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 204500000) (x1 := 204999998) (lo := 204500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 205000000 through 205499998. It proves primality
of small complements only. -/
theorem window410 : ∀ x : ℕ, 205000000 ≤ x → x ≤ 205499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 205000000) (x1 := 205499998) (lo := 205000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 205500000 through 205999998. It proves primality
of small complements only. -/
theorem window411 : ∀ x : ℕ, 205500000 ≤ x → x ≤ 205999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 205500000) (x1 := 205999998) (lo := 205500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 206000000 through 206499998. It proves primality
of small complements only. -/
theorem window412 : ∀ x : ℕ, 206000000 ≤ x → x ≤ 206499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 206000000) (x1 := 206499998) (lo := 206000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 206500000 through 206999998. It proves primality
of small complements only. -/
theorem window413 : ∀ x : ℕ, 206500000 ≤ x → x ≤ 206999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 206500000) (x1 := 206999998) (lo := 206500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 207000000 through 207499998. It proves primality
of small complements only. -/
theorem window414 : ∀ x : ℕ, 207000000 ≤ x → x ≤ 207499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 207000000) (x1 := 207499998) (lo := 207000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 207500000 through 207999998. It proves primality
of small complements only. -/
theorem window415 : ∀ x : ℕ, 207500000 ≤ x → x ≤ 207999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 207500000) (x1 := 207999998) (lo := 207500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 208000000 through 208499998. It proves primality
of small complements only. -/
theorem window416 : ∀ x : ℕ, 208000000 ≤ x → x ≤ 208499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 208000000) (x1 := 208499998) (lo := 208000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 208500000 through 208999998. It proves primality
of small complements only. -/
theorem window417 : ∀ x : ℕ, 208500000 ≤ x → x ≤ 208999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 208500000) (x1 := 208999998) (lo := 208500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 209000000 through 209499998. It proves primality
of small complements only. -/
theorem window418 : ∀ x : ℕ, 209000000 ≤ x → x ≤ 209499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 209000000) (x1 := 209499998) (lo := 209000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 209500000 through 209999998. It proves primality
of small complements only. -/
theorem window419 : ∀ x : ℕ, 209500000 ≤ x → x ≤ 209999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 209500000) (x1 := 209999998) (lo := 209500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 200000000 through 209999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk20_windows : ∀ x : ℕ, 200000000 ≤ x → x ≤ 209999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 400 ≤ k := by omega
  have h2 : k ≤ 419 := by omega
  interval_cases k
  · exact window400 x (by omega) (by omega) he
  · exact window401 x (by omega) (by omega) he
  · exact window402 x (by omega) (by omega) he
  · exact window403 x (by omega) (by omega) he
  · exact window404 x (by omega) (by omega) he
  · exact window405 x (by omega) (by omega) he
  · exact window406 x (by omega) (by omega) he
  · exact window407 x (by omega) (by omega) he
  · exact window408 x (by omega) (by omega) he
  · exact window409 x (by omega) (by omega) he
  · exact window410 x (by omega) (by omega) he
  · exact window411 x (by omega) (by omega) he
  · exact window412 x (by omega) (by omega) he
  · exact window413 x (by omega) (by omega) he
  · exact window414 x (by omega) (by omega) he
  · exact window415 x (by omega) (by omega) he
  · exact window416 x (by omega) (by omega) he
  · exact window417 x (by omega) (by omega) he
  · exact window418 x (by omega) (by omega) he
  · exact window419 x (by omega) (by omega) he

#print axioms chunk20_windows

end LeanLab.DtRS1998.Table2Band200
