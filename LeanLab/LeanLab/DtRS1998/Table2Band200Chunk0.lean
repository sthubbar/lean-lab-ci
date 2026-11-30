/-
Table 2 row 200, banded list, coverage chunk 0, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 4 to 19 of the banded
list and their union, the even offsets 2000000 through 9999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 2000000 through 2499998. It proves primality
of small complements only. -/
theorem window4 : ∀ x : ℕ, 2000000 ≤ x → x ≤ 2499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 2000000) (x1 := 2499998) (lo := 2000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 2500000 through 2999998. It proves primality
of small complements only. -/
theorem window5 : ∀ x : ℕ, 2500000 ≤ x → x ≤ 2999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 2500000) (x1 := 2999998) (lo := 2500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 3000000 through 3499998. It proves primality
of small complements only. -/
theorem window6 : ∀ x : ℕ, 3000000 ≤ x → x ≤ 3499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 3000000) (x1 := 3499998) (lo := 3000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 3500000 through 3999998. It proves primality
of small complements only. -/
theorem window7 : ∀ x : ℕ, 3500000 ≤ x → x ≤ 3999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 3500000) (x1 := 3999998) (lo := 3500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 4000000 through 4499998. It proves primality
of small complements only. -/
theorem window8 : ∀ x : ℕ, 4000000 ≤ x → x ≤ 4499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 4000000) (x1 := 4499998) (lo := 4000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 4500000 through 4999998. It proves primality
of small complements only. -/
theorem window9 : ∀ x : ℕ, 4500000 ≤ x → x ≤ 4999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 4500000) (x1 := 4999998) (lo := 4500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 5000000 through 5499998. It proves primality
of small complements only. -/
theorem window10 : ∀ x : ℕ, 5000000 ≤ x → x ≤ 5499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 5000000) (x1 := 5499998) (lo := 5000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 5500000 through 5999998. It proves primality
of small complements only. -/
theorem window11 : ∀ x : ℕ, 5500000 ≤ x → x ≤ 5999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 5500000) (x1 := 5999998) (lo := 5500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 6000000 through 6499998. It proves primality
of small complements only. -/
theorem window12 : ∀ x : ℕ, 6000000 ≤ x → x ≤ 6499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 6000000) (x1 := 6499998) (lo := 6000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 6500000 through 6999998. It proves primality
of small complements only. -/
theorem window13 : ∀ x : ℕ, 6500000 ≤ x → x ≤ 6999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 6500000) (x1 := 6999998) (lo := 6500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 7000000 through 7499998. It proves primality
of small complements only. -/
theorem window14 : ∀ x : ℕ, 7000000 ≤ x → x ≤ 7499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 7000000) (x1 := 7499998) (lo := 7000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 7500000 through 7999998. It proves primality
of small complements only. -/
theorem window15 : ∀ x : ℕ, 7500000 ≤ x → x ≤ 7999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 7500000) (x1 := 7999998) (lo := 7500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 8000000 through 8499998. It proves primality
of small complements only. -/
theorem window16 : ∀ x : ℕ, 8000000 ≤ x → x ≤ 8499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 8000000) (x1 := 8499998) (lo := 8000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 8500000 through 8999998. It proves primality
of small complements only. -/
theorem window17 : ∀ x : ℕ, 8500000 ≤ x → x ≤ 8999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 8500000) (x1 := 8999998) (lo := 8500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 9000000 through 9499998. It proves primality
of small complements only. -/
theorem window18 : ∀ x : ℕ, 9000000 ≤ x → x ≤ 9499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 9000000) (x1 := 9499998) (lo := 9000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 9500000 through 9999998. It proves primality
of small complements only. -/
theorem window19 : ∀ x : ℕ, 9500000 ≤ x → x ≤ 9999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 9500000) (x1 := 9999998) (lo := 9500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 2000000 through 9999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk0_windows : ∀ x : ℕ, 2000000 ≤ x → x ≤ 9999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 4 ≤ k := by omega
  have h2 : k ≤ 19 := by omega
  interval_cases k
  · exact window4 x (by omega) (by omega) he
  · exact window5 x (by omega) (by omega) he
  · exact window6 x (by omega) (by omega) he
  · exact window7 x (by omega) (by omega) he
  · exact window8 x (by omega) (by omega) he
  · exact window9 x (by omega) (by omega) he
  · exact window10 x (by omega) (by omega) he
  · exact window11 x (by omega) (by omega) he
  · exact window12 x (by omega) (by omega) he
  · exact window13 x (by omega) (by omega) he
  · exact window14 x (by omega) (by omega) he
  · exact window15 x (by omega) (by omega) he
  · exact window16 x (by omega) (by omega) he
  · exact window17 x (by omega) (by omega) he
  · exact window18 x (by omega) (by omega) he
  · exact window19 x (by omega) (by omega) he

#print axioms chunk0_windows

end LeanLab.DtRS1998.Table2Band200
