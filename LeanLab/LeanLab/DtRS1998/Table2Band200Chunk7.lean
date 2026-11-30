/-
Table 2 row 200, banded list, coverage chunk 7, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 140 to 159 of the banded
list and their union, the even offsets 70000000 through 79999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 70000000 through 70499998. It proves primality
of small complements only. -/
theorem window140 : ∀ x : ℕ, 70000000 ≤ x → x ≤ 70499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 70000000) (x1 := 70499998) (lo := 70000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 70500000 through 70999998. It proves primality
of small complements only. -/
theorem window141 : ∀ x : ℕ, 70500000 ≤ x → x ≤ 70999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 70500000) (x1 := 70999998) (lo := 70500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 71000000 through 71499998. It proves primality
of small complements only. -/
theorem window142 : ∀ x : ℕ, 71000000 ≤ x → x ≤ 71499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 71000000) (x1 := 71499998) (lo := 71000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 71500000 through 71999998. It proves primality
of small complements only. -/
theorem window143 : ∀ x : ℕ, 71500000 ≤ x → x ≤ 71999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 71500000) (x1 := 71999998) (lo := 71500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 72000000 through 72499998. It proves primality
of small complements only. -/
theorem window144 : ∀ x : ℕ, 72000000 ≤ x → x ≤ 72499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 72000000) (x1 := 72499998) (lo := 72000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 72500000 through 72999998. It proves primality
of small complements only. -/
theorem window145 : ∀ x : ℕ, 72500000 ≤ x → x ≤ 72999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 72500000) (x1 := 72999998) (lo := 72500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 73000000 through 73499998. It proves primality
of small complements only. -/
theorem window146 : ∀ x : ℕ, 73000000 ≤ x → x ≤ 73499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 73000000) (x1 := 73499998) (lo := 73000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 73500000 through 73999998. It proves primality
of small complements only. -/
theorem window147 : ∀ x : ℕ, 73500000 ≤ x → x ≤ 73999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 73500000) (x1 := 73999998) (lo := 73500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 74000000 through 74499998. It proves primality
of small complements only. -/
theorem window148 : ∀ x : ℕ, 74000000 ≤ x → x ≤ 74499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 74000000) (x1 := 74499998) (lo := 74000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 74500000 through 74999998. It proves primality
of small complements only. -/
theorem window149 : ∀ x : ℕ, 74500000 ≤ x → x ≤ 74999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 74500000) (x1 := 74999998) (lo := 74500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 75000000 through 75499998. It proves primality
of small complements only. -/
theorem window150 : ∀ x : ℕ, 75000000 ≤ x → x ≤ 75499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 75000000) (x1 := 75499998) (lo := 75000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 75500000 through 75999998. It proves primality
of small complements only. -/
theorem window151 : ∀ x : ℕ, 75500000 ≤ x → x ≤ 75999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 75500000) (x1 := 75999998) (lo := 75500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 76000000 through 76499998. It proves primality
of small complements only. -/
theorem window152 : ∀ x : ℕ, 76000000 ≤ x → x ≤ 76499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 76000000) (x1 := 76499998) (lo := 76000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 76500000 through 76999998. It proves primality
of small complements only. -/
theorem window153 : ∀ x : ℕ, 76500000 ≤ x → x ≤ 76999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 76500000) (x1 := 76999998) (lo := 76500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 77000000 through 77499998. It proves primality
of small complements only. -/
theorem window154 : ∀ x : ℕ, 77000000 ≤ x → x ≤ 77499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 77000000) (x1 := 77499998) (lo := 77000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 77500000 through 77999998. It proves primality
of small complements only. -/
theorem window155 : ∀ x : ℕ, 77500000 ≤ x → x ≤ 77999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 77500000) (x1 := 77999998) (lo := 77500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 78000000 through 78499998. It proves primality
of small complements only. -/
theorem window156 : ∀ x : ℕ, 78000000 ≤ x → x ≤ 78499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 78000000) (x1 := 78499998) (lo := 78000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 78500000 through 78999998. It proves primality
of small complements only. -/
theorem window157 : ∀ x : ℕ, 78500000 ≤ x → x ≤ 78999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 78500000) (x1 := 78999998) (lo := 78500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 79000000 through 79499998. It proves primality
of small complements only. -/
theorem window158 : ∀ x : ℕ, 79000000 ≤ x → x ≤ 79499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 79000000) (x1 := 79499998) (lo := 79000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 79500000 through 79999998. It proves primality
of small complements only. -/
theorem window159 : ∀ x : ℕ, 79500000 ≤ x → x ≤ 79999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 79500000) (x1 := 79999998) (lo := 79500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 70000000 through 79999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk7_windows : ∀ x : ℕ, 70000000 ≤ x → x ≤ 79999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 140 ≤ k := by omega
  have h2 : k ≤ 159 := by omega
  interval_cases k
  · exact window140 x (by omega) (by omega) he
  · exact window141 x (by omega) (by omega) he
  · exact window142 x (by omega) (by omega) he
  · exact window143 x (by omega) (by omega) he
  · exact window144 x (by omega) (by omega) he
  · exact window145 x (by omega) (by omega) he
  · exact window146 x (by omega) (by omega) he
  · exact window147 x (by omega) (by omega) he
  · exact window148 x (by omega) (by omega) he
  · exact window149 x (by omega) (by omega) he
  · exact window150 x (by omega) (by omega) he
  · exact window151 x (by omega) (by omega) he
  · exact window152 x (by omega) (by omega) he
  · exact window153 x (by omega) (by omega) he
  · exact window154 x (by omega) (by omega) he
  · exact window155 x (by omega) (by omega) he
  · exact window156 x (by omega) (by omega) he
  · exact window157 x (by omega) (by omega) he
  · exact window158 x (by omega) (by omega) he
  · exact window159 x (by omega) (by omega) he

#print axioms chunk7_windows

end LeanLab.DtRS1998.Table2Band200
