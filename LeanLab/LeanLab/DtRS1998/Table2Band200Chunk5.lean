/-
Table 2 row 200, banded list, coverage chunk 5, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 100 to 119 of the banded
list and their union, the even offsets 50000000 through 59999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 50000000 through 50499998. It proves primality
of small complements only. -/
theorem window100 : ∀ x : ℕ, 50000000 ≤ x → x ≤ 50499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 50000000) (x1 := 50499998) (lo := 50000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 50500000 through 50999998. It proves primality
of small complements only. -/
theorem window101 : ∀ x : ℕ, 50500000 ≤ x → x ≤ 50999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 50500000) (x1 := 50999998) (lo := 50500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 51000000 through 51499998. It proves primality
of small complements only. -/
theorem window102 : ∀ x : ℕ, 51000000 ≤ x → x ≤ 51499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 51000000) (x1 := 51499998) (lo := 51000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 51500000 through 51999998. It proves primality
of small complements only. -/
theorem window103 : ∀ x : ℕ, 51500000 ≤ x → x ≤ 51999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 51500000) (x1 := 51999998) (lo := 51500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 52000000 through 52499998. It proves primality
of small complements only. -/
theorem window104 : ∀ x : ℕ, 52000000 ≤ x → x ≤ 52499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 52000000) (x1 := 52499998) (lo := 52000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 52500000 through 52999998. It proves primality
of small complements only. -/
theorem window105 : ∀ x : ℕ, 52500000 ≤ x → x ≤ 52999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 52500000) (x1 := 52999998) (lo := 52500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 53000000 through 53499998. It proves primality
of small complements only. -/
theorem window106 : ∀ x : ℕ, 53000000 ≤ x → x ≤ 53499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 53000000) (x1 := 53499998) (lo := 53000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 53500000 through 53999998. It proves primality
of small complements only. -/
theorem window107 : ∀ x : ℕ, 53500000 ≤ x → x ≤ 53999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 53500000) (x1 := 53999998) (lo := 53500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 54000000 through 54499998. It proves primality
of small complements only. -/
theorem window108 : ∀ x : ℕ, 54000000 ≤ x → x ≤ 54499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 54000000) (x1 := 54499998) (lo := 54000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 54500000 through 54999998. It proves primality
of small complements only. -/
theorem window109 : ∀ x : ℕ, 54500000 ≤ x → x ≤ 54999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 54500000) (x1 := 54999998) (lo := 54500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 55000000 through 55499998. It proves primality
of small complements only. -/
theorem window110 : ∀ x : ℕ, 55000000 ≤ x → x ≤ 55499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 55000000) (x1 := 55499998) (lo := 55000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 55500000 through 55999998. It proves primality
of small complements only. -/
theorem window111 : ∀ x : ℕ, 55500000 ≤ x → x ≤ 55999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 55500000) (x1 := 55999998) (lo := 55500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 56000000 through 56499998. It proves primality
of small complements only. -/
theorem window112 : ∀ x : ℕ, 56000000 ≤ x → x ≤ 56499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 56000000) (x1 := 56499998) (lo := 56000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 56500000 through 56999998. It proves primality
of small complements only. -/
theorem window113 : ∀ x : ℕ, 56500000 ≤ x → x ≤ 56999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 56500000) (x1 := 56999998) (lo := 56500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 57000000 through 57499998. It proves primality
of small complements only. -/
theorem window114 : ∀ x : ℕ, 57000000 ≤ x → x ≤ 57499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 57000000) (x1 := 57499998) (lo := 57000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 57500000 through 57999998. It proves primality
of small complements only. -/
theorem window115 : ∀ x : ℕ, 57500000 ≤ x → x ≤ 57999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 57500000) (x1 := 57999998) (lo := 57500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 58000000 through 58499998. It proves primality
of small complements only. -/
theorem window116 : ∀ x : ℕ, 58000000 ≤ x → x ≤ 58499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 58000000) (x1 := 58499998) (lo := 58000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 58500000 through 58999998. It proves primality
of small complements only. -/
theorem window117 : ∀ x : ℕ, 58500000 ≤ x → x ≤ 58999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 58500000) (x1 := 58999998) (lo := 58500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 59000000 through 59499998. It proves primality
of small complements only. -/
theorem window118 : ∀ x : ℕ, 59000000 ≤ x → x ≤ 59499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 59000000) (x1 := 59499998) (lo := 59000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 59500000 through 59999998. It proves primality
of small complements only. -/
theorem window119 : ∀ x : ℕ, 59500000 ≤ x → x ≤ 59999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 59500000) (x1 := 59999998) (lo := 59500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 50000000 through 59999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk5_windows : ∀ x : ℕ, 50000000 ≤ x → x ≤ 59999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 100 ≤ k := by omega
  have h2 : k ≤ 119 := by omega
  interval_cases k
  · exact window100 x (by omega) (by omega) he
  · exact window101 x (by omega) (by omega) he
  · exact window102 x (by omega) (by omega) he
  · exact window103 x (by omega) (by omega) he
  · exact window104 x (by omega) (by omega) he
  · exact window105 x (by omega) (by omega) he
  · exact window106 x (by omega) (by omega) he
  · exact window107 x (by omega) (by omega) he
  · exact window108 x (by omega) (by omega) he
  · exact window109 x (by omega) (by omega) he
  · exact window110 x (by omega) (by omega) he
  · exact window111 x (by omega) (by omega) he
  · exact window112 x (by omega) (by omega) he
  · exact window113 x (by omega) (by omega) he
  · exact window114 x (by omega) (by omega) he
  · exact window115 x (by omega) (by omega) he
  · exact window116 x (by omega) (by omega) he
  · exact window117 x (by omega) (by omega) he
  · exact window118 x (by omega) (by omega) he
  · exact window119 x (by omega) (by omega) he

#print axioms chunk5_windows

end LeanLab.DtRS1998.Table2Band200
