/-
Table 2 row 200, banded list, coverage chunk 19, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 380 to 399 of the banded
list and their union, the even offsets 190000000 through 199999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 190000000 through 190499998. It proves primality
of small complements only. -/
theorem window380 : ∀ x : ℕ, 190000000 ≤ x → x ≤ 190499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 190000000) (x1 := 190499998) (lo := 190000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 190500000 through 190999998. It proves primality
of small complements only. -/
theorem window381 : ∀ x : ℕ, 190500000 ≤ x → x ≤ 190999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 190500000) (x1 := 190999998) (lo := 190500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 191000000 through 191499998. It proves primality
of small complements only. -/
theorem window382 : ∀ x : ℕ, 191000000 ≤ x → x ≤ 191499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 191000000) (x1 := 191499998) (lo := 191000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 191500000 through 191999998. It proves primality
of small complements only. -/
theorem window383 : ∀ x : ℕ, 191500000 ≤ x → x ≤ 191999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 191500000) (x1 := 191999998) (lo := 191500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 192000000 through 192499998. It proves primality
of small complements only. -/
theorem window384 : ∀ x : ℕ, 192000000 ≤ x → x ≤ 192499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 192000000) (x1 := 192499998) (lo := 192000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 192500000 through 192999998. It proves primality
of small complements only. -/
theorem window385 : ∀ x : ℕ, 192500000 ≤ x → x ≤ 192999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 192500000) (x1 := 192999998) (lo := 192500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 193000000 through 193499998. It proves primality
of small complements only. -/
theorem window386 : ∀ x : ℕ, 193000000 ≤ x → x ≤ 193499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 193000000) (x1 := 193499998) (lo := 193000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 193500000 through 193999998. It proves primality
of small complements only. -/
theorem window387 : ∀ x : ℕ, 193500000 ≤ x → x ≤ 193999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 193500000) (x1 := 193999998) (lo := 193500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 194000000 through 194499998. It proves primality
of small complements only. -/
theorem window388 : ∀ x : ℕ, 194000000 ≤ x → x ≤ 194499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 194000000) (x1 := 194499998) (lo := 194000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 194500000 through 194999998. It proves primality
of small complements only. -/
theorem window389 : ∀ x : ℕ, 194500000 ≤ x → x ≤ 194999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 194500000) (x1 := 194999998) (lo := 194500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 195000000 through 195499998. It proves primality
of small complements only. -/
theorem window390 : ∀ x : ℕ, 195000000 ≤ x → x ≤ 195499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 195000000) (x1 := 195499998) (lo := 195000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 195500000 through 195999998. It proves primality
of small complements only. -/
theorem window391 : ∀ x : ℕ, 195500000 ≤ x → x ≤ 195999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 195500000) (x1 := 195999998) (lo := 195500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 196000000 through 196499998. It proves primality
of small complements only. -/
theorem window392 : ∀ x : ℕ, 196000000 ≤ x → x ≤ 196499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 196000000) (x1 := 196499998) (lo := 196000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 196500000 through 196999998. It proves primality
of small complements only. -/
theorem window393 : ∀ x : ℕ, 196500000 ≤ x → x ≤ 196999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 196500000) (x1 := 196999998) (lo := 196500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 197000000 through 197499998. It proves primality
of small complements only. -/
theorem window394 : ∀ x : ℕ, 197000000 ≤ x → x ≤ 197499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 197000000) (x1 := 197499998) (lo := 197000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 197500000 through 197999998. It proves primality
of small complements only. -/
theorem window395 : ∀ x : ℕ, 197500000 ≤ x → x ≤ 197999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 197500000) (x1 := 197999998) (lo := 197500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 198000000 through 198499998. It proves primality
of small complements only. -/
theorem window396 : ∀ x : ℕ, 198000000 ≤ x → x ≤ 198499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 198000000) (x1 := 198499998) (lo := 198000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 198500000 through 198999998. It proves primality
of small complements only. -/
theorem window397 : ∀ x : ℕ, 198500000 ≤ x → x ≤ 198999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 198500000) (x1 := 198999998) (lo := 198500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 199000000 through 199499998. It proves primality
of small complements only. -/
theorem window398 : ∀ x : ℕ, 199000000 ≤ x → x ≤ 199499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 199000000) (x1 := 199499998) (lo := 199000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 199500000 through 199999998. It proves primality
of small complements only. -/
theorem window399 : ∀ x : ℕ, 199500000 ≤ x → x ≤ 199999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 199500000) (x1 := 199999998) (lo := 199500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 190000000 through 199999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk19_windows : ∀ x : ℕ, 190000000 ≤ x → x ≤ 199999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 380 ≤ k := by omega
  have h2 : k ≤ 399 := by omega
  interval_cases k
  · exact window380 x (by omega) (by omega) he
  · exact window381 x (by omega) (by omega) he
  · exact window382 x (by omega) (by omega) he
  · exact window383 x (by omega) (by omega) he
  · exact window384 x (by omega) (by omega) he
  · exact window385 x (by omega) (by omega) he
  · exact window386 x (by omega) (by omega) he
  · exact window387 x (by omega) (by omega) he
  · exact window388 x (by omega) (by omega) he
  · exact window389 x (by omega) (by omega) he
  · exact window390 x (by omega) (by omega) he
  · exact window391 x (by omega) (by omega) he
  · exact window392 x (by omega) (by omega) he
  · exact window393 x (by omega) (by omega) he
  · exact window394 x (by omega) (by omega) he
  · exact window395 x (by omega) (by omega) he
  · exact window396 x (by omega) (by omega) he
  · exact window397 x (by omega) (by omega) he
  · exact window398 x (by omega) (by omega) he
  · exact window399 x (by omega) (by omega) he

#print axioms chunk19_windows

end LeanLab.DtRS1998.Table2Band200
