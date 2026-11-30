/-
Table 2 row 200, banded list, coverage chunk 18, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 360 to 379 of the banded
list and their union, the even offsets 180000000 through 189999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 180000000 through 180499998. It proves primality
of small complements only. -/
theorem window360 : ∀ x : ℕ, 180000000 ≤ x → x ≤ 180499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 180000000) (x1 := 180499998) (lo := 180000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 180500000 through 180999998. It proves primality
of small complements only. -/
theorem window361 : ∀ x : ℕ, 180500000 ≤ x → x ≤ 180999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 180500000) (x1 := 180999998) (lo := 180500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 181000000 through 181499998. It proves primality
of small complements only. -/
theorem window362 : ∀ x : ℕ, 181000000 ≤ x → x ≤ 181499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 181000000) (x1 := 181499998) (lo := 181000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 181500000 through 181999998. It proves primality
of small complements only. -/
theorem window363 : ∀ x : ℕ, 181500000 ≤ x → x ≤ 181999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 181500000) (x1 := 181999998) (lo := 181500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 182000000 through 182499998. It proves primality
of small complements only. -/
theorem window364 : ∀ x : ℕ, 182000000 ≤ x → x ≤ 182499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 182000000) (x1 := 182499998) (lo := 182000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 182500000 through 182999998. It proves primality
of small complements only. -/
theorem window365 : ∀ x : ℕ, 182500000 ≤ x → x ≤ 182999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 182500000) (x1 := 182999998) (lo := 182500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 183000000 through 183499998. It proves primality
of small complements only. -/
theorem window366 : ∀ x : ℕ, 183000000 ≤ x → x ≤ 183499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 183000000) (x1 := 183499998) (lo := 183000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 183500000 through 183999998. It proves primality
of small complements only. -/
theorem window367 : ∀ x : ℕ, 183500000 ≤ x → x ≤ 183999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 183500000) (x1 := 183999998) (lo := 183500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 184000000 through 184499998. It proves primality
of small complements only. -/
theorem window368 : ∀ x : ℕ, 184000000 ≤ x → x ≤ 184499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 184000000) (x1 := 184499998) (lo := 184000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 184500000 through 184999998. It proves primality
of small complements only. -/
theorem window369 : ∀ x : ℕ, 184500000 ≤ x → x ≤ 184999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 184500000) (x1 := 184999998) (lo := 184500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 185000000 through 185499998. It proves primality
of small complements only. -/
theorem window370 : ∀ x : ℕ, 185000000 ≤ x → x ≤ 185499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 185000000) (x1 := 185499998) (lo := 185000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 185500000 through 185999998. It proves primality
of small complements only. -/
theorem window371 : ∀ x : ℕ, 185500000 ≤ x → x ≤ 185999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 185500000) (x1 := 185999998) (lo := 185500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 186000000 through 186499998. It proves primality
of small complements only. -/
theorem window372 : ∀ x : ℕ, 186000000 ≤ x → x ≤ 186499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 186000000) (x1 := 186499998) (lo := 186000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 186500000 through 186999998. It proves primality
of small complements only. -/
theorem window373 : ∀ x : ℕ, 186500000 ≤ x → x ≤ 186999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 186500000) (x1 := 186999998) (lo := 186500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 187000000 through 187499998. It proves primality
of small complements only. -/
theorem window374 : ∀ x : ℕ, 187000000 ≤ x → x ≤ 187499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 187000000) (x1 := 187499998) (lo := 187000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 187500000 through 187999998. It proves primality
of small complements only. -/
theorem window375 : ∀ x : ℕ, 187500000 ≤ x → x ≤ 187999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 187500000) (x1 := 187999998) (lo := 187500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 188000000 through 188499998. It proves primality
of small complements only. -/
theorem window376 : ∀ x : ℕ, 188000000 ≤ x → x ≤ 188499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 188000000) (x1 := 188499998) (lo := 188000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 188500000 through 188999998. It proves primality
of small complements only. -/
theorem window377 : ∀ x : ℕ, 188500000 ≤ x → x ≤ 188999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 188500000) (x1 := 188999998) (lo := 188500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 189000000 through 189499998. It proves primality
of small complements only. -/
theorem window378 : ∀ x : ℕ, 189000000 ≤ x → x ≤ 189499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 189000000) (x1 := 189499998) (lo := 189000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 189500000 through 189999998. It proves primality
of small complements only. -/
theorem window379 : ∀ x : ℕ, 189500000 ≤ x → x ≤ 189999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 189500000) (x1 := 189999998) (lo := 189500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 180000000 through 189999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk18_windows : ∀ x : ℕ, 180000000 ≤ x → x ≤ 189999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 360 ≤ k := by omega
  have h2 : k ≤ 379 := by omega
  interval_cases k
  · exact window360 x (by omega) (by omega) he
  · exact window361 x (by omega) (by omega) he
  · exact window362 x (by omega) (by omega) he
  · exact window363 x (by omega) (by omega) he
  · exact window364 x (by omega) (by omega) he
  · exact window365 x (by omega) (by omega) he
  · exact window366 x (by omega) (by omega) he
  · exact window367 x (by omega) (by omega) he
  · exact window368 x (by omega) (by omega) he
  · exact window369 x (by omega) (by omega) he
  · exact window370 x (by omega) (by omega) he
  · exact window371 x (by omega) (by omega) he
  · exact window372 x (by omega) (by omega) he
  · exact window373 x (by omega) (by omega) he
  · exact window374 x (by omega) (by omega) he
  · exact window375 x (by omega) (by omega) he
  · exact window376 x (by omega) (by omega) he
  · exact window377 x (by omega) (by omega) he
  · exact window378 x (by omega) (by omega) he
  · exact window379 x (by omega) (by omega) he

#print axioms chunk18_windows

end LeanLab.DtRS1998.Table2Band200
