/-
Table 2 row 200, banded list, coverage chunk 16, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 320 to 339 of the banded
list and their union, the even offsets 160000000 through 169999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 160000000 through 160499998. It proves primality
of small complements only. -/
theorem window320 : ∀ x : ℕ, 160000000 ≤ x → x ≤ 160499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 160000000) (x1 := 160499998) (lo := 160000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 160500000 through 160999998. It proves primality
of small complements only. -/
theorem window321 : ∀ x : ℕ, 160500000 ≤ x → x ≤ 160999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 160500000) (x1 := 160999998) (lo := 160500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 161000000 through 161499998. It proves primality
of small complements only. -/
theorem window322 : ∀ x : ℕ, 161000000 ≤ x → x ≤ 161499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 161000000) (x1 := 161499998) (lo := 161000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 161500000 through 161999998. It proves primality
of small complements only. -/
theorem window323 : ∀ x : ℕ, 161500000 ≤ x → x ≤ 161999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 161500000) (x1 := 161999998) (lo := 161500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 162000000 through 162499998. It proves primality
of small complements only. -/
theorem window324 : ∀ x : ℕ, 162000000 ≤ x → x ≤ 162499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 162000000) (x1 := 162499998) (lo := 162000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 162500000 through 162999998. It proves primality
of small complements only. -/
theorem window325 : ∀ x : ℕ, 162500000 ≤ x → x ≤ 162999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 162500000) (x1 := 162999998) (lo := 162500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 163000000 through 163499998. It proves primality
of small complements only. -/
theorem window326 : ∀ x : ℕ, 163000000 ≤ x → x ≤ 163499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 163000000) (x1 := 163499998) (lo := 163000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 163500000 through 163999998. It proves primality
of small complements only. -/
theorem window327 : ∀ x : ℕ, 163500000 ≤ x → x ≤ 163999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 163500000) (x1 := 163999998) (lo := 163500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 164000000 through 164499998. It proves primality
of small complements only. -/
theorem window328 : ∀ x : ℕ, 164000000 ≤ x → x ≤ 164499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 164000000) (x1 := 164499998) (lo := 164000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 164500000 through 164999998. It proves primality
of small complements only. -/
theorem window329 : ∀ x : ℕ, 164500000 ≤ x → x ≤ 164999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 164500000) (x1 := 164999998) (lo := 164500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 165000000 through 165499998. It proves primality
of small complements only. -/
theorem window330 : ∀ x : ℕ, 165000000 ≤ x → x ≤ 165499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 165000000) (x1 := 165499998) (lo := 165000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 165500000 through 165999998. It proves primality
of small complements only. -/
theorem window331 : ∀ x : ℕ, 165500000 ≤ x → x ≤ 165999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 165500000) (x1 := 165999998) (lo := 165500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 166000000 through 166499998. It proves primality
of small complements only. -/
theorem window332 : ∀ x : ℕ, 166000000 ≤ x → x ≤ 166499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 166000000) (x1 := 166499998) (lo := 166000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 166500000 through 166999998. It proves primality
of small complements only. -/
theorem window333 : ∀ x : ℕ, 166500000 ≤ x → x ≤ 166999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 166500000) (x1 := 166999998) (lo := 166500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 167000000 through 167499998. It proves primality
of small complements only. -/
theorem window334 : ∀ x : ℕ, 167000000 ≤ x → x ≤ 167499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 167000000) (x1 := 167499998) (lo := 167000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 167500000 through 167999998. It proves primality
of small complements only. -/
theorem window335 : ∀ x : ℕ, 167500000 ≤ x → x ≤ 167999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 167500000) (x1 := 167999998) (lo := 167500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 168000000 through 168499998. It proves primality
of small complements only. -/
theorem window336 : ∀ x : ℕ, 168000000 ≤ x → x ≤ 168499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 168000000) (x1 := 168499998) (lo := 168000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 168500000 through 168999998. It proves primality
of small complements only. -/
theorem window337 : ∀ x : ℕ, 168500000 ≤ x → x ≤ 168999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 168500000) (x1 := 168999998) (lo := 168500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 169000000 through 169499998. It proves primality
of small complements only. -/
theorem window338 : ∀ x : ℕ, 169000000 ≤ x → x ≤ 169499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 169000000) (x1 := 169499998) (lo := 169000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 169500000 through 169999998. It proves primality
of small complements only. -/
theorem window339 : ∀ x : ℕ, 169500000 ≤ x → x ≤ 169999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 169500000) (x1 := 169999998) (lo := 169500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 160000000 through 169999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk16_windows : ∀ x : ℕ, 160000000 ≤ x → x ≤ 169999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 320 ≤ k := by omega
  have h2 : k ≤ 339 := by omega
  interval_cases k
  · exact window320 x (by omega) (by omega) he
  · exact window321 x (by omega) (by omega) he
  · exact window322 x (by omega) (by omega) he
  · exact window323 x (by omega) (by omega) he
  · exact window324 x (by omega) (by omega) he
  · exact window325 x (by omega) (by omega) he
  · exact window326 x (by omega) (by omega) he
  · exact window327 x (by omega) (by omega) he
  · exact window328 x (by omega) (by omega) he
  · exact window329 x (by omega) (by omega) he
  · exact window330 x (by omega) (by omega) he
  · exact window331 x (by omega) (by omega) he
  · exact window332 x (by omega) (by omega) he
  · exact window333 x (by omega) (by omega) he
  · exact window334 x (by omega) (by omega) he
  · exact window335 x (by omega) (by omega) he
  · exact window336 x (by omega) (by omega) he
  · exact window337 x (by omega) (by omega) he
  · exact window338 x (by omega) (by omega) he
  · exact window339 x (by omega) (by omega) he

#print axioms chunk16_windows

end LeanLab.DtRS1998.Table2Band200
