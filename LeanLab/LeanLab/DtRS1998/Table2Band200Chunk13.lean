/-
Table 2 row 200, banded list, coverage chunk 13, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 260 to 279 of the banded
list and their union, the even offsets 130000000 through 139999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 130000000 through 130499998. It proves primality
of small complements only. -/
theorem window260 : ∀ x : ℕ, 130000000 ≤ x → x ≤ 130499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 130000000) (x1 := 130499998) (lo := 130000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 130500000 through 130999998. It proves primality
of small complements only. -/
theorem window261 : ∀ x : ℕ, 130500000 ≤ x → x ≤ 130999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 130500000) (x1 := 130999998) (lo := 130500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 131000000 through 131499998. It proves primality
of small complements only. -/
theorem window262 : ∀ x : ℕ, 131000000 ≤ x → x ≤ 131499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 131000000) (x1 := 131499998) (lo := 131000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 131500000 through 131999998. It proves primality
of small complements only. -/
theorem window263 : ∀ x : ℕ, 131500000 ≤ x → x ≤ 131999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 131500000) (x1 := 131999998) (lo := 131500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 132000000 through 132499998. It proves primality
of small complements only. -/
theorem window264 : ∀ x : ℕ, 132000000 ≤ x → x ≤ 132499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 132000000) (x1 := 132499998) (lo := 132000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 132500000 through 132999998. It proves primality
of small complements only. -/
theorem window265 : ∀ x : ℕ, 132500000 ≤ x → x ≤ 132999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 132500000) (x1 := 132999998) (lo := 132500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 133000000 through 133499998. It proves primality
of small complements only. -/
theorem window266 : ∀ x : ℕ, 133000000 ≤ x → x ≤ 133499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 133000000) (x1 := 133499998) (lo := 133000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 133500000 through 133999998. It proves primality
of small complements only. -/
theorem window267 : ∀ x : ℕ, 133500000 ≤ x → x ≤ 133999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 133500000) (x1 := 133999998) (lo := 133500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 134000000 through 134499998. It proves primality
of small complements only. -/
theorem window268 : ∀ x : ℕ, 134000000 ≤ x → x ≤ 134499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 134000000) (x1 := 134499998) (lo := 134000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 134500000 through 134999998. It proves primality
of small complements only. -/
theorem window269 : ∀ x : ℕ, 134500000 ≤ x → x ≤ 134999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 134500000) (x1 := 134999998) (lo := 134500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 135000000 through 135499998. It proves primality
of small complements only. -/
theorem window270 : ∀ x : ℕ, 135000000 ≤ x → x ≤ 135499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 135000000) (x1 := 135499998) (lo := 135000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 135500000 through 135999998. It proves primality
of small complements only. -/
theorem window271 : ∀ x : ℕ, 135500000 ≤ x → x ≤ 135999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 135500000) (x1 := 135999998) (lo := 135500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 136000000 through 136499998. It proves primality
of small complements only. -/
theorem window272 : ∀ x : ℕ, 136000000 ≤ x → x ≤ 136499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 136000000) (x1 := 136499998) (lo := 136000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 136500000 through 136999998. It proves primality
of small complements only. -/
theorem window273 : ∀ x : ℕ, 136500000 ≤ x → x ≤ 136999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 136500000) (x1 := 136999998) (lo := 136500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 137000000 through 137499998. It proves primality
of small complements only. -/
theorem window274 : ∀ x : ℕ, 137000000 ≤ x → x ≤ 137499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 137000000) (x1 := 137499998) (lo := 137000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 137500000 through 137999998. It proves primality
of small complements only. -/
theorem window275 : ∀ x : ℕ, 137500000 ≤ x → x ≤ 137999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 137500000) (x1 := 137999998) (lo := 137500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 138000000 through 138499998. It proves primality
of small complements only. -/
theorem window276 : ∀ x : ℕ, 138000000 ≤ x → x ≤ 138499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 138000000) (x1 := 138499998) (lo := 138000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 138500000 through 138999998. It proves primality
of small complements only. -/
theorem window277 : ∀ x : ℕ, 138500000 ≤ x → x ≤ 138999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 138500000) (x1 := 138999998) (lo := 138500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 139000000 through 139499998. It proves primality
of small complements only. -/
theorem window278 : ∀ x : ℕ, 139000000 ≤ x → x ≤ 139499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 139000000) (x1 := 139499998) (lo := 139000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 139500000 through 139999998. It proves primality
of small complements only. -/
theorem window279 : ∀ x : ℕ, 139500000 ≤ x → x ≤ 139999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 139500000) (x1 := 139999998) (lo := 139500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 130000000 through 139999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk13_windows : ∀ x : ℕ, 130000000 ≤ x → x ≤ 139999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 260 ≤ k := by omega
  have h2 : k ≤ 279 := by omega
  interval_cases k
  · exact window260 x (by omega) (by omega) he
  · exact window261 x (by omega) (by omega) he
  · exact window262 x (by omega) (by omega) he
  · exact window263 x (by omega) (by omega) he
  · exact window264 x (by omega) (by omega) he
  · exact window265 x (by omega) (by omega) he
  · exact window266 x (by omega) (by omega) he
  · exact window267 x (by omega) (by omega) he
  · exact window268 x (by omega) (by omega) he
  · exact window269 x (by omega) (by omega) he
  · exact window270 x (by omega) (by omega) he
  · exact window271 x (by omega) (by omega) he
  · exact window272 x (by omega) (by omega) he
  · exact window273 x (by omega) (by omega) he
  · exact window274 x (by omega) (by omega) he
  · exact window275 x (by omega) (by omega) he
  · exact window276 x (by omega) (by omega) he
  · exact window277 x (by omega) (by omega) he
  · exact window278 x (by omega) (by omega) he
  · exact window279 x (by omega) (by omega) he

#print axioms chunk13_windows

end LeanLab.DtRS1998.Table2Band200
