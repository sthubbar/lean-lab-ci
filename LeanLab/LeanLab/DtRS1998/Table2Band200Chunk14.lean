/-
Table 2 row 200, banded list, coverage chunk 14, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 280 to 299 of the banded
list and their union, the even offsets 140000000 through 149999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 140000000 through 140499998. It proves primality
of small complements only. -/
theorem window280 : ∀ x : ℕ, 140000000 ≤ x → x ≤ 140499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 140000000) (x1 := 140499998) (lo := 140000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 140500000 through 140999998. It proves primality
of small complements only. -/
theorem window281 : ∀ x : ℕ, 140500000 ≤ x → x ≤ 140999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 140500000) (x1 := 140999998) (lo := 140500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 141000000 through 141499998. It proves primality
of small complements only. -/
theorem window282 : ∀ x : ℕ, 141000000 ≤ x → x ≤ 141499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 141000000) (x1 := 141499998) (lo := 141000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 141500000 through 141999998. It proves primality
of small complements only. -/
theorem window283 : ∀ x : ℕ, 141500000 ≤ x → x ≤ 141999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 141500000) (x1 := 141999998) (lo := 141500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 142000000 through 142499998. It proves primality
of small complements only. -/
theorem window284 : ∀ x : ℕ, 142000000 ≤ x → x ≤ 142499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 142000000) (x1 := 142499998) (lo := 142000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 142500000 through 142999998. It proves primality
of small complements only. -/
theorem window285 : ∀ x : ℕ, 142500000 ≤ x → x ≤ 142999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 142500000) (x1 := 142999998) (lo := 142500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 143000000 through 143499998. It proves primality
of small complements only. -/
theorem window286 : ∀ x : ℕ, 143000000 ≤ x → x ≤ 143499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 143000000) (x1 := 143499998) (lo := 143000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 143500000 through 143999998. It proves primality
of small complements only. -/
theorem window287 : ∀ x : ℕ, 143500000 ≤ x → x ≤ 143999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 143500000) (x1 := 143999998) (lo := 143500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 144000000 through 144499998. It proves primality
of small complements only. -/
theorem window288 : ∀ x : ℕ, 144000000 ≤ x → x ≤ 144499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 144000000) (x1 := 144499998) (lo := 144000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 144500000 through 144999998. It proves primality
of small complements only. -/
theorem window289 : ∀ x : ℕ, 144500000 ≤ x → x ≤ 144999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 144500000) (x1 := 144999998) (lo := 144500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 145000000 through 145499998. It proves primality
of small complements only. -/
theorem window290 : ∀ x : ℕ, 145000000 ≤ x → x ≤ 145499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 145000000) (x1 := 145499998) (lo := 145000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 145500000 through 145999998. It proves primality
of small complements only. -/
theorem window291 : ∀ x : ℕ, 145500000 ≤ x → x ≤ 145999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 145500000) (x1 := 145999998) (lo := 145500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 146000000 through 146499998. It proves primality
of small complements only. -/
theorem window292 : ∀ x : ℕ, 146000000 ≤ x → x ≤ 146499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 146000000) (x1 := 146499998) (lo := 146000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 146500000 through 146999998. It proves primality
of small complements only. -/
theorem window293 : ∀ x : ℕ, 146500000 ≤ x → x ≤ 146999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 146500000) (x1 := 146999998) (lo := 146500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 147000000 through 147499998. It proves primality
of small complements only. -/
theorem window294 : ∀ x : ℕ, 147000000 ≤ x → x ≤ 147499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 147000000) (x1 := 147499998) (lo := 147000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 147500000 through 147999998. It proves primality
of small complements only. -/
theorem window295 : ∀ x : ℕ, 147500000 ≤ x → x ≤ 147999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 147500000) (x1 := 147999998) (lo := 147500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 148000000 through 148499998. It proves primality
of small complements only. -/
theorem window296 : ∀ x : ℕ, 148000000 ≤ x → x ≤ 148499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 148000000) (x1 := 148499998) (lo := 148000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 148500000 through 148999998. It proves primality
of small complements only. -/
theorem window297 : ∀ x : ℕ, 148500000 ≤ x → x ≤ 148999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 148500000) (x1 := 148999998) (lo := 148500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 149000000 through 149499998. It proves primality
of small complements only. -/
theorem window298 : ∀ x : ℕ, 149000000 ≤ x → x ≤ 149499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 149000000) (x1 := 149499998) (lo := 149000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 149500000 through 149999998. It proves primality
of small complements only. -/
theorem window299 : ∀ x : ℕ, 149500000 ≤ x → x ≤ 149999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 149500000) (x1 := 149999998) (lo := 149500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 140000000 through 149999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk14_windows : ∀ x : ℕ, 140000000 ≤ x → x ≤ 149999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 280 ≤ k := by omega
  have h2 : k ≤ 299 := by omega
  interval_cases k
  · exact window280 x (by omega) (by omega) he
  · exact window281 x (by omega) (by omega) he
  · exact window282 x (by omega) (by omega) he
  · exact window283 x (by omega) (by omega) he
  · exact window284 x (by omega) (by omega) he
  · exact window285 x (by omega) (by omega) he
  · exact window286 x (by omega) (by omega) he
  · exact window287 x (by omega) (by omega) he
  · exact window288 x (by omega) (by omega) he
  · exact window289 x (by omega) (by omega) he
  · exact window290 x (by omega) (by omega) he
  · exact window291 x (by omega) (by omega) he
  · exact window292 x (by omega) (by omega) he
  · exact window293 x (by omega) (by omega) he
  · exact window294 x (by omega) (by omega) he
  · exact window295 x (by omega) (by omega) he
  · exact window296 x (by omega) (by omega) he
  · exact window297 x (by omega) (by omega) he
  · exact window298 x (by omega) (by omega) he
  · exact window299 x (by omega) (by omega) he

#print axioms chunk14_windows

end LeanLab.DtRS1998.Table2Band200
