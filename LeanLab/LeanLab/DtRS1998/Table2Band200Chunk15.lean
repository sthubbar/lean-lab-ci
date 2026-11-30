/-
Table 2 row 200, banded list, coverage chunk 15, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 300 to 319 of the banded
list and their union, the even offsets 150000000 through 159999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 150000000 through 150499998. It proves primality
of small complements only. -/
theorem window300 : ∀ x : ℕ, 150000000 ≤ x → x ≤ 150499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 150000000) (x1 := 150499998) (lo := 150000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 150500000 through 150999998. It proves primality
of small complements only. -/
theorem window301 : ∀ x : ℕ, 150500000 ≤ x → x ≤ 150999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 150500000) (x1 := 150999998) (lo := 150500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 151000000 through 151499998. It proves primality
of small complements only. -/
theorem window302 : ∀ x : ℕ, 151000000 ≤ x → x ≤ 151499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 151000000) (x1 := 151499998) (lo := 151000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 151500000 through 151999998. It proves primality
of small complements only. -/
theorem window303 : ∀ x : ℕ, 151500000 ≤ x → x ≤ 151999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 151500000) (x1 := 151999998) (lo := 151500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 152000000 through 152499998. It proves primality
of small complements only. -/
theorem window304 : ∀ x : ℕ, 152000000 ≤ x → x ≤ 152499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 152000000) (x1 := 152499998) (lo := 152000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 152500000 through 152999998. It proves primality
of small complements only. -/
theorem window305 : ∀ x : ℕ, 152500000 ≤ x → x ≤ 152999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 152500000) (x1 := 152999998) (lo := 152500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 153000000 through 153499998. It proves primality
of small complements only. -/
theorem window306 : ∀ x : ℕ, 153000000 ≤ x → x ≤ 153499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 153000000) (x1 := 153499998) (lo := 153000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 153500000 through 153999998. It proves primality
of small complements only. -/
theorem window307 : ∀ x : ℕ, 153500000 ≤ x → x ≤ 153999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 153500000) (x1 := 153999998) (lo := 153500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 154000000 through 154499998. It proves primality
of small complements only. -/
theorem window308 : ∀ x : ℕ, 154000000 ≤ x → x ≤ 154499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 154000000) (x1 := 154499998) (lo := 154000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 154500000 through 154999998. It proves primality
of small complements only. -/
theorem window309 : ∀ x : ℕ, 154500000 ≤ x → x ≤ 154999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 154500000) (x1 := 154999998) (lo := 154500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 155000000 through 155499998. It proves primality
of small complements only. -/
theorem window310 : ∀ x : ℕ, 155000000 ≤ x → x ≤ 155499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 155000000) (x1 := 155499998) (lo := 155000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 155500000 through 155999998. It proves primality
of small complements only. -/
theorem window311 : ∀ x : ℕ, 155500000 ≤ x → x ≤ 155999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 155500000) (x1 := 155999998) (lo := 155500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 156000000 through 156499998. It proves primality
of small complements only. -/
theorem window312 : ∀ x : ℕ, 156000000 ≤ x → x ≤ 156499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 156000000) (x1 := 156499998) (lo := 156000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 156500000 through 156999998. It proves primality
of small complements only. -/
theorem window313 : ∀ x : ℕ, 156500000 ≤ x → x ≤ 156999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 156500000) (x1 := 156999998) (lo := 156500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 157000000 through 157499998. It proves primality
of small complements only. -/
theorem window314 : ∀ x : ℕ, 157000000 ≤ x → x ≤ 157499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 157000000) (x1 := 157499998) (lo := 157000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 157500000 through 157999998. It proves primality
of small complements only. -/
theorem window315 : ∀ x : ℕ, 157500000 ≤ x → x ≤ 157999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 157500000) (x1 := 157999998) (lo := 157500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 158000000 through 158499998. It proves primality
of small complements only. -/
theorem window316 : ∀ x : ℕ, 158000000 ≤ x → x ≤ 158499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 158000000) (x1 := 158499998) (lo := 158000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 158500000 through 158999998. It proves primality
of small complements only. -/
theorem window317 : ∀ x : ℕ, 158500000 ≤ x → x ≤ 158999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 158500000) (x1 := 158999998) (lo := 158500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 159000000 through 159499998. It proves primality
of small complements only. -/
theorem window318 : ∀ x : ℕ, 159000000 ≤ x → x ≤ 159499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 159000000) (x1 := 159499998) (lo := 159000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 159500000 through 159999998. It proves primality
of small complements only. -/
theorem window319 : ∀ x : ℕ, 159500000 ≤ x → x ≤ 159999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 159500000) (x1 := 159999998) (lo := 159500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 150000000 through 159999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk15_windows : ∀ x : ℕ, 150000000 ≤ x → x ≤ 159999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 300 ≤ k := by omega
  have h2 : k ≤ 319 := by omega
  interval_cases k
  · exact window300 x (by omega) (by omega) he
  · exact window301 x (by omega) (by omega) he
  · exact window302 x (by omega) (by omega) he
  · exact window303 x (by omega) (by omega) he
  · exact window304 x (by omega) (by omega) he
  · exact window305 x (by omega) (by omega) he
  · exact window306 x (by omega) (by omega) he
  · exact window307 x (by omega) (by omega) he
  · exact window308 x (by omega) (by omega) he
  · exact window309 x (by omega) (by omega) he
  · exact window310 x (by omega) (by omega) he
  · exact window311 x (by omega) (by omega) he
  · exact window312 x (by omega) (by omega) he
  · exact window313 x (by omega) (by omega) he
  · exact window314 x (by omega) (by omega) he
  · exact window315 x (by omega) (by omega) he
  · exact window316 x (by omega) (by omega) he
  · exact window317 x (by omega) (by omega) he
  · exact window318 x (by omega) (by omega) he
  · exact window319 x (by omega) (by omega) he

#print axioms chunk15_windows

end LeanLab.DtRS1998.Table2Band200
