/-
Table 2 row 200, banded list, coverage chunk 4, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 80 to 99 of the banded
list and their union, the even offsets 40000000 through 49999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 40000000 through 40499998. It proves primality
of small complements only. -/
theorem window80 : ∀ x : ℕ, 40000000 ≤ x → x ≤ 40499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 40000000) (x1 := 40499998) (lo := 40000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 40500000 through 40999998. It proves primality
of small complements only. -/
theorem window81 : ∀ x : ℕ, 40500000 ≤ x → x ≤ 40999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 40500000) (x1 := 40999998) (lo := 40500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 41000000 through 41499998. It proves primality
of small complements only. -/
theorem window82 : ∀ x : ℕ, 41000000 ≤ x → x ≤ 41499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 41000000) (x1 := 41499998) (lo := 41000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 41500000 through 41999998. It proves primality
of small complements only. -/
theorem window83 : ∀ x : ℕ, 41500000 ≤ x → x ≤ 41999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 41500000) (x1 := 41999998) (lo := 41500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 42000000 through 42499998. It proves primality
of small complements only. -/
theorem window84 : ∀ x : ℕ, 42000000 ≤ x → x ≤ 42499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 42000000) (x1 := 42499998) (lo := 42000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 42500000 through 42999998. It proves primality
of small complements only. -/
theorem window85 : ∀ x : ℕ, 42500000 ≤ x → x ≤ 42999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 42500000) (x1 := 42999998) (lo := 42500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 43000000 through 43499998. It proves primality
of small complements only. -/
theorem window86 : ∀ x : ℕ, 43000000 ≤ x → x ≤ 43499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 43000000) (x1 := 43499998) (lo := 43000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 43500000 through 43999998. It proves primality
of small complements only. -/
theorem window87 : ∀ x : ℕ, 43500000 ≤ x → x ≤ 43999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 43500000) (x1 := 43999998) (lo := 43500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 44000000 through 44499998. It proves primality
of small complements only. -/
theorem window88 : ∀ x : ℕ, 44000000 ≤ x → x ≤ 44499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 44000000) (x1 := 44499998) (lo := 44000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 44500000 through 44999998. It proves primality
of small complements only. -/
theorem window89 : ∀ x : ℕ, 44500000 ≤ x → x ≤ 44999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 44500000) (x1 := 44999998) (lo := 44500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 45000000 through 45499998. It proves primality
of small complements only. -/
theorem window90 : ∀ x : ℕ, 45000000 ≤ x → x ≤ 45499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 45000000) (x1 := 45499998) (lo := 45000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 45500000 through 45999998. It proves primality
of small complements only. -/
theorem window91 : ∀ x : ℕ, 45500000 ≤ x → x ≤ 45999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 45500000) (x1 := 45999998) (lo := 45500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 46000000 through 46499998. It proves primality
of small complements only. -/
theorem window92 : ∀ x : ℕ, 46000000 ≤ x → x ≤ 46499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 46000000) (x1 := 46499998) (lo := 46000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 46500000 through 46999998. It proves primality
of small complements only. -/
theorem window93 : ∀ x : ℕ, 46500000 ≤ x → x ≤ 46999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 46500000) (x1 := 46999998) (lo := 46500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 47000000 through 47499998. It proves primality
of small complements only. -/
theorem window94 : ∀ x : ℕ, 47000000 ≤ x → x ≤ 47499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 47000000) (x1 := 47499998) (lo := 47000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 47500000 through 47999998. It proves primality
of small complements only. -/
theorem window95 : ∀ x : ℕ, 47500000 ≤ x → x ≤ 47999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 47500000) (x1 := 47999998) (lo := 47500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 48000000 through 48499998. It proves primality
of small complements only. -/
theorem window96 : ∀ x : ℕ, 48000000 ≤ x → x ≤ 48499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 48000000) (x1 := 48499998) (lo := 48000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 48500000 through 48999998. It proves primality
of small complements only. -/
theorem window97 : ∀ x : ℕ, 48500000 ≤ x → x ≤ 48999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 48500000) (x1 := 48999998) (lo := 48500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 49000000 through 49499998. It proves primality
of small complements only. -/
theorem window98 : ∀ x : ℕ, 49000000 ≤ x → x ≤ 49499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 49000000) (x1 := 49499998) (lo := 49000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 49500000 through 49999998. It proves primality
of small complements only. -/
theorem window99 : ∀ x : ℕ, 49500000 ≤ x → x ≤ 49999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 49500000) (x1 := 49999998) (lo := 49500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 40000000 through 49999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk4_windows : ∀ x : ℕ, 40000000 ≤ x → x ≤ 49999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 80 ≤ k := by omega
  have h2 : k ≤ 99 := by omega
  interval_cases k
  · exact window80 x (by omega) (by omega) he
  · exact window81 x (by omega) (by omega) he
  · exact window82 x (by omega) (by omega) he
  · exact window83 x (by omega) (by omega) he
  · exact window84 x (by omega) (by omega) he
  · exact window85 x (by omega) (by omega) he
  · exact window86 x (by omega) (by omega) he
  · exact window87 x (by omega) (by omega) he
  · exact window88 x (by omega) (by omega) he
  · exact window89 x (by omega) (by omega) he
  · exact window90 x (by omega) (by omega) he
  · exact window91 x (by omega) (by omega) he
  · exact window92 x (by omega) (by omega) he
  · exact window93 x (by omega) (by omega) he
  · exact window94 x (by omega) (by omega) he
  · exact window95 x (by omega) (by omega) he
  · exact window96 x (by omega) (by omega) he
  · exact window97 x (by omega) (by omega) he
  · exact window98 x (by omega) (by omega) he
  · exact window99 x (by omega) (by omega) he

#print axioms chunk4_windows

end LeanLab.DtRS1998.Table2Band200
