/-
Table 2 row 200, banded list, coverage chunk 1, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 20 to 39 of the banded
list and their union, the even offsets 10000000 through 19999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 10000000 through 10499998. It proves primality
of small complements only. -/
theorem window20 : ∀ x : ℕ, 10000000 ≤ x → x ≤ 10499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 10000000) (x1 := 10499998) (lo := 10000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 10500000 through 10999998. It proves primality
of small complements only. -/
theorem window21 : ∀ x : ℕ, 10500000 ≤ x → x ≤ 10999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 10500000) (x1 := 10999998) (lo := 10500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 11000000 through 11499998. It proves primality
of small complements only. -/
theorem window22 : ∀ x : ℕ, 11000000 ≤ x → x ≤ 11499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 11000000) (x1 := 11499998) (lo := 11000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 11500000 through 11999998. It proves primality
of small complements only. -/
theorem window23 : ∀ x : ℕ, 11500000 ≤ x → x ≤ 11999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 11500000) (x1 := 11999998) (lo := 11500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 12000000 through 12499998. It proves primality
of small complements only. -/
theorem window24 : ∀ x : ℕ, 12000000 ≤ x → x ≤ 12499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 12000000) (x1 := 12499998) (lo := 12000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 12500000 through 12999998. It proves primality
of small complements only. -/
theorem window25 : ∀ x : ℕ, 12500000 ≤ x → x ≤ 12999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 12500000) (x1 := 12999998) (lo := 12500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 13000000 through 13499998. It proves primality
of small complements only. -/
theorem window26 : ∀ x : ℕ, 13000000 ≤ x → x ≤ 13499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 13000000) (x1 := 13499998) (lo := 13000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 13500000 through 13999998. It proves primality
of small complements only. -/
theorem window27 : ∀ x : ℕ, 13500000 ≤ x → x ≤ 13999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 13500000) (x1 := 13999998) (lo := 13500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 14000000 through 14499998. It proves primality
of small complements only. -/
theorem window28 : ∀ x : ℕ, 14000000 ≤ x → x ≤ 14499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 14000000) (x1 := 14499998) (lo := 14000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 14500000 through 14999998. It proves primality
of small complements only. -/
theorem window29 : ∀ x : ℕ, 14500000 ≤ x → x ≤ 14999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 14500000) (x1 := 14999998) (lo := 14500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 15000000 through 15499998. It proves primality
of small complements only. -/
theorem window30 : ∀ x : ℕ, 15000000 ≤ x → x ≤ 15499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 15000000) (x1 := 15499998) (lo := 15000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 15500000 through 15999998. It proves primality
of small complements only. -/
theorem window31 : ∀ x : ℕ, 15500000 ≤ x → x ≤ 15999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 15500000) (x1 := 15999998) (lo := 15500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 16000000 through 16499998. It proves primality
of small complements only. -/
theorem window32 : ∀ x : ℕ, 16000000 ≤ x → x ≤ 16499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 16000000) (x1 := 16499998) (lo := 16000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 16500000 through 16999998. It proves primality
of small complements only. -/
theorem window33 : ∀ x : ℕ, 16500000 ≤ x → x ≤ 16999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 16500000) (x1 := 16999998) (lo := 16500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 17000000 through 17499998. It proves primality
of small complements only. -/
theorem window34 : ∀ x : ℕ, 17000000 ≤ x → x ≤ 17499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 17000000) (x1 := 17499998) (lo := 17000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 17500000 through 17999998. It proves primality
of small complements only. -/
theorem window35 : ∀ x : ℕ, 17500000 ≤ x → x ≤ 17999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 17500000) (x1 := 17999998) (lo := 17500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 18000000 through 18499998. It proves primality
of small complements only. -/
theorem window36 : ∀ x : ℕ, 18000000 ≤ x → x ≤ 18499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 18000000) (x1 := 18499998) (lo := 18000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 18500000 through 18999998. It proves primality
of small complements only. -/
theorem window37 : ∀ x : ℕ, 18500000 ≤ x → x ≤ 18999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 18500000) (x1 := 18999998) (lo := 18500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 19000000 through 19499998. It proves primality
of small complements only. -/
theorem window38 : ∀ x : ℕ, 19000000 ≤ x → x ≤ 19499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 19000000) (x1 := 19499998) (lo := 19000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 19500000 through 19999998. It proves primality
of small complements only. -/
theorem window39 : ∀ x : ℕ, 19500000 ≤ x → x ≤ 19999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 19500000) (x1 := 19999998) (lo := 19500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 10000000 through 19999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk1_windows : ∀ x : ℕ, 10000000 ≤ x → x ≤ 19999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 20 ≤ k := by omega
  have h2 : k ≤ 39 := by omega
  interval_cases k
  · exact window20 x (by omega) (by omega) he
  · exact window21 x (by omega) (by omega) he
  · exact window22 x (by omega) (by omega) he
  · exact window23 x (by omega) (by omega) he
  · exact window24 x (by omega) (by omega) he
  · exact window25 x (by omega) (by omega) he
  · exact window26 x (by omega) (by omega) he
  · exact window27 x (by omega) (by omega) he
  · exact window28 x (by omega) (by omega) he
  · exact window29 x (by omega) (by omega) he
  · exact window30 x (by omega) (by omega) he
  · exact window31 x (by omega) (by omega) he
  · exact window32 x (by omega) (by omega) he
  · exact window33 x (by omega) (by omega) he
  · exact window34 x (by omega) (by omega) he
  · exact window35 x (by omega) (by omega) he
  · exact window36 x (by omega) (by omega) he
  · exact window37 x (by omega) (by omega) he
  · exact window38 x (by omega) (by omega) he
  · exact window39 x (by omega) (by omega) he

#print axioms chunk1_windows

end LeanLab.DtRS1998.Table2Band200
