/-
Table 2 row 200, banded list, coverage chunk 9, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 180 to 199 of the banded
list and their union, the even offsets 90000000 through 99999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 90000000 through 90499998. It proves primality
of small complements only. -/
theorem window180 : ∀ x : ℕ, 90000000 ≤ x → x ≤ 90499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 90000000) (x1 := 90499998) (lo := 90000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 90500000 through 90999998. It proves primality
of small complements only. -/
theorem window181 : ∀ x : ℕ, 90500000 ≤ x → x ≤ 90999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 90500000) (x1 := 90999998) (lo := 90500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 91000000 through 91499998. It proves primality
of small complements only. -/
theorem window182 : ∀ x : ℕ, 91000000 ≤ x → x ≤ 91499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 91000000) (x1 := 91499998) (lo := 91000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 91500000 through 91999998. It proves primality
of small complements only. -/
theorem window183 : ∀ x : ℕ, 91500000 ≤ x → x ≤ 91999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 91500000) (x1 := 91999998) (lo := 91500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 92000000 through 92499998. It proves primality
of small complements only. -/
theorem window184 : ∀ x : ℕ, 92000000 ≤ x → x ≤ 92499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 92000000) (x1 := 92499998) (lo := 92000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 92500000 through 92999998. It proves primality
of small complements only. -/
theorem window185 : ∀ x : ℕ, 92500000 ≤ x → x ≤ 92999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 92500000) (x1 := 92999998) (lo := 92500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 93000000 through 93499998. It proves primality
of small complements only. -/
theorem window186 : ∀ x : ℕ, 93000000 ≤ x → x ≤ 93499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 93000000) (x1 := 93499998) (lo := 93000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 93500000 through 93999998. It proves primality
of small complements only. -/
theorem window187 : ∀ x : ℕ, 93500000 ≤ x → x ≤ 93999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 93500000) (x1 := 93999998) (lo := 93500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 94000000 through 94499998. It proves primality
of small complements only. -/
theorem window188 : ∀ x : ℕ, 94000000 ≤ x → x ≤ 94499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 94000000) (x1 := 94499998) (lo := 94000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 94500000 through 94999998. It proves primality
of small complements only. -/
theorem window189 : ∀ x : ℕ, 94500000 ≤ x → x ≤ 94999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 94500000) (x1 := 94999998) (lo := 94500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 95000000 through 95499998. It proves primality
of small complements only. -/
theorem window190 : ∀ x : ℕ, 95000000 ≤ x → x ≤ 95499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 95000000) (x1 := 95499998) (lo := 95000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 95500000 through 95999998. It proves primality
of small complements only. -/
theorem window191 : ∀ x : ℕ, 95500000 ≤ x → x ≤ 95999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 95500000) (x1 := 95999998) (lo := 95500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 96000000 through 96499998. It proves primality
of small complements only. -/
theorem window192 : ∀ x : ℕ, 96000000 ≤ x → x ≤ 96499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 96000000) (x1 := 96499998) (lo := 96000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 96500000 through 96999998. It proves primality
of small complements only. -/
theorem window193 : ∀ x : ℕ, 96500000 ≤ x → x ≤ 96999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 96500000) (x1 := 96999998) (lo := 96500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 97000000 through 97499998. It proves primality
of small complements only. -/
theorem window194 : ∀ x : ℕ, 97000000 ≤ x → x ≤ 97499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 97000000) (x1 := 97499998) (lo := 97000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 97500000 through 97999998. It proves primality
of small complements only. -/
theorem window195 : ∀ x : ℕ, 97500000 ≤ x → x ≤ 97999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 97500000) (x1 := 97999998) (lo := 97500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 98000000 through 98499998. It proves primality
of small complements only. -/
theorem window196 : ∀ x : ℕ, 98000000 ≤ x → x ≤ 98499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 98000000) (x1 := 98499998) (lo := 98000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 98500000 through 98999998. It proves primality
of small complements only. -/
theorem window197 : ∀ x : ℕ, 98500000 ≤ x → x ≤ 98999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 98500000) (x1 := 98999998) (lo := 98500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 99000000 through 99499998. It proves primality
of small complements only. -/
theorem window198 : ∀ x : ℕ, 99000000 ≤ x → x ≤ 99499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 99000000) (x1 := 99499998) (lo := 99000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 99500000 through 99999998. It proves primality
of small complements only. -/
theorem window199 : ∀ x : ℕ, 99500000 ≤ x → x ≤ 99999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 99500000) (x1 := 99999998) (lo := 99500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 90000000 through 99999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk9_windows : ∀ x : ℕ, 90000000 ≤ x → x ≤ 99999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 180 ≤ k := by omega
  have h2 : k ≤ 199 := by omega
  interval_cases k
  · exact window180 x (by omega) (by omega) he
  · exact window181 x (by omega) (by omega) he
  · exact window182 x (by omega) (by omega) he
  · exact window183 x (by omega) (by omega) he
  · exact window184 x (by omega) (by omega) he
  · exact window185 x (by omega) (by omega) he
  · exact window186 x (by omega) (by omega) he
  · exact window187 x (by omega) (by omega) he
  · exact window188 x (by omega) (by omega) he
  · exact window189 x (by omega) (by omega) he
  · exact window190 x (by omega) (by omega) he
  · exact window191 x (by omega) (by omega) he
  · exact window192 x (by omega) (by omega) he
  · exact window193 x (by omega) (by omega) he
  · exact window194 x (by omega) (by omega) he
  · exact window195 x (by omega) (by omega) he
  · exact window196 x (by omega) (by omega) he
  · exact window197 x (by omega) (by omega) he
  · exact window198 x (by omega) (by omega) he
  · exact window199 x (by omega) (by omega) he

#print axioms chunk9_windows

end LeanLab.DtRS1998.Table2Band200
