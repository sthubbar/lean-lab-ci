/-
Table 2 row 200, banded list, coverage chunk 11, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 220 to 239 of the banded
list and their union, the even offsets 110000000 through 119999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 110000000 through 110499998. It proves primality
of small complements only. -/
theorem window220 : ∀ x : ℕ, 110000000 ≤ x → x ≤ 110499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 110000000) (x1 := 110499998) (lo := 110000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 110500000 through 110999998. It proves primality
of small complements only. -/
theorem window221 : ∀ x : ℕ, 110500000 ≤ x → x ≤ 110999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 110500000) (x1 := 110999998) (lo := 110500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 111000000 through 111499998. It proves primality
of small complements only. -/
theorem window222 : ∀ x : ℕ, 111000000 ≤ x → x ≤ 111499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 111000000) (x1 := 111499998) (lo := 111000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 111500000 through 111999998. It proves primality
of small complements only. -/
theorem window223 : ∀ x : ℕ, 111500000 ≤ x → x ≤ 111999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 111500000) (x1 := 111999998) (lo := 111500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 112000000 through 112499998. It proves primality
of small complements only. -/
theorem window224 : ∀ x : ℕ, 112000000 ≤ x → x ≤ 112499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 112000000) (x1 := 112499998) (lo := 112000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 112500000 through 112999998. It proves primality
of small complements only. -/
theorem window225 : ∀ x : ℕ, 112500000 ≤ x → x ≤ 112999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 112500000) (x1 := 112999998) (lo := 112500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 113000000 through 113499998. It proves primality
of small complements only. -/
theorem window226 : ∀ x : ℕ, 113000000 ≤ x → x ≤ 113499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 113000000) (x1 := 113499998) (lo := 113000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 113500000 through 113999998. It proves primality
of small complements only. -/
theorem window227 : ∀ x : ℕ, 113500000 ≤ x → x ≤ 113999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 113500000) (x1 := 113999998) (lo := 113500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 114000000 through 114499998. It proves primality
of small complements only. -/
theorem window228 : ∀ x : ℕ, 114000000 ≤ x → x ≤ 114499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 114000000) (x1 := 114499998) (lo := 114000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 114500000 through 114999998. It proves primality
of small complements only. -/
theorem window229 : ∀ x : ℕ, 114500000 ≤ x → x ≤ 114999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 114500000) (x1 := 114999998) (lo := 114500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 115000000 through 115499998. It proves primality
of small complements only. -/
theorem window230 : ∀ x : ℕ, 115000000 ≤ x → x ≤ 115499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 115000000) (x1 := 115499998) (lo := 115000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 115500000 through 115999998. It proves primality
of small complements only. -/
theorem window231 : ∀ x : ℕ, 115500000 ≤ x → x ≤ 115999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 115500000) (x1 := 115999998) (lo := 115500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 116000000 through 116499998. It proves primality
of small complements only. -/
theorem window232 : ∀ x : ℕ, 116000000 ≤ x → x ≤ 116499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 116000000) (x1 := 116499998) (lo := 116000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 116500000 through 116999998. It proves primality
of small complements only. -/
theorem window233 : ∀ x : ℕ, 116500000 ≤ x → x ≤ 116999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 116500000) (x1 := 116999998) (lo := 116500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 117000000 through 117499998. It proves primality
of small complements only. -/
theorem window234 : ∀ x : ℕ, 117000000 ≤ x → x ≤ 117499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 117000000) (x1 := 117499998) (lo := 117000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 117500000 through 117999998. It proves primality
of small complements only. -/
theorem window235 : ∀ x : ℕ, 117500000 ≤ x → x ≤ 117999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 117500000) (x1 := 117999998) (lo := 117500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 118000000 through 118499998. It proves primality
of small complements only. -/
theorem window236 : ∀ x : ℕ, 118000000 ≤ x → x ≤ 118499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 118000000) (x1 := 118499998) (lo := 118000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 118500000 through 118999998. It proves primality
of small complements only. -/
theorem window237 : ∀ x : ℕ, 118500000 ≤ x → x ≤ 118999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 118500000) (x1 := 118999998) (lo := 118500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 119000000 through 119499998. It proves primality
of small complements only. -/
theorem window238 : ∀ x : ℕ, 119000000 ≤ x → x ≤ 119499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 119000000) (x1 := 119499998) (lo := 119000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 119500000 through 119999998. It proves primality
of small complements only. -/
theorem window239 : ∀ x : ℕ, 119500000 ≤ x → x ≤ 119999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 119500000) (x1 := 119999998) (lo := 119500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 110000000 through 119999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk11_windows : ∀ x : ℕ, 110000000 ≤ x → x ≤ 119999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 220 ≤ k := by omega
  have h2 : k ≤ 239 := by omega
  interval_cases k
  · exact window220 x (by omega) (by omega) he
  · exact window221 x (by omega) (by omega) he
  · exact window222 x (by omega) (by omega) he
  · exact window223 x (by omega) (by omega) he
  · exact window224 x (by omega) (by omega) he
  · exact window225 x (by omega) (by omega) he
  · exact window226 x (by omega) (by omega) he
  · exact window227 x (by omega) (by omega) he
  · exact window228 x (by omega) (by omega) he
  · exact window229 x (by omega) (by omega) he
  · exact window230 x (by omega) (by omega) he
  · exact window231 x (by omega) (by omega) he
  · exact window232 x (by omega) (by omega) he
  · exact window233 x (by omega) (by omega) he
  · exact window234 x (by omega) (by omega) he
  · exact window235 x (by omega) (by omega) he
  · exact window236 x (by omega) (by omega) he
  · exact window237 x (by omega) (by omega) he
  · exact window238 x (by omega) (by omega) he
  · exact window239 x (by omega) (by omega) he

#print axioms chunk11_windows

end LeanLab.DtRS1998.Table2Band200
