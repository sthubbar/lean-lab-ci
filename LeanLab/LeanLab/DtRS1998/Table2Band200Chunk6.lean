/-
Table 2 row 200, banded list, coverage chunk 6, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 120 to 139 of the banded
list and their union, the even offsets 60000000 through 69999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 60000000 through 60499998. It proves primality
of small complements only. -/
theorem window120 : ∀ x : ℕ, 60000000 ≤ x → x ≤ 60499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 60000000) (x1 := 60499998) (lo := 60000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 60500000 through 60999998. It proves primality
of small complements only. -/
theorem window121 : ∀ x : ℕ, 60500000 ≤ x → x ≤ 60999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 60500000) (x1 := 60999998) (lo := 60500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 61000000 through 61499998. It proves primality
of small complements only. -/
theorem window122 : ∀ x : ℕ, 61000000 ≤ x → x ≤ 61499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 61000000) (x1 := 61499998) (lo := 61000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 61500000 through 61999998. It proves primality
of small complements only. -/
theorem window123 : ∀ x : ℕ, 61500000 ≤ x → x ≤ 61999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 61500000) (x1 := 61999998) (lo := 61500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 62000000 through 62499998. It proves primality
of small complements only. -/
theorem window124 : ∀ x : ℕ, 62000000 ≤ x → x ≤ 62499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 62000000) (x1 := 62499998) (lo := 62000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 62500000 through 62999998. It proves primality
of small complements only. -/
theorem window125 : ∀ x : ℕ, 62500000 ≤ x → x ≤ 62999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 62500000) (x1 := 62999998) (lo := 62500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 63000000 through 63499998. It proves primality
of small complements only. -/
theorem window126 : ∀ x : ℕ, 63000000 ≤ x → x ≤ 63499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 63000000) (x1 := 63499998) (lo := 63000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 63500000 through 63999998. It proves primality
of small complements only. -/
theorem window127 : ∀ x : ℕ, 63500000 ≤ x → x ≤ 63999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 63500000) (x1 := 63999998) (lo := 63500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 64000000 through 64499998. It proves primality
of small complements only. -/
theorem window128 : ∀ x : ℕ, 64000000 ≤ x → x ≤ 64499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 64000000) (x1 := 64499998) (lo := 64000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 64500000 through 64999998. It proves primality
of small complements only. -/
theorem window129 : ∀ x : ℕ, 64500000 ≤ x → x ≤ 64999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 64500000) (x1 := 64999998) (lo := 64500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 65000000 through 65499998. It proves primality
of small complements only. -/
theorem window130 : ∀ x : ℕ, 65000000 ≤ x → x ≤ 65499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 65000000) (x1 := 65499998) (lo := 65000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 65500000 through 65999998. It proves primality
of small complements only. -/
theorem window131 : ∀ x : ℕ, 65500000 ≤ x → x ≤ 65999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 65500000) (x1 := 65999998) (lo := 65500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 66000000 through 66499998. It proves primality
of small complements only. -/
theorem window132 : ∀ x : ℕ, 66000000 ≤ x → x ≤ 66499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 66000000) (x1 := 66499998) (lo := 66000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 66500000 through 66999998. It proves primality
of small complements only. -/
theorem window133 : ∀ x : ℕ, 66500000 ≤ x → x ≤ 66999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 66500000) (x1 := 66999998) (lo := 66500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 67000000 through 67499998. It proves primality
of small complements only. -/
theorem window134 : ∀ x : ℕ, 67000000 ≤ x → x ≤ 67499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 67000000) (x1 := 67499998) (lo := 67000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 67500000 through 67999998. It proves primality
of small complements only. -/
theorem window135 : ∀ x : ℕ, 67500000 ≤ x → x ≤ 67999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 67500000) (x1 := 67999998) (lo := 67500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 68000000 through 68499998. It proves primality
of small complements only. -/
theorem window136 : ∀ x : ℕ, 68000000 ≤ x → x ≤ 68499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 68000000) (x1 := 68499998) (lo := 68000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 68500000 through 68999998. It proves primality
of small complements only. -/
theorem window137 : ∀ x : ℕ, 68500000 ≤ x → x ≤ 68999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 68500000) (x1 := 68999998) (lo := 68500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 69000000 through 69499998. It proves primality
of small complements only. -/
theorem window138 : ∀ x : ℕ, 69000000 ≤ x → x ≤ 69499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 69000000) (x1 := 69499998) (lo := 69000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 69500000 through 69999998. It proves primality
of small complements only. -/
theorem window139 : ∀ x : ℕ, 69500000 ≤ x → x ≤ 69999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 69500000) (x1 := 69999998) (lo := 69500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 60000000 through 69999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk6_windows : ∀ x : ℕ, 60000000 ≤ x → x ≤ 69999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 120 ≤ k := by omega
  have h2 : k ≤ 139 := by omega
  interval_cases k
  · exact window120 x (by omega) (by omega) he
  · exact window121 x (by omega) (by omega) he
  · exact window122 x (by omega) (by omega) he
  · exact window123 x (by omega) (by omega) he
  · exact window124 x (by omega) (by omega) he
  · exact window125 x (by omega) (by omega) he
  · exact window126 x (by omega) (by omega) he
  · exact window127 x (by omega) (by omega) he
  · exact window128 x (by omega) (by omega) he
  · exact window129 x (by omega) (by omega) he
  · exact window130 x (by omega) (by omega) he
  · exact window131 x (by omega) (by omega) he
  · exact window132 x (by omega) (by omega) he
  · exact window133 x (by omega) (by omega) he
  · exact window134 x (by omega) (by omega) he
  · exact window135 x (by omega) (by omega) he
  · exact window136 x (by omega) (by omega) he
  · exact window137 x (by omega) (by omega) he
  · exact window138 x (by omega) (by omega) he
  · exact window139 x (by omega) (by omega) he

#print axioms chunk6_windows

end LeanLab.DtRS1998.Table2Band200
