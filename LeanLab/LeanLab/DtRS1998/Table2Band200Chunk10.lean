/-
Table 2 row 200, banded list, coverage chunk 10, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 200 to 219 of the banded
list and their union, the even offsets 100000000 through 109999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 100000000 through 100499998. It proves primality
of small complements only. -/
theorem window200 : ∀ x : ℕ, 100000000 ≤ x → x ≤ 100499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 100000000) (x1 := 100499998) (lo := 100000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 100500000 through 100999998. It proves primality
of small complements only. -/
theorem window201 : ∀ x : ℕ, 100500000 ≤ x → x ≤ 100999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 100500000) (x1 := 100999998) (lo := 100500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 101000000 through 101499998. It proves primality
of small complements only. -/
theorem window202 : ∀ x : ℕ, 101000000 ≤ x → x ≤ 101499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 101000000) (x1 := 101499998) (lo := 101000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 101500000 through 101999998. It proves primality
of small complements only. -/
theorem window203 : ∀ x : ℕ, 101500000 ≤ x → x ≤ 101999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 101500000) (x1 := 101999998) (lo := 101500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 102000000 through 102499998. It proves primality
of small complements only. -/
theorem window204 : ∀ x : ℕ, 102000000 ≤ x → x ≤ 102499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 102000000) (x1 := 102499998) (lo := 102000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 102500000 through 102999998. It proves primality
of small complements only. -/
theorem window205 : ∀ x : ℕ, 102500000 ≤ x → x ≤ 102999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 102500000) (x1 := 102999998) (lo := 102500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 103000000 through 103499998. It proves primality
of small complements only. -/
theorem window206 : ∀ x : ℕ, 103000000 ≤ x → x ≤ 103499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 103000000) (x1 := 103499998) (lo := 103000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 103500000 through 103999998. It proves primality
of small complements only. -/
theorem window207 : ∀ x : ℕ, 103500000 ≤ x → x ≤ 103999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 103500000) (x1 := 103999998) (lo := 103500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 104000000 through 104499998. It proves primality
of small complements only. -/
theorem window208 : ∀ x : ℕ, 104000000 ≤ x → x ≤ 104499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 104000000) (x1 := 104499998) (lo := 104000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 104500000 through 104999998. It proves primality
of small complements only. -/
theorem window209 : ∀ x : ℕ, 104500000 ≤ x → x ≤ 104999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 104500000) (x1 := 104999998) (lo := 104500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 105000000 through 105499998. It proves primality
of small complements only. -/
theorem window210 : ∀ x : ℕ, 105000000 ≤ x → x ≤ 105499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 105000000) (x1 := 105499998) (lo := 105000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 105500000 through 105999998. It proves primality
of small complements only. -/
theorem window211 : ∀ x : ℕ, 105500000 ≤ x → x ≤ 105999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 105500000) (x1 := 105999998) (lo := 105500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 106000000 through 106499998. It proves primality
of small complements only. -/
theorem window212 : ∀ x : ℕ, 106000000 ≤ x → x ≤ 106499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 106000000) (x1 := 106499998) (lo := 106000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 106500000 through 106999998. It proves primality
of small complements only. -/
theorem window213 : ∀ x : ℕ, 106500000 ≤ x → x ≤ 106999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 106500000) (x1 := 106999998) (lo := 106500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 107000000 through 107499998. It proves primality
of small complements only. -/
theorem window214 : ∀ x : ℕ, 107000000 ≤ x → x ≤ 107499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 107000000) (x1 := 107499998) (lo := 107000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 107500000 through 107999998. It proves primality
of small complements only. -/
theorem window215 : ∀ x : ℕ, 107500000 ≤ x → x ≤ 107999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 107500000) (x1 := 107999998) (lo := 107500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 108000000 through 108499998. It proves primality
of small complements only. -/
theorem window216 : ∀ x : ℕ, 108000000 ≤ x → x ≤ 108499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 108000000) (x1 := 108499998) (lo := 108000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 108500000 through 108999998. It proves primality
of small complements only. -/
theorem window217 : ∀ x : ℕ, 108500000 ≤ x → x ≤ 108999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 108500000) (x1 := 108999998) (lo := 108500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 109000000 through 109499998. It proves primality
of small complements only. -/
theorem window218 : ∀ x : ℕ, 109000000 ≤ x → x ≤ 109499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 109000000) (x1 := 109499998) (lo := 109000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 109500000 through 109999998. It proves primality
of small complements only. -/
theorem window219 : ∀ x : ℕ, 109500000 ≤ x → x ≤ 109999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 109500000) (x1 := 109999998) (lo := 109500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 100000000 through 109999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk10_windows : ∀ x : ℕ, 100000000 ≤ x → x ≤ 109999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 200 ≤ k := by omega
  have h2 : k ≤ 219 := by omega
  interval_cases k
  · exact window200 x (by omega) (by omega) he
  · exact window201 x (by omega) (by omega) he
  · exact window202 x (by omega) (by omega) he
  · exact window203 x (by omega) (by omega) he
  · exact window204 x (by omega) (by omega) he
  · exact window205 x (by omega) (by omega) he
  · exact window206 x (by omega) (by omega) he
  · exact window207 x (by omega) (by omega) he
  · exact window208 x (by omega) (by omega) he
  · exact window209 x (by omega) (by omega) he
  · exact window210 x (by omega) (by omega) he
  · exact window211 x (by omega) (by omega) he
  · exact window212 x (by omega) (by omega) he
  · exact window213 x (by omega) (by omega) he
  · exact window214 x (by omega) (by omega) he
  · exact window215 x (by omega) (by omega) he
  · exact window216 x (by omega) (by omega) he
  · exact window217 x (by omega) (by omega) he
  · exact window218 x (by omega) (by omega) he
  · exact window219 x (by omega) (by omega) he

#print axioms chunk10_windows

end LeanLab.DtRS1998.Table2Band200
