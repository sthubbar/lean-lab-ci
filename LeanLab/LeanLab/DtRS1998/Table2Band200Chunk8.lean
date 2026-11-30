/-
Table 2 row 200, banded list, coverage chunk 8, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 160 to 179 of the banded
list and their union, the even offsets 80000000 through 89999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 80000000 through 80499998. It proves primality
of small complements only. -/
theorem window160 : ∀ x : ℕ, 80000000 ≤ x → x ≤ 80499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 80000000) (x1 := 80499998) (lo := 80000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 80500000 through 80999998. It proves primality
of small complements only. -/
theorem window161 : ∀ x : ℕ, 80500000 ≤ x → x ≤ 80999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 80500000) (x1 := 80999998) (lo := 80500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 81000000 through 81499998. It proves primality
of small complements only. -/
theorem window162 : ∀ x : ℕ, 81000000 ≤ x → x ≤ 81499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 81000000) (x1 := 81499998) (lo := 81000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 81500000 through 81999998. It proves primality
of small complements only. -/
theorem window163 : ∀ x : ℕ, 81500000 ≤ x → x ≤ 81999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 81500000) (x1 := 81999998) (lo := 81500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 82000000 through 82499998. It proves primality
of small complements only. -/
theorem window164 : ∀ x : ℕ, 82000000 ≤ x → x ≤ 82499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 82000000) (x1 := 82499998) (lo := 82000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 82500000 through 82999998. It proves primality
of small complements only. -/
theorem window165 : ∀ x : ℕ, 82500000 ≤ x → x ≤ 82999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 82500000) (x1 := 82999998) (lo := 82500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 83000000 through 83499998. It proves primality
of small complements only. -/
theorem window166 : ∀ x : ℕ, 83000000 ≤ x → x ≤ 83499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 83000000) (x1 := 83499998) (lo := 83000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 83500000 through 83999998. It proves primality
of small complements only. -/
theorem window167 : ∀ x : ℕ, 83500000 ≤ x → x ≤ 83999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 83500000) (x1 := 83999998) (lo := 83500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 84000000 through 84499998. It proves primality
of small complements only. -/
theorem window168 : ∀ x : ℕ, 84000000 ≤ x → x ≤ 84499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 84000000) (x1 := 84499998) (lo := 84000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 84500000 through 84999998. It proves primality
of small complements only. -/
theorem window169 : ∀ x : ℕ, 84500000 ≤ x → x ≤ 84999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 84500000) (x1 := 84999998) (lo := 84500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 85000000 through 85499998. It proves primality
of small complements only. -/
theorem window170 : ∀ x : ℕ, 85000000 ≤ x → x ≤ 85499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 85000000) (x1 := 85499998) (lo := 85000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 85500000 through 85999998. It proves primality
of small complements only. -/
theorem window171 : ∀ x : ℕ, 85500000 ≤ x → x ≤ 85999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 85500000) (x1 := 85999998) (lo := 85500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 86000000 through 86499998. It proves primality
of small complements only. -/
theorem window172 : ∀ x : ℕ, 86000000 ≤ x → x ≤ 86499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 86000000) (x1 := 86499998) (lo := 86000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 86500000 through 86999998. It proves primality
of small complements only. -/
theorem window173 : ∀ x : ℕ, 86500000 ≤ x → x ≤ 86999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 86500000) (x1 := 86999998) (lo := 86500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 87000000 through 87499998. It proves primality
of small complements only. -/
theorem window174 : ∀ x : ℕ, 87000000 ≤ x → x ≤ 87499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 87000000) (x1 := 87499998) (lo := 87000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 87500000 through 87999998. It proves primality
of small complements only. -/
theorem window175 : ∀ x : ℕ, 87500000 ≤ x → x ≤ 87999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 87500000) (x1 := 87999998) (lo := 87500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 88000000 through 88499998. It proves primality
of small complements only. -/
theorem window176 : ∀ x : ℕ, 88000000 ≤ x → x ≤ 88499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 88000000) (x1 := 88499998) (lo := 88000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 88500000 through 88999998. It proves primality
of small complements only. -/
theorem window177 : ∀ x : ℕ, 88500000 ≤ x → x ≤ 88999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 88500000) (x1 := 88999998) (lo := 88500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 89000000 through 89499998. It proves primality
of small complements only. -/
theorem window178 : ∀ x : ℕ, 89000000 ≤ x → x ≤ 89499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 89000000) (x1 := 89499998) (lo := 89000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 89500000 through 89999998. It proves primality
of small complements only. -/
theorem window179 : ∀ x : ℕ, 89500000 ≤ x → x ≤ 89999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 89500000) (x1 := 89999998) (lo := 89500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 80000000 through 89999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk8_windows : ∀ x : ℕ, 80000000 ≤ x → x ≤ 89999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 160 ≤ k := by omega
  have h2 : k ≤ 179 := by omega
  interval_cases k
  · exact window160 x (by omega) (by omega) he
  · exact window161 x (by omega) (by omega) he
  · exact window162 x (by omega) (by omega) he
  · exact window163 x (by omega) (by omega) he
  · exact window164 x (by omega) (by omega) he
  · exact window165 x (by omega) (by omega) he
  · exact window166 x (by omega) (by omega) he
  · exact window167 x (by omega) (by omega) he
  · exact window168 x (by omega) (by omega) he
  · exact window169 x (by omega) (by omega) he
  · exact window170 x (by omega) (by omega) he
  · exact window171 x (by omega) (by omega) he
  · exact window172 x (by omega) (by omega) he
  · exact window173 x (by omega) (by omega) he
  · exact window174 x (by omega) (by omega) he
  · exact window175 x (by omega) (by omega) he
  · exact window176 x (by omega) (by omega) he
  · exact window177 x (by omega) (by omega) he
  · exact window178 x (by omega) (by omega) he
  · exact window179 x (by omega) (by omega) he

#print axioms chunk8_windows

end LeanLab.DtRS1998.Table2Band200
