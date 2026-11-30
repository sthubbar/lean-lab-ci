/-
Table 2 row 200, banded list, coverage chunk 12, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200. Kernel checked windows 240 to 259 of the banded
list and their union, the even offsets 120000000 through 129999998. No sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 120000000 through 120499998. It proves primality
of small complements only. -/
theorem window240 : ∀ x : ℕ, 120000000 ≤ x → x ≤ 120499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 120000000) (x1 := 120499998) (lo := 120000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 120500000 through 120999998. It proves primality
of small complements only. -/
theorem window241 : ∀ x : ℕ, 120500000 ≤ x → x ≤ 120999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 120500000) (x1 := 120999998) (lo := 120500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 121000000 through 121499998. It proves primality
of small complements only. -/
theorem window242 : ∀ x : ℕ, 121000000 ≤ x → x ≤ 121499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 121000000) (x1 := 121499998) (lo := 121000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 121500000 through 121999998. It proves primality
of small complements only. -/
theorem window243 : ∀ x : ℕ, 121500000 ≤ x → x ≤ 121999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 121500000) (x1 := 121999998) (lo := 121500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 122000000 through 122499998. It proves primality
of small complements only. -/
theorem window244 : ∀ x : ℕ, 122000000 ≤ x → x ≤ 122499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 122000000) (x1 := 122499998) (lo := 122000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 122500000 through 122999998. It proves primality
of small complements only. -/
theorem window245 : ∀ x : ℕ, 122500000 ≤ x → x ≤ 122999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 122500000) (x1 := 122999998) (lo := 122500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 123000000 through 123499998. It proves primality
of small complements only. -/
theorem window246 : ∀ x : ℕ, 123000000 ≤ x → x ≤ 123499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 123000000) (x1 := 123499998) (lo := 123000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 123500000 through 123999998. It proves primality
of small complements only. -/
theorem window247 : ∀ x : ℕ, 123500000 ≤ x → x ≤ 123999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 123500000) (x1 := 123999998) (lo := 123500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 124000000 through 124499998. It proves primality
of small complements only. -/
theorem window248 : ∀ x : ℕ, 124000000 ≤ x → x ≤ 124499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 124000000) (x1 := 124499998) (lo := 124000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 124500000 through 124999998. It proves primality
of small complements only. -/
theorem window249 : ∀ x : ℕ, 124500000 ≤ x → x ≤ 124999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 124500000) (x1 := 124999998) (lo := 124500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 125000000 through 125499998. It proves primality
of small complements only. -/
theorem window250 : ∀ x : ℕ, 125000000 ≤ x → x ≤ 125499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 125000000) (x1 := 125499998) (lo := 125000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 125500000 through 125999998. It proves primality
of small complements only. -/
theorem window251 : ∀ x : ℕ, 125500000 ≤ x → x ≤ 125999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 125500000) (x1 := 125999998) (lo := 125500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 126000000 through 126499998. It proves primality
of small complements only. -/
theorem window252 : ∀ x : ℕ, 126000000 ≤ x → x ≤ 126499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 126000000) (x1 := 126499998) (lo := 126000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 126500000 through 126999998. It proves primality
of small complements only. -/
theorem window253 : ∀ x : ℕ, 126500000 ≤ x → x ≤ 126999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 126500000) (x1 := 126999998) (lo := 126500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 127000000 through 127499998. It proves primality
of small complements only. -/
theorem window254 : ∀ x : ℕ, 127000000 ≤ x → x ≤ 127499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 127000000) (x1 := 127499998) (lo := 127000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 127500000 through 127999998. It proves primality
of small complements only. -/
theorem window255 : ∀ x : ℕ, 127500000 ≤ x → x ≤ 127999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 127500000) (x1 := 127999998) (lo := 127500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 128000000 through 128499998. It proves primality
of small complements only. -/
theorem window256 : ∀ x : ℕ, 128000000 ≤ x → x ≤ 128499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 128000000) (x1 := 128499998) (lo := 128000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 128500000 through 128999998. It proves primality
of small complements only. -/
theorem window257 : ∀ x : ℕ, 128500000 ≤ x → x ≤ 128999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 128500000) (x1 := 128999998) (lo := 128500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 129000000 through 129499998. It proves primality
of small complements only. -/
theorem window258 : ∀ x : ℕ, 129000000 ≤ x → x ≤ 129499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 129000000) (x1 := 129499998) (lo := 129000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 129500000 through 129999998. It proves primality
of small complements only. -/
theorem window259 : ∀ x : ℕ, 129500000 ≤ x → x ≤ 129999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 129500000) (x1 := 129999998) (lo := 129500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even
offset from 120000000 through 129999998 has a prime small complement in the banded list.
Union of the windows above. -/
theorem chunk12_windows : ∀ x : ℕ, 120000000 ≤ x → x ≤ 129999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 240 ≤ k := by omega
  have h2 : k ≤ 259 := by omega
  interval_cases k
  · exact window240 x (by omega) (by omega) he
  · exact window241 x (by omega) (by omega) he
  · exact window242 x (by omega) (by omega) he
  · exact window243 x (by omega) (by omega) he
  · exact window244 x (by omega) (by omega) he
  · exact window245 x (by omega) (by omega) he
  · exact window246 x (by omega) (by omega) he
  · exact window247 x (by omega) (by omega) he
  · exact window248 x (by omega) (by omega) he
  · exact window249 x (by omega) (by omega) he
  · exact window250 x (by omega) (by omega) he
  · exact window251 x (by omega) (by omega) he
  · exact window252 x (by omega) (by omega) he
  · exact window253 x (by omega) (by omega) he
  · exact window254 x (by omega) (by omega) he
  · exact window255 x (by omega) (by omega) he
  · exact window256 x (by omega) (by omega) he
  · exact window257 x (by omega) (by omega) he
  · exact window258 x (by omega) (by omega) he
  · exact window259 x (by omega) (by omega) he

#print axioms chunk12_windows

end LeanLab.DtRS1998.Table2Band200
