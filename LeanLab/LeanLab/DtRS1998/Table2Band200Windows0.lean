/-
Table 2 row 200, banded list, pilot windows, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Section 5.2
page 212 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
The first 4 of the 2001 coverage windows of the banded list, kernel checked
with the shifted bitmap of Certificate294.offset_window. No sorry.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 0 through 499998. It proves primality
of small complements only. -/
theorem window0 : ∀ x : ℕ, 0 ≤ x → x ≤ 499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 0) (x1 := 499998) (lo := 189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 500000 through 999998. It proves primality
of small complements only. -/
theorem window1 : ∀ x : ℕ, 500000 ≤ x → x ≤ 999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 500000) (x1 := 999998) (lo := 500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 1000000 through 1499998. It proves primality
of small complements only. -/
theorem window2 : ∀ x : ℕ, 1000000 ≤ x → x ≤ 1499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 1000000) (x1 := 1499998) (lo := 1000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 1500000 through 1999998. It proves primality
of small complements only. -/
theorem window3 : ∀ x : ℕ, 1500000 ≤ x → x ≤ 1999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 1500000) (x1 := 1999998) (lo := 1500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

#print axioms window0
#print axioms window1
#print axioms window2
#print axioms window3

end LeanLab.DtRS1998.Table2Band200
