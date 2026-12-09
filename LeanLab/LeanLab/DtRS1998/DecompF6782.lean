/-
SPLIT of `cover_chunk57` from `Table2Band200Leaves.lean` for FREE-nv-10 task6782.
The argument is the finite shifted-sieve check for Table 2 row 200.  Two
half-domain coverage estimates replace the single full-domain estimate.
AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 570000000 through 570499998. It proves primality
of small complements only. -/
private theorem window1140 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 570499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 570000000) (x1 := 570499998) (lo := 570000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 570500000 through 570999998. It proves primality
of small complements only. -/
private theorem window1141 : ∀ x : ℕ, 570500000 ≤ x → x ≤ 570999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 570500000) (x1 := 570999998) (lo := 570500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 571000000 through 571499998. It proves primality
of small complements only. -/
private theorem window1142 : ∀ x : ℕ, 571000000 ≤ x → x ≤ 571499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 571000000) (x1 := 571499998) (lo := 571000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 571500000 through 571999998. It proves primality
of small complements only. -/
private theorem window1143 : ∀ x : ℕ, 571500000 ≤ x → x ≤ 571999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 571500000) (x1 := 571999998) (lo := 571500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 572000000 through 572499998. It proves primality
of small complements only. -/
private theorem window1144 : ∀ x : ℕ, 572000000 ≤ x → x ≤ 572499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 572000000) (x1 := 572499998) (lo := 572000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 572500000 through 572999998. It proves primality
of small complements only. -/
private theorem window1145 : ∀ x : ℕ, 572500000 ≤ x → x ≤ 572999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 572500000) (x1 := 572999998) (lo := 572500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 573000000 through 573499998. It proves primality
of small complements only. -/
private theorem window1146 : ∀ x : ℕ, 573000000 ≤ x → x ≤ 573499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 573000000) (x1 := 573499998) (lo := 573000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 573500000 through 573999998. It proves primality
of small complements only. -/
private theorem window1147 : ∀ x : ℕ, 573500000 ≤ x → x ≤ 573999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 573500000) (x1 := 573999998) (lo := 573500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 574000000 through 574499998. It proves primality
of small complements only. -/
private theorem window1148 : ∀ x : ℕ, 574000000 ≤ x → x ≤ 574499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 574000000) (x1 := 574499998) (lo := 574000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 574500000 through 574999998. It proves primality
of small complements only. -/
private theorem window1149 : ∀ x : ℕ, 574500000 ≤ x → x ≤ 574999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 574500000) (x1 := 574999998) (lo := 574500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 575000000 through 575499998. It proves primality
of small complements only. -/
private theorem window1150 : ∀ x : ℕ, 575000000 ≤ x → x ≤ 575499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 575000000) (x1 := 575499998) (lo := 575000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 575500000 through 575999998. It proves primality
of small complements only. -/
private theorem window1151 : ∀ x : ℕ, 575500000 ≤ x → x ≤ 575999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 575500000) (x1 := 575999998) (lo := 575500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 576000000 through 576499998. It proves primality
of small complements only. -/
private theorem window1152 : ∀ x : ℕ, 576000000 ≤ x → x ≤ 576499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 576000000) (x1 := 576499998) (lo := 576000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 576500000 through 576999998. It proves primality
of small complements only. -/
private theorem window1153 : ∀ x : ℕ, 576500000 ≤ x → x ≤ 576999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 576500000) (x1 := 576999998) (lo := 576500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 577000000 through 577499998. It proves primality
of small complements only. -/
private theorem window1154 : ∀ x : ℕ, 577000000 ≤ x → x ≤ 577499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 577000000) (x1 := 577499998) (lo := 577000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 577500000 through 577999998. It proves primality
of small complements only. -/
private theorem window1155 : ∀ x : ℕ, 577500000 ≤ x → x ≤ 577999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 577500000) (x1 := 577999998) (lo := 577500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 578000000 through 578499998. It proves primality
of small complements only. -/
private theorem window1156 : ∀ x : ℕ, 578000000 ≤ x → x ≤ 578499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 578000000) (x1 := 578499998) (lo := 578000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 578500000 through 578999998. It proves primality
of small complements only. -/
private theorem window1157 : ∀ x : ℕ, 578500000 ≤ x → x ≤ 578999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 578500000) (x1 := 578999998) (lo := 578500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 579000000 through 579499998. It proves primality
of small complements only. -/
private theorem window1158 : ∀ x : ℕ, 579000000 ≤ x → x ≤ 579499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 579000000) (x1 := 579499998) (lo := 579000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 579500000 through 579999998. It proves primality
of small complements only. -/
private theorem window1159 : ∀ x : ℕ, 579500000 ≤ x → x ≤ 579999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 579500000) (x1 := 579999998) (lo := 579500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: First half of chunk 57.  Every even integer from 570000000 up to
but excluding 575000000 has a prime small complement in the banded list.
This finite coverage estimate uses only half of the original domain. -/
theorem leaf_chunk57_first_half : ∀ x : ℕ, 570000000 ≤ x → x < 575000000 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1140 ≤ k := by omega
  have h2 : k ≤ 1149 := by omega
  interval_cases k
  · exact window1140 x (by omega) (by omega) he
  · exact window1141 x (by omega) (by omega) he
  · exact window1142 x (by omega) (by omega) he
  · exact window1143 x (by omega) (by omega) he
  · exact window1144 x (by omega) (by omega) he
  · exact window1145 x (by omega) (by omega) he
  · exact window1146 x (by omega) (by omega) he
  · exact window1147 x (by omega) (by omega) he
  · exact window1148 x (by omega) (by omega) he
  · exact window1149 x (by omega) (by omega) he

/-- The lower endpoint satisfies the first-half hypotheses. -/
example : 570000000 ≤ 570000000 ∧ 570000000 < 575000000 ∧ 2 ∣ 570000000 := by
  norm_num

/-- LEAF: Second half of chunk 57.  Every even integer from 575000000 through
579999998 has a prime small complement in the banded list.  This finite
coverage estimate uses only half of the original domain. -/
theorem leaf_chunk57_second_half : ∀ x : ℕ, 575000000 ≤ x → x ≤ 579999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1150 ≤ k := by omega
  have h2 : k ≤ 1159 := by omega
  interval_cases k
  · exact window1150 x (by omega) (by omega) he
  · exact window1151 x (by omega) (by omega) he
  · exact window1152 x (by omega) (by omega) he
  · exact window1153 x (by omega) (by omega) he
  · exact window1154 x (by omega) (by omega) he
  · exact window1155 x (by omega) (by omega) he
  · exact window1156 x (by omega) (by omega) he
  · exact window1157 x (by omega) (by omega) he
  · exact window1158 x (by omega) (by omega) he
  · exact window1159 x (by omega) (by omega) he

/-- The lower endpoint satisfies the second-half hypotheses. -/
example : 575000000 ≤ 575000000 ∧ 575000000 ≤ 579999998 ∧ 2 ∣ 575000000 := by
  norm_num

/-- Assembly of the split.  A midpoint case split selects the corresponding
half-domain leaf.  No sorry appears in this assembly. -/
theorem cover_chunk57_F6782 : ∀ x : ℕ, 570000000 ≤ x → x ≤ 579999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h : x < 575000000
  · exact leaf_chunk57_first_half x hx0 h he
  · exact leaf_chunk57_second_half x (by omega) hx1 he

#print axioms cover_chunk57_F6782

end LeanLab.DtRS1998.Table2Band200
