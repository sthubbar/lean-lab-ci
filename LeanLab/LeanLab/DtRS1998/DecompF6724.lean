/-
Split of cover_chunk26 for the banded list of Table 2 row 200.
The range from 260000000 through 269999998 is cut into four consecutive
blocks. Each block is checked by five shifted bitmap windows. The assembly
uses the four block lemmas and has no sorry.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF The first quarter of the range has a prime small complement. Every even x from 260000000 through 262499998 has an offset d from the banded list such that x plus d is prime. -/
theorem leaf_cover_chunk26_first :
    ∀ x : ℕ, 260000000 ≤ x → x ≤ 262499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 520 ≤ k := by omega
  have h2 : k ≤ 524 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 260000000) (x1 := 260499998) (lo := 260000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 260500000) (x1 := 260999998) (lo := 260500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 261000000) (x1 := 261499998) (lo := 261000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 261500000) (x1 := 261999998) (lo := 261500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 262000000) (x1 := 262499998) (lo := 262000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF The second quarter of the range has a prime small complement. Every even x from 262500000 through 264999998 has an offset d from the banded list such that x plus d is prime. -/
theorem leaf_cover_chunk26_second :
    ∀ x : ℕ, 262500000 ≤ x → x ≤ 264999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 525 ≤ k := by omega
  have h2 : k ≤ 529 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 262500000) (x1 := 262999998) (lo := 262500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 263000000) (x1 := 263499998) (lo := 263000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 263500000) (x1 := 263999998) (lo := 263500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 264000000) (x1 := 264499998) (lo := 264000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 264500000) (x1 := 264999998) (lo := 264500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF The third quarter of the range has a prime small complement. Every even x from 265000000 through 267499998 has an offset d from the banded list such that x plus d is prime. -/
theorem leaf_cover_chunk26_third :
    ∀ x : ℕ, 265000000 ≤ x → x ≤ 267499998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 530 ≤ k := by omega
  have h2 : k ≤ 534 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 265000000) (x1 := 265499998) (lo := 265000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 265500000) (x1 := 265999998) (lo := 265500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 266000000) (x1 := 266499998) (lo := 266000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 266500000) (x1 := 266999998) (lo := 266500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 267000000) (x1 := 267499998) (lo := 267000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF The fourth quarter of the range has a prime small complement. Every even x from 267500000 through 269999998 has an offset d from the banded list such that x plus d is prime. -/
theorem leaf_cover_chunk26_fourth :
    ∀ x : ℕ, 267500000 ≤ x → x ≤ 269999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 535 ≤ k := by omega
  have h2 : k ≤ 539 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 267500000) (x1 := 267999998) (lo := 267500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 268000000) (x1 := 268499998) (lo := 268000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 268500000) (x1 := 268999998) (lo := 268500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 269000000) (x1 := 269499998) (lo := 269000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 269500000) (x1 := 269999998) (lo := 269500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly of the four quarter lemmas. A division by 2500000 places every x in exactly one quarter of the target interval. -/
theorem cover_chunk26_F6724 : ∀ x : ℕ, 260000000 ≤ x → x ≤ 269999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 2500000 = k
  have h1 : 104 ≤ k := by omega
  have h2 : k ≤ 107 := by omega
  interval_cases k
  · exact leaf_cover_chunk26_first x (by omega) (by omega) he
  · exact leaf_cover_chunk26_second x (by omega) (by omega) he
  · exact leaf_cover_chunk26_third x (by omega) (by omega) he
  · exact leaf_cover_chunk26_fourth x (by omega) (by omega) he

#print axioms leaf_cover_chunk26_first
#print axioms leaf_cover_chunk26_second
#print axioms leaf_cover_chunk26_third
#print axioms leaf_cover_chunk26_fourth
#print axioms cover_chunk26_F6724

end LeanLab.DtRS1998.Table2Band200
