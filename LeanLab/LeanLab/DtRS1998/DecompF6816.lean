/-
Decomposition for cover_chunk77 in FREE-nv-11 task6816.
P0037, Section 2 page 207 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- Kernel checked half-million window for the first leaf. -/
theorem leaf_chunk77_0_window1540 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 770499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 770000000) (x1 := 770499998) (lo := 770000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked half-million window for the first leaf. -/
theorem leaf_chunk77_0_window1541 : ∀ x : ℕ, 770500000 ≤ x → x ≤ 770999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 770500000) (x1 := 770999998) (lo := 770500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked half-million window for the first leaf. -/
theorem leaf_chunk77_0_window1542 : ∀ x : ℕ, 771000000 ≤ x → x ≤ 771499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 771000000) (x1 := 771499998) (lo := 771000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Kernel checked half-million window for the first leaf. -/
theorem leaf_chunk77_0_window1543 : ∀ x : ℕ, 771500000 ≤ x → x ≤ 771999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 771500000) (x1 := 771999998) (lo := 771500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_0 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 771999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1540 ≤ k := by omega
  have h2 : k ≤ 1543 := by omega
  interval_cases k
  · exact leaf_chunk77_0_window1540 x (by omega) (by omega) he
  · exact leaf_chunk77_0_window1541 x (by omega) (by omega) he
  · exact leaf_chunk77_0_window1542 x (by omega) (by omega) he
  · exact leaf_chunk77_0_window1543 x (by omega) (by omega) he

/-- Kernel checked half-million window for the second leaf. -/
theorem leaf_chunk77_1_window1544 : ∀ x : ℕ, 772000000 ≤ x → x ≤ 772499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 772000000) (x1 := 772499998) (lo := 772000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the second leaf. -/
theorem leaf_chunk77_1_window1545 : ∀ x : ℕ, 772500000 ≤ x → x ≤ 772999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 772500000) (x1 := 772999998) (lo := 772500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the second leaf. -/
theorem leaf_chunk77_1_window1546 : ∀ x : ℕ, 773000000 ≤ x → x ≤ 773499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 773000000) (x1 := 773499998) (lo := 773000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the second leaf. -/
theorem leaf_chunk77_1_window1547 : ∀ x : ℕ, 773500000 ≤ x → x ≤ 773999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 773500000) (x1 := 773999998) (lo := 773500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- LEAF: The second two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_1 : ∀ x : ℕ, 772000000 ≤ x → x ≤ 773999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1544 ≤ k := by omega
  have h2 : k ≤ 1547 := by omega
  interval_cases k
  · exact leaf_chunk77_1_window1544 x (by omega) (by omega) he
  · exact leaf_chunk77_1_window1545 x (by omega) (by omega) he
  · exact leaf_chunk77_1_window1546 x (by omega) (by omega) he
  · exact leaf_chunk77_1_window1547 x (by omega) (by omega) he

/-- Kernel checked half-million window for the third leaf. -/
theorem leaf_chunk77_2_window1548 : ∀ x : ℕ, 774000000 ≤ x → x ≤ 774499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 774000000) (x1 := 774499998) (lo := 774000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the third leaf. -/
theorem leaf_chunk77_2_window1549 : ∀ x : ℕ, 774500000 ≤ x → x ≤ 774999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 774500000) (x1 := 774999998) (lo := 774500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the third leaf. -/
theorem leaf_chunk77_2_window1550 : ∀ x : ℕ, 775000000 ≤ x → x ≤ 775499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 775000000) (x1 := 775499998) (lo := 775000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the third leaf. -/
theorem leaf_chunk77_2_window1551 : ∀ x : ℕ, 775500000 ≤ x → x ≤ 775999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 775500000) (x1 := 775999998) (lo := 775500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- LEAF: The third two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_2 : ∀ x : ℕ, 774000000 ≤ x → x ≤ 775999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1548 ≤ k := by omega
  have h2 : k ≤ 1551 := by omega
  interval_cases k
  · exact leaf_chunk77_2_window1548 x (by omega) (by omega) he
  · exact leaf_chunk77_2_window1549 x (by omega) (by omega) he
  · exact leaf_chunk77_2_window1550 x (by omega) (by omega) he
  · exact leaf_chunk77_2_window1551 x (by omega) (by omega) he

/-- Kernel checked half-million window for the fourth leaf. -/
theorem leaf_chunk77_3_window1552 : ∀ x : ℕ, 776000000 ≤ x → x ≤ 776499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 776000000) (x1 := 776499998) (lo := 776000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fourth leaf. -/
theorem leaf_chunk77_3_window1553 : ∀ x : ℕ, 776500000 ≤ x → x ≤ 776999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 776500000) (x1 := 776999998) (lo := 776500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fourth leaf. -/
theorem leaf_chunk77_3_window1554 : ∀ x : ℕ, 777000000 ≤ x → x ≤ 777499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 777000000) (x1 := 777499998) (lo := 777000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fourth leaf. -/
theorem leaf_chunk77_3_window1555 : ∀ x : ℕ, 777500000 ≤ x → x ≤ 777999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 777500000) (x1 := 777999998) (lo := 777500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- LEAF: The fourth two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_3 : ∀ x : ℕ, 776000000 ≤ x → x ≤ 777999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1552 ≤ k := by omega
  have h2 : k ≤ 1555 := by omega
  interval_cases k
  · exact leaf_chunk77_3_window1552 x (by omega) (by omega) he
  · exact leaf_chunk77_3_window1553 x (by omega) (by omega) he
  · exact leaf_chunk77_3_window1554 x (by omega) (by omega) he
  · exact leaf_chunk77_3_window1555 x (by omega) (by omega) he

/-- Kernel checked half-million window for the fifth leaf. -/
theorem leaf_chunk77_4_window1556 : ∀ x : ℕ, 778000000 ≤ x → x ≤ 778499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 778000000) (x1 := 778499998) (lo := 778000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fifth leaf. -/
theorem leaf_chunk77_4_window1557 : ∀ x : ℕ, 778500000 ≤ x → x ≤ 778999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 778500000) (x1 := 778999998) (lo := 778500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fifth leaf. -/
theorem leaf_chunk77_4_window1558 : ∀ x : ℕ, 779000000 ≤ x → x ≤ 779499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 779000000) (x1 := 779499998) (lo := 779000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- Kernel checked half-million window for the fifth leaf. -/
theorem leaf_chunk77_4_window1559 : ∀ x : ℕ, 779500000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 779500000) (x1 := 779999998) (lo := 779500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))
/-- LEAF: The fifth two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_4 : ∀ x : ℕ, 778000000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1556 ≤ k := by omega
  have h2 : k ≤ 1559 := by omega
  interval_cases k
  · exact leaf_chunk77_4_window1556 x (by omega) (by omega) he
  · exact leaf_chunk77_4_window1557 x (by omega) (by omega) he
  · exact leaf_chunk77_4_window1558 x (by omega) (by omega) he
  · exact leaf_chunk77_4_window1559 x (by omega) (by omega) he

/-- Assembly theorem for cover_chunk77. -/
theorem cover_chunk77_F6816 : ∀ x : ℕ, 770000000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : x ≤ 771999998 ∨
      (772000000 ≤ x ∧ x ≤ 773999998) ∨
      (774000000 ≤ x ∧ x ≤ 775999998) ∨
      (776000000 ≤ x ∧ x ≤ 777999998) ∨
      (778000000 ≤ x ∧ x ≤ 779999998) := by
    omega
  rcases hcases with hcase | hcase | hcase | hcase | hcase
  · exact leaf_chunk77_0 x hlo hcase he
  · exact leaf_chunk77_1 x hcase.1 hcase.2 he
  · exact leaf_chunk77_2 x hcase.1 hcase.2 he
  · exact leaf_chunk77_3 x hcase.1 hcase.2 he
  · exact leaf_chunk77_4 x hcase.1 hcase.2 he

#print axioms leaf_chunk77_0
#print axioms leaf_chunk77_1
#print axioms leaf_chunk77_2
#print axioms leaf_chunk77_3
#print axioms leaf_chunk77_4
#print axioms cover_chunk77_F6816

end LeanLab.DtRS1998.Table2Band200
