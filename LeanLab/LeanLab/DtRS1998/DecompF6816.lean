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

/-- LEAF: The second two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_1 : ∀ x : ℕ, 772000000 ≤ x → x ≤ 773999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The third two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_2 : ∀ x : ℕ, 774000000 ≤ x → x ≤ 775999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The fourth two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_3 : ∀ x : ℕ, 776000000 ≤ x → x ≤ 777999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF: The fifth two million even offsets have a prime small complement in the banded list. -/
theorem leaf_chunk77_4 : ∀ x : ℕ, 778000000 ≤ x → x ≤ 779999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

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

#print axioms cover_chunk77_F6816

end LeanLab.DtRS1998.Table2Band200
