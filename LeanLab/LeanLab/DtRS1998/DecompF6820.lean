/-
Decomposition of `cover_chunk81` from `Table2Band200Leaves.lean` into four
consecutive coverage leaves for FREE-nv-7 task6820.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the kernel
checked window of the even offsets `x0` through `x0 + 499998`. It proves primality
of small complements only. -/

private theorem window1620 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 810499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 810000000) (x1 := 810499998) (lo := 810000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1621 : ∀ x : ℕ, 810500000 ≤ x → x ≤ 810999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 810500000) (x1 := 810999998) (lo := 810500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1622 : ∀ x : ℕ, 811000000 ≤ x → x ≤ 811499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 811000000) (x1 := 811499998) (lo := 811000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1623 : ∀ x : ℕ, 811500000 ≤ x → x ≤ 811999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 811500000) (x1 := 811999998) (lo := 811500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1624 : ∀ x : ℕ, 812000000 ≤ x → x ≤ 812499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 812000000) (x1 := 812499998) (lo := 812000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1625 : ∀ x : ℕ, 812500000 ≤ x → x ≤ 812999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 812500000) (x1 := 812999998) (lo := 812500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1626 : ∀ x : ℕ, 813000000 ≤ x → x ≤ 813499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 813000000) (x1 := 813499998) (lo := 813000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1627 : ∀ x : ℕ, 813500000 ≤ x → x ≤ 813999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 813500000) (x1 := 813999998) (lo := 813500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1628 : ∀ x : ℕ, 814000000 ≤ x → x ≤ 814499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 814000000) (x1 := 814499998) (lo := 814000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1629 : ∀ x : ℕ, 814500000 ≤ x → x ≤ 814999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 814500000) (x1 := 814999998) (lo := 814500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1630 : ∀ x : ℕ, 815000000 ≤ x → x ≤ 815499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 815000000) (x1 := 815499998) (lo := 815000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1631 : ∀ x : ℕ, 815500000 ≤ x → x ≤ 815999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 815500000) (x1 := 815999998) (lo := 815500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1632 : ∀ x : ℕ, 816000000 ≤ x → x ≤ 816499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 816000000) (x1 := 816499998) (lo := 816000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1633 : ∀ x : ℕ, 816500000 ≤ x → x ≤ 816999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 816500000) (x1 := 816999998) (lo := 816500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1634 : ∀ x : ℕ, 817000000 ≤ x → x ≤ 817499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 817000000) (x1 := 817499998) (lo := 817000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1635 : ∀ x : ℕ, 817500000 ≤ x → x ≤ 817999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 817500000) (x1 := 817999998) (lo := 817500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1636 : ∀ x : ℕ, 818000000 ≤ x → x ≤ 818499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 818000000) (x1 := 818499998) (lo := 818000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1637 : ∀ x : ℕ, 818500000 ≤ x → x ≤ 818999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 818500000) (x1 := 818999998) (lo := 818500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1638 : ∀ x : ℕ, 819000000 ≤ x → x ≤ 819499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 819000000) (x1 := 819499998) (lo := 819000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

private theorem window1639 : ∀ x : ℕ, 819500000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 819500000) (x1 := 819999998) (lo := 819500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_first_fifth : ∀ x : ℕ, 810000000 ≤ x → x ≤ 812499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1620 ≤ k := by omega
  have h2 : k ≤ 1624 := by omega
  interval_cases k
  · exact window1620 x (by omega) (by omega) he
  · exact window1621 x (by omega) (by omega) he
  · exact window1622 x (by omega) (by omega) he
  · exact window1623 x (by omega) (by omega) he
  · exact window1624 x (by omega) (by omega) he

/-- LEAF: The second fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_second_fifth : ∀ x : ℕ, 812500000 ≤ x → x ≤ 814999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1625 ≤ k := by omega
  have h2 : k ≤ 1629 := by omega
  interval_cases k
  · exact window1625 x (by omega) (by omega) he
  · exact window1626 x (by omega) (by omega) he
  · exact window1627 x (by omega) (by omega) he
  · exact window1628 x (by omega) (by omega) he
  · exact window1629 x (by omega) (by omega) he

/-- LEAF: The third fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_third_fifth : ∀ x : ℕ, 815000000 ≤ x → x ≤ 817499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1630 ≤ k := by omega
  have h2 : k ≤ 1634 := by omega
  interval_cases k
  · exact window1630 x (by omega) (by omega) he
  · exact window1631 x (by omega) (by omega) he
  · exact window1632 x (by omega) (by omega) he
  · exact window1633 x (by omega) (by omega) he
  · exact window1634 x (by omega) (by omega) he

/-- LEAF: The fourth fifth of the target range uses five consecutive half-million windows to show that every even number has a prime small complement in the banded list. -/
theorem leaf_chunk81_fourth_fifth : ∀ x : ℕ, 817500000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have h1 : 1635 ≤ k := by omega
  have h2 : k ≤ 1639 := by omega
  interval_cases k
  · exact window1635 x (by omega) (by omega) he
  · exact window1636 x (by omega) (by omega) he
  · exact window1637 x (by omega) (by omega) he
  · exact window1638 x (by omega) (by omega) he
  · exact window1639 x (by omega) (by omega) he

/-- Assembly of the split of `cover_chunk81`: the four fifth-range leaves cover the whole interval by three consecutive range comparisons. -/
theorem cover_chunk81_F6820 : ∀ x : ℕ, 810000000 ≤ x → x ≤ 819999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 812499998
  · exact leaf_chunk81_first_fifth x hx0 h1 he
  · by_cases h2 : x ≤ 814999998
    · exact leaf_chunk81_second_fifth x (by omega) h2 he
    · by_cases h3 : x ≤ 817499998
      · exact leaf_chunk81_third_fifth x (by omega) h3 he
      · exact leaf_chunk81_fourth_fifth x (by omega) hx1 he

#print axioms cover_chunk81_F6820

end LeanLab.DtRS1998.Table2Band200
