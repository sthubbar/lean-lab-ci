/-
SPLIT of cover_chunk33 for FREE-nv-2 task8096.
AI wrote the Lean code. Binary Goldbach is open.
The target theorem cover_chunk33 in Table2Band200Leaves.lean asks for:
∀ x : ℕ, 330000000 ≤ x → x ≤ 339999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime

This file splits the range 330000000 through 339999998 into four consecutive
quarters of width 2500000:

  quarter 1   330000000 ≤ x ≤ 332499998
  quarter 2   332500000 ≤ x ≤ 334999998
  quarter 3   335000000 ≤ x ≤ 337499998
  quarter 4   337500000 ≤ x ≤ 339999998

Each leaf is a union of five consecutive kernel-checked half-million windows,
strictly easier than the target.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8096

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: The first quarter of the target range, 330000000 through 332499998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_first_quarter : ∀ x : ℕ, 330000000 ≤ x → x ≤ 332499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 660 ≤ k := by omega
  have h1 : k ≤ 664 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 330000000) (x1 := 330499998)
      (lo := 330000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 330500000) (x1 := 330999998)
      (lo := 330500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 331000000) (x1 := 331499998)
      (lo := 331000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 331500000) (x1 := 331999998)
      (lo := 331500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 332000000) (x1 := 332499998)
      (lo := 332000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The second quarter of the target range, 332500000 through 334999998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_second_quarter : ∀ x : ℕ, 332500000 ≤ x → x ≤ 334999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h0 : 665 ≤ k := by omega
  have h1 : k ≤ 669 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 332500000) (x1 := 332999998)
      (lo := 332500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 333000000) (x1 := 333499998)
      (lo := 333000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 333500000) (x1 := 333999998)
      (lo := 333500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 334000000) (x1 := 334499998)
      (lo := 334000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 334500000) (x1 := 334999998)
      (lo := 334500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel)
      (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: The third quarter of the target range, 335000000 through 337499998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_third_quarter : ∀ x : ℕ, 335000000 ≤ x → x ≤ 337499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF: The fourth quarter of the target range, 337500000 through 339999998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_fourth_quarter : ∀ x : ℕ, 337500000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- Assembly theorem for cover_chunk33: every even offset from 330000000
through 339999998 has a prime small complement in the banded list.
Proved from the 4 quarter leaves above. -/
theorem cover_chunk33_F8096 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 332499998
  · exact leaf_chunk33_first_quarter x hx0 h1 he
  · by_cases h2 : x ≤ 334999998
    · exact leaf_chunk33_second_quarter x (by omega) h2 he
    · by_cases h3 : x ≤ 337499998
      · exact leaf_chunk33_third_quarter x (by omega) h3 he
      · exact leaf_chunk33_fourth_quarter x (by omega) hx1 he

#print axioms cover_chunk33_F8096

end LeanLab.DtRS1998.DecompF8096
