/-
Table 2 row 200, banded list, coverage quarter leaves for chunk 62, repair of
FREE-nv-10 task6796.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.

The parent is Table2Band200Leaves.cover_chunk62, the even offsets 620000000
through 629999998. This file proves the four quarter leaves of DecompF6796 with
the twenty shifted bitmap windows of width 500000 already used by
Table2Band200Windows0 and Table2Band200Chunk0 to Table2Band200Chunk21, so each
quarter is five kernel checks. Two windows of 500000 span make one half million
of even offsets; the quarter range 620000000 to 622499998 is windows 1240 to
1244, and the four quarters are the five window blocks 1240 to 1259.
No new definition, no axiom, no native_decide.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the
first quarter of chunk 62, every even offset from 620000000 through 622499998
has a prime small complement in the banded list. Five kernel checked windows. -/
theorem leaf_chunk62_q0 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 622499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1240 ≤ k := by omega
  have h2 : k ≤ 1244 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 620000000) (x1 := 620499998) (lo := 620000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 620500000) (x1 := 620999998) (lo := 620500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 621000000) (x1 := 621499998) (lo := 621000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 621500000) (x1 := 621999998) (lo := 621500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 622000000) (x1 := 622499998) (lo := 622000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the
second quarter of chunk 62, every even offset from 622500000 through 624999998
has a prime small complement in the banded list. Five kernel checked windows. -/
theorem leaf_chunk62_q1 : ∀ x : ℕ, 622500000 ≤ x → x ≤ 624999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1245 ≤ k := by omega
  have h2 : k ≤ 1249 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 622500000) (x1 := 622999998) (lo := 622500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 623000000) (x1 := 623499998) (lo := 623000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 623500000) (x1 := 623999998) (lo := 623500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 624000000) (x1 := 624499998) (lo := 624000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 624500000) (x1 := 624999998) (lo := 624500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the
third quarter of chunk 62, every even offset from 625000000 through 627499998
has a prime small complement in the banded list. Five kernel checked windows. -/
theorem leaf_chunk62_q2 : ∀ x : ℕ, 625000000 ≤ x → x ≤ 627499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1250 ≤ k := by omega
  have h2 : k ≤ 1254 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 625000000) (x1 := 625499998) (lo := 625000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 625500000) (x1 := 625999998) (lo := 625500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 626000000) (x1 := 626499998) (lo := 626000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 626500000) (x1 := 626999998) (lo := 626500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 627000000) (x1 := 627499998) (lo := 627000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: the
fourth quarter of chunk 62, every even offset from 627500000 through 629999998
has a prime small complement in the banded list. Five kernel checked windows. -/
theorem leaf_chunk62_q3 : ∀ x : ℕ, 627500000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  generalize hk : x / 500000 = k
  have h1 : 1255 ≤ k := by omega
  have h2 : k ≤ 1259 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 627500000) (x1 := 627999998) (lo := 627500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 628000000) (x1 := 628499998) (lo := 628000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 628500000) (x1 := 628999998) (lo := 628500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 629000000) (x1 := 629499998) (lo := 629000189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 629500000) (x1 := 629999998) (lo := 629500189) (W := 899349)
      (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

end LeanLab.DtRS1998.Table2Band200
