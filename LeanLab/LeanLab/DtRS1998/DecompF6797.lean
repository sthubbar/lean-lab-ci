/-
SPLIT of cover_chunk63 in Table2Band200Leaves for FREE-nv-12 task6797.
AI wrote this Lean code. Binary Goldbach is open.
The target cover_chunk63 asks that every even x with 630000000 <= x <=
639999998 has some d in the banded list offsets with x + d prime.

This file splits the chunk into four consecutive sub-chunks of width
2500000 (five kernel windows of width 500000 each):

  sub-chunk A   630000000 <= x <= 632499998
  sub-chunk B   632500000 <= x <= 634999998
  sub-chunk C   635000000 <= x <= 637499998
  sub-chunk D   637500000 <= x <= 639999998

Each leaf is the same covering statement restricted to one sub-chunk, hence
strictly easier than the whole chunk. The assembly cover_chunk63_F6797
dispatches on which sub-chunk x lies in.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF. Sub-chunk A of the split: every even x with 630000000 <= x <=
632499998 has some d in offsets with x + d prime. This is the first quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_a : ∀ x : ℕ, 630000000 ≤ x → x ≤ 632499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  generalize hk : x / 500000 = k
  have hklo : 1260 ≤ k := by omega
  have khi : k ≤ 1264 := by omega
  interval_cases k
  · exact Certificate294.offset_window (x0 := 630000000) (x1 := 630499998)
      (lo := 630000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by norm_num) (by decide +kernel) hlo hhi (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 630500000) (x1 := 630999998)
      (lo := 630500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by norm_num) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 631000000) (x1 := 631499998)
      (lo := 631000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by norm_num) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 631500000) (x1 := 631999998)
      (lo := 631500189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by norm_num) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))
  · exact Certificate294.offset_window (x0 := 632000000) (x1 := 632499998)
      (lo := 632000189) (W := 899349) (Ds := offsets)
      (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by norm_num) (by decide +kernel) (by omega) (by omega)
      (Nat.dvd_sub he (by decide))

/-- LEAF. Sub-chunk B of the split: every even x with 632500000 <= x <=
634999998 has some d in offsets with x + d prime. This is the second quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_b : ∀ x : ℕ, 632500000 ≤ x → x ≤ 634999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-chunk C of the split: every even x with 635000000 <= x <=
637499998 has some d in offsets with x + d prime. This is the third quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_c : ∀ x : ℕ, 635000000 ≤ x → x ≤ 637499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- LEAF. Sub-chunk D of the split: every even x with 637500000 <= x <=
639999998 has some d in offsets with x + d prime. This is the last quarter
of chunk 63, five kernel windows of width 500000. -/
theorem leaf_chunk63_d : ∀ x : ℕ, 637500000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by sorry

/-- The whole chunk 63, proved from the four sub-chunk leaves by dispatching
on which quarter of the range x lies in. -/
theorem cover_chunk63_F6797 : ∀ x : ℕ, 630000000 ≤ x → x ≤ 639999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  rcases Nat.lt_or_ge x 632500000 with h | h
  · exact leaf_chunk63_a x hlo (by omega) he
  · rcases Nat.lt_or_ge x 635000000 with h2 | h2
    · exact leaf_chunk63_b x (by omega) (by omega) he
    · rcases Nat.lt_or_ge x 637500000 with h3 | h3
      · exact leaf_chunk63_c x (by omega) (by omega) he
      · exact leaf_chunk63_d x (by omega) hhi he

#print axioms cover_chunk63_F6797

end LeanLab.DtRS1998.Table2Band200
