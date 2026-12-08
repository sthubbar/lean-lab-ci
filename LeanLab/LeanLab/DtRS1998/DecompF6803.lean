/-
SPLIT of cover_chunk66 from Table2Band200Leaves for FREE-nv-7 task6803.

The target asks for a prime x + d from the banded offset list for every even x
from 660000000 through 669999998. The range is cut into four consecutive
quarters. Each leaf covers one quarter. The assembly uses the leaves to cover
the whole range.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6803

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

set_option maxHeartbeats 0
set_option Elab.async false

/-- Window 1 of the first quarter: the shifted prime bitmap `wpm2 660000189 899349` covers
the even offsets `660000000` through `660499998`. -/
private theorem win_q1_0 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 660499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 660000000) (x1 := 660499998)
    (lo := 660000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 2 of the first quarter: the shifted prime bitmap `wpm2 660500189 899349` covers
the even offsets `660500000` through `660999998`. -/
private theorem win_q1_1 : ∀ x : ℕ, 660500000 ≤ x → x ≤ 660999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 660500000) (x1 := 660999998)
    (lo := 660500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 3 of the first quarter: the shifted prime bitmap `wpm2 661000189 899349` covers
the even offsets `661000000` through `661499998`. -/
private theorem win_q1_2 : ∀ x : ℕ, 661000000 ≤ x → x ≤ 661499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 661000000) (x1 := 661499998)
    (lo := 661000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 4 of the first quarter: the shifted prime bitmap `wpm2 661500189 899349` covers
the even offsets `661500000` through `661999998`. -/
private theorem win_q1_3 : ∀ x : ℕ, 661500000 ≤ x → x ≤ 661999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 661500000) (x1 := 661999998)
    (lo := 661500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 5 of the first quarter: the shifted prime bitmap `wpm2 662000189 899349` covers
the even offsets `662000000` through `662499998`. -/
private theorem win_q1_4 : ∀ x : ℕ, 662000000 ≤ x → x ≤ 662499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 662000000) (x1 := 662499998)
    (lo := 662000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1 of the second quarter: the shifted prime bitmap `wpm2 662500189 899349` covers
the even offsets `662500000` through `662999998`. -/
private theorem win_q2_0 : ∀ x : ℕ, 662500000 ≤ x → x ≤ 662999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 662500000) (x1 := 662999998)
    (lo := 662500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 2 of the second quarter: the shifted prime bitmap `wpm2 663000189 899349` covers
the even offsets `663000000` through `663499998`. -/
private theorem win_q2_1 : ∀ x : ℕ, 663000000 ≤ x → x ≤ 663499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 663000000) (x1 := 663499998)
    (lo := 663000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 3 of the second quarter: the shifted prime bitmap `wpm2 663500189 899349` covers
the even offsets `663500000` through `663999998`. -/
private theorem win_q2_2 : ∀ x : ℕ, 663500000 ≤ x → x ≤ 663999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 663500000) (x1 := 663999998)
    (lo := 663500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 4 of the second quarter: the shifted prime bitmap `wpm2 664000189 899349` covers
the even offsets `664000000` through `664499998`. -/
private theorem win_q2_3 : ∀ x : ℕ, 664000000 ≤ x → x ≤ 664499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 664000000) (x1 := 664499998)
    (lo := 664000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 5 of the second quarter: the shifted prime bitmap `wpm2 664500189 899349` covers
the even offsets `664500000` through `664999998`. -/
private theorem win_q2_4 : ∀ x : ℕ, 664500000 ≤ x → x ≤ 664999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 664500000) (x1 := 664999998)
    (lo := 664500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1 of the third quarter: the shifted prime bitmap `wpm2 665000189 899349` covers
the even offsets `665000000` through `665499998`. -/
private theorem win_q3_0 : ∀ x : ℕ, 665000000 ≤ x → x ≤ 665499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 665000000) (x1 := 665499998)
    (lo := 665000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 2 of the third quarter: the shifted prime bitmap `wpm2 665500189 899349` covers
the even offsets `665500000` through `665999998`. -/
private theorem win_q3_1 : ∀ x : ℕ, 665500000 ≤ x → x ≤ 665999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 665500000) (x1 := 665999998)
    (lo := 665500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 3 of the third quarter: the shifted prime bitmap `wpm2 666000189 899349` covers
the even offsets `666000000` through `666499998`. -/
private theorem win_q3_2 : ∀ x : ℕ, 666000000 ≤ x → x ≤ 666499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 666000000) (x1 := 666499998)
    (lo := 666000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 4 of the third quarter: the shifted prime bitmap `wpm2 666500189 899349` covers
the even offsets `666500000` through `666999998`. -/
private theorem win_q3_3 : ∀ x : ℕ, 666500000 ≤ x → x ≤ 666999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 666500000) (x1 := 666999998)
    (lo := 666500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 5 of the third quarter: the shifted prime bitmap `wpm2 667000189 899349` covers
the even offsets `667000000` through `667499998`. -/
private theorem win_q3_4 : ∀ x : ℕ, 667000000 ≤ x → x ≤ 667499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 667000000) (x1 := 667499998)
    (lo := 667000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 1 of the fourth quarter: the shifted prime bitmap `wpm2 667500189 899349` covers
the even offsets `667500000` through `667999998`. -/
private theorem win_q4_0 : ∀ x : ℕ, 667500000 ≤ x → x ≤ 667999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 667500000) (x1 := 667999998)
    (lo := 667500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 2 of the fourth quarter: the shifted prime bitmap `wpm2 668000189 899349` covers
the even offsets `668000000` through `668499998`. -/
private theorem win_q4_1 : ∀ x : ℕ, 668000000 ≤ x → x ≤ 668499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 668000000) (x1 := 668499998)
    (lo := 668000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 3 of the fourth quarter: the shifted prime bitmap `wpm2 668500189 899349` covers
the even offsets `668500000` through `668999998`. -/
private theorem win_q4_2 : ∀ x : ℕ, 668500000 ≤ x → x ≤ 668999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 668500000) (x1 := 668999998)
    (lo := 668500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 4 of the fourth quarter: the shifted prime bitmap `wpm2 669000189 899349` covers
the even offsets `669000000` through `669499998`. -/
private theorem win_q4_3 : ∀ x : ℕ, 669000000 ≤ x → x ≤ 669499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 669000000) (x1 := 669499998)
    (lo := 669000189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Window 5 of the fourth quarter: the shifted prime bitmap `wpm2 669500189 899349` covers
the even offsets `669500000` through `669999998`. -/
private theorem win_q4_4 : ∀ x : ℕ, 669500000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 669500000) (x1 := 669999998)
    (lo := 669500189) (W := 899349) (Ds := offsets)
    (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))


/-- LEAF. First quarter of the even x range. Every even x from 660000000
through 662499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q1 :
    ∀ x : ℕ, 660000000 ≤ x → x ≤ 662499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  obtain ⟨m, rfl⟩ := he
  by_cases h0 : 2 * m ≤ 660499998
  · exact win_q1_0 (2 * m) (by omega) h0 (dvd_mul_right 2 m)
  · by_cases h1 : 2 * m ≤ 660999998
    · exact win_q1_1 (2 * m) (by omega) h1 (dvd_mul_right 2 m)
    · by_cases h2 : 2 * m ≤ 661499998
      · exact win_q1_2 (2 * m) (by omega) h2 (dvd_mul_right 2 m)
      · by_cases h3 : 2 * m ≤ 661999998
        · exact win_q1_3 (2 * m) (by omega) h3 (dvd_mul_right 2 m)
        · exact win_q1_4 (2 * m) (by omega) hhi (dvd_mul_right 2 m)


/-- LEAF. Second quarter of the even x range. Every even x from 662499999
through 664999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q2 :
    ∀ x : ℕ, 662499999 ≤ x → x ≤ 664999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  obtain ⟨m, rfl⟩ := he
  by_cases h0 : 2 * m ≤ 662999998
  · exact win_q2_0 (2 * m) (by omega) h0 (dvd_mul_right 2 m)
  · by_cases h1 : 2 * m ≤ 663499998
    · exact win_q2_1 (2 * m) (by omega) h1 (dvd_mul_right 2 m)
    · by_cases h2 : 2 * m ≤ 663999998
      · exact win_q2_2 (2 * m) (by omega) h2 (dvd_mul_right 2 m)
      · by_cases h3 : 2 * m ≤ 664499998
        · exact win_q2_3 (2 * m) (by omega) h3 (dvd_mul_right 2 m)
        · exact win_q2_4 (2 * m) (by omega) hhi (dvd_mul_right 2 m)


/-- LEAF. Third quarter of the even x range. Every even x from 664999999
through 667499998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q3 :
    ∀ x : ℕ, 664999999 ≤ x → x ≤ 667499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  obtain ⟨m, rfl⟩ := he
  by_cases h0 : 2 * m ≤ 665499998
  · exact win_q3_0 (2 * m) (by omega) h0 (dvd_mul_right 2 m)
  · by_cases h1 : 2 * m ≤ 665999998
    · exact win_q3_1 (2 * m) (by omega) h1 (dvd_mul_right 2 m)
    · by_cases h2 : 2 * m ≤ 666499998
      · exact win_q3_2 (2 * m) (by omega) h2 (dvd_mul_right 2 m)
      · by_cases h3 : 2 * m ≤ 666999998
        · exact win_q3_3 (2 * m) (by omega) h3 (dvd_mul_right 2 m)
        · exact win_q3_4 (2 * m) (by omega) hhi (dvd_mul_right 2 m)


/-- LEAF. Fourth quarter of the even x range. Every even x from 667499999
through 669999998 has an offset d from the banded list such that x + d is
prime. This is one quarter of the target range. -/
theorem leaf_cover_chunk66_q4 :
    ∀ x : ℕ, 667499999 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  obtain ⟨m, rfl⟩ := he
  by_cases h0 : 2 * m ≤ 667999998
  · exact win_q4_0 (2 * m) (by omega) h0 (dvd_mul_right 2 m)
  · by_cases h1 : 2 * m ≤ 668499998
    · exact win_q4_1 (2 * m) (by omega) h1 (dvd_mul_right 2 m)
    · by_cases h2 : 2 * m ≤ 668999998
      · exact win_q4_2 (2 * m) (by omega) h2 (dvd_mul_right 2 m)
      · by_cases h3 : 2 * m ≤ 669499998
        · exact win_q4_3 (2 * m) (by omega) h3 (dvd_mul_right 2 m)
        · exact win_q4_4 (2 * m) (by omega) hhi (dvd_mul_right 2 m)


/-- The cover chunk 66 assembly. Every even x from 660000000 through
669999998 has an offset d from the banded list such that x + d is prime. -/
theorem cover_chunk66_F6803 : ∀ x : ℕ, 660000000 ≤ x → x ≤ 669999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  by_cases h1 : x ≤ 662499998
  · exact leaf_cover_chunk66_q1 x hlo h1 he
  · by_cases h2 : x ≤ 664999998
    · have h2lo : 662499999 ≤ x := by omega
      exact leaf_cover_chunk66_q2 x h2lo h2 he
    · by_cases h3 : x ≤ 667499998
      · have h3lo : 664999999 ≤ x := by omega
        exact leaf_cover_chunk66_q3 x h3lo h3 he
      · have h4lo : 667499999 ≤ x := by omega
        exact leaf_cover_chunk66_q4 x h4lo hhi he

#print axioms cover_chunk66_F6803

end LeanLab.DtRS1998.DecompF6803
