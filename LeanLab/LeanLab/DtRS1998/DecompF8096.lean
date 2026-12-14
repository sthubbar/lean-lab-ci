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

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 330000000 through 330499998. It proves primality
of small complements only. -/
theorem win_c33_q1_0 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 330499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 330000000) (x1 := 330499998) (lo := 330000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 330500000 through 330999998. It proves primality
of small complements only. -/
theorem win_c33_q1_1 : ∀ x : ℕ, 330500000 ≤ x → x ≤ 330999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 330500000) (x1 := 330999998) (lo := 330500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 331000000 through 331499998. It proves primality
of small complements only. -/
theorem win_c33_q1_2 : ∀ x : ℕ, 331000000 ≤ x → x ≤ 331499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 331000000) (x1 := 331499998) (lo := 331000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 331500000 through 331999998. It proves primality
of small complements only. -/
theorem win_c33_q1_3 : ∀ x : ℕ, 331500000 ≤ x → x ≤ 331999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 331500000) (x1 := 331999998) (lo := 331500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 332000000 through 332499998. It proves primality
of small complements only. -/
theorem win_c33_q1_4 : ∀ x : ℕ, 332000000 ≤ x → x ≤ 332499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 332000000) (x1 := 332499998) (lo := 332000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 332500000 through 332999998. It proves primality
of small complements only. -/
theorem win_c33_q2_0 : ∀ x : ℕ, 332500000 ≤ x → x ≤ 332999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 332500000) (x1 := 332999998) (lo := 332500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 333000000 through 333499998. It proves primality
of small complements only. -/
theorem win_c33_q2_1 : ∀ x : ℕ, 333000000 ≤ x → x ≤ 333499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 333000000) (x1 := 333499998) (lo := 333000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 333500000 through 333999998. It proves primality
of small complements only. -/
theorem win_c33_q2_2 : ∀ x : ℕ, 333500000 ≤ x → x ≤ 333999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 333500000) (x1 := 333999998) (lo := 333500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 334000000 through 334499998. It proves primality
of small complements only. -/
theorem win_c33_q2_3 : ∀ x : ℕ, 334000000 ≤ x → x ≤ 334499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 334000000) (x1 := 334499998) (lo := 334000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 334500000 through 334999998. It proves primality
of small complements only. -/
theorem win_c33_q2_4 : ∀ x : ℕ, 334500000 ≤ x → x ≤ 334999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 334500000) (x1 := 334999998) (lo := 334500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 335000000 through 335499998. It proves primality
of small complements only. -/
theorem win_c33_q3_0 : ∀ x : ℕ, 335000000 ≤ x → x ≤ 335499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 335000000) (x1 := 335499998) (lo := 335000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 335500000 through 335999998. It proves primality
of small complements only. -/
theorem win_c33_q3_1 : ∀ x : ℕ, 335500000 ≤ x → x ≤ 335999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 335500000) (x1 := 335999998) (lo := 335500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 336000000 through 336499998. It proves primality
of small complements only. -/
theorem win_c33_q3_2 : ∀ x : ℕ, 336000000 ≤ x → x ≤ 336499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 336000000) (x1 := 336499998) (lo := 336000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 336500000 through 336999998. It proves primality
of small complements only. -/
theorem win_c33_q3_3 : ∀ x : ℕ, 336500000 ≤ x → x ≤ 336999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 336500000) (x1 := 336999998) (lo := 336500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 337000000 through 337499998. It proves primality
of small complements only. -/
theorem win_c33_q3_4 : ∀ x : ℕ, 337000000 ≤ x → x ≤ 337499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 337000000) (x1 := 337499998) (lo := 337000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 337500000 through 337999998. It proves primality
of small complements only. -/
theorem win_c33_q4_0 : ∀ x : ℕ, 337500000 ≤ x → x ≤ 337999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 337500000) (x1 := 337999998) (lo := 337500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 338000000 through 338499998. It proves primality
of small complements only. -/
theorem win_c33_q4_1 : ∀ x : ℕ, 338000000 ≤ x → x ≤ 338499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 338000000) (x1 := 338499998) (lo := 338000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 338500000 through 338999998. It proves primality
of small complements only. -/
theorem win_c33_q4_2 : ∀ x : ℕ, 338500000 ≤ x → x ≤ 338999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 338500000) (x1 := 338999998) (lo := 338500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 339000000 through 339499998. It proves primality
of small complements only. -/
theorem win_c33_q4_3 : ∀ x : ℕ, 339000000 ≤ x → x ≤ 339499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 339000000) (x1 := 339499998) (lo := 339000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 339500000 through 339999998. It proves primality
of small complements only. -/
theorem win_c33_q4_4 : ∀ x : ℕ, 339500000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 339500000) (x1 := 339999998) (lo := 339500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: The first quarter of the target range, 330000000 through 332499998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_first_quarter : ∀ x : ℕ, 330000000 ≤ x → x ≤ 332499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : x ≤ 330499998
  · exact win_c33_q1_0 x hx0 h0 ⟨k, hk⟩
  · by_cases h1 : x ≤ 330999998
    · exact win_c33_q1_1 x (by omega) h1 ⟨k, hk⟩
    · by_cases h2 : x ≤ 331499998
      · exact win_c33_q1_2 x (by omega) h2 ⟨k, hk⟩
      · by_cases h3 : x ≤ 331999998
        · exact win_c33_q1_3 x (by omega) h3 ⟨k, hk⟩
        · exact win_c33_q1_4 x (by omega) hx1 ⟨k, hk⟩

/-- LEAF: The second quarter of the target range, 332500000 through 334999998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_second_quarter : ∀ x : ℕ, 332500000 ≤ x → x ≤ 334999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : x ≤ 332999998
  · exact win_c33_q2_0 x hx0 h0 ⟨k, hk⟩
  · by_cases h1 : x ≤ 333499998
    · exact win_c33_q2_1 x (by omega) h1 ⟨k, hk⟩
    · by_cases h2 : x ≤ 333999998
      · exact win_c33_q2_2 x (by omega) h2 ⟨k, hk⟩
      · by_cases h3 : x ≤ 334499998
        · exact win_c33_q2_3 x (by omega) h3 ⟨k, hk⟩
        · exact win_c33_q2_4 x (by omega) hx1 ⟨k, hk⟩

/-- LEAF: The third quarter of the target range, 335000000 through 337499998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_third_quarter : ∀ x : ℕ, 335000000 ≤ x → x ≤ 337499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : x ≤ 335499998
  · exact win_c33_q3_0 x hx0 h0 ⟨k, hk⟩
  · by_cases h1 : x ≤ 335999998
    · exact win_c33_q3_1 x (by omega) h1 ⟨k, hk⟩
    · by_cases h2 : x ≤ 336499998
      · exact win_c33_q3_2 x (by omega) h2 ⟨k, hk⟩
      · by_cases h3 : x ≤ 336999998
        · exact win_c33_q3_3 x (by omega) h3 ⟨k, hk⟩
        · exact win_c33_q3_4 x (by omega) hx1 ⟨k, hk⟩

/-- LEAF: The fourth quarter of the target range, 337500000 through 339999998, uses five consecutive half-million kernel windows to show that every even number there has a prime small complement in the banded list. -/
theorem leaf_chunk33_fourth_quarter : ∀ x : ℕ, 337500000 ≤ x → x ≤ 339999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  obtain ⟨k, hk⟩ := he
  by_cases h0 : x ≤ 337999998
  · exact win_c33_q4_0 x hx0 h0 ⟨k, hk⟩
  · by_cases h1 : x ≤ 338499998
    · exact win_c33_q4_1 x (by omega) h1 ⟨k, hk⟩
    · by_cases h2 : x ≤ 338999998
      · exact win_c33_q4_2 x (by omega) h2 ⟨k, hk⟩
      · by_cases h3 : x ≤ 339499998
        · exact win_c33_q4_3 x (by omega) h3 ⟨k, hk⟩
        · exact win_c33_q4_4 x (by omega) hx1 ⟨k, hk⟩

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
