/-
SPLIT of cover_chunk42 for FREE-nv-4 task6745.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk42 in Table2Band200 asks that every even x
in [420000000, 429999998] has a prime complement x + d with d ∈ offsets.

This file splits the x-domain into five consecutive blocks of 2,000,000 each:

  block one   420000000 ≤ x ≤ 421999998  (2,000,000 range, 4 windows)
  block two   422000000 ≤ x ≤ 423999998  (2,000,000 range, 4 windows)
  block three 424000000 ≤ x ≤ 425999998  (2,000,000 range, 4 windows)
  block four  426000000 ≤ x ≤ 427999998  (2,000,000 range, 4 windows)
  block five  428000000 ≤ x ≤ 429999998  (2,000,000 range, 4 windows)

Each leaf is a finite verification over one block, strictly easier than the
whole chunk. The assembly theorem combines the five blocks by case analysis.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF6745

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-! ### Kernel-checked windows of chunk 42 (5 blocks x 4 windows of 500,000) -/

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 420000000 through 420499998. It proves primality
of small complements only. -/
private theorem win_f6745_0_0 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 420499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 420000000) (x1 := 420499998) (lo := 420000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 420500000 through 420999998. It proves primality
of small complements only. -/
private theorem win_f6745_0_1 : ∀ x : ℕ, 420500000 ≤ x → x ≤ 420999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 420500000) (x1 := 420999998) (lo := 420500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 421000000 through 421499998. It proves primality
of small complements only. -/
private theorem win_f6745_0_2 : ∀ x : ℕ, 421000000 ≤ x → x ≤ 421499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 421000000) (x1 := 421499998) (lo := 421000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 421500000 through 421999998. It proves primality
of small complements only. -/
private theorem win_f6745_0_3 : ∀ x : ℕ, 421500000 ≤ x → x ≤ 421999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 421500000) (x1 := 421999998) (lo := 421500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 422000000 through 422499998. It proves primality
of small complements only. -/
private theorem win_f6745_1_0 : ∀ x : ℕ, 422000000 ≤ x → x ≤ 422499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 422000000) (x1 := 422499998) (lo := 422000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 422500000 through 422999998. It proves primality
of small complements only. -/
private theorem win_f6745_1_1 : ∀ x : ℕ, 422500000 ≤ x → x ≤ 422999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 422500000) (x1 := 422999998) (lo := 422500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 423000000 through 423499998. It proves primality
of small complements only. -/
private theorem win_f6745_1_2 : ∀ x : ℕ, 423000000 ≤ x → x ≤ 423499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 423000000) (x1 := 423499998) (lo := 423000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 423500000 through 423999998. It proves primality
of small complements only. -/
private theorem win_f6745_1_3 : ∀ x : ℕ, 423500000 ≤ x → x ≤ 423999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 423500000) (x1 := 423999998) (lo := 423500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 424000000 through 424499998. It proves primality
of small complements only. -/
private theorem win_f6745_2_0 : ∀ x : ℕ, 424000000 ≤ x → x ≤ 424499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 424000000) (x1 := 424499998) (lo := 424000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 424500000 through 424999998. It proves primality
of small complements only. -/
private theorem win_f6745_2_1 : ∀ x : ℕ, 424500000 ≤ x → x ≤ 424999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 424500000) (x1 := 424999998) (lo := 424500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 425000000 through 425499998. It proves primality
of small complements only. -/
private theorem win_f6745_2_2 : ∀ x : ℕ, 425000000 ≤ x → x ≤ 425499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 425000000) (x1 := 425499998) (lo := 425000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 425500000 through 425999998. It proves primality
of small complements only. -/
private theorem win_f6745_2_3 : ∀ x : ℕ, 425500000 ≤ x → x ≤ 425999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 425500000) (x1 := 425999998) (lo := 425500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 426000000 through 426499998. It proves primality
of small complements only. -/
private theorem win_f6745_3_0 : ∀ x : ℕ, 426000000 ≤ x → x ≤ 426499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 426000000) (x1 := 426499998) (lo := 426000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 426500000 through 426999998. It proves primality
of small complements only. -/
private theorem win_f6745_3_1 : ∀ x : ℕ, 426500000 ≤ x → x ≤ 426999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 426500000) (x1 := 426999998) (lo := 426500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 427000000 through 427499998. It proves primality
of small complements only. -/
private theorem win_f6745_3_2 : ∀ x : ℕ, 427000000 ≤ x → x ≤ 427499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 427000000) (x1 := 427499998) (lo := 427000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 427500000 through 427999998. It proves primality
of small complements only. -/
private theorem win_f6745_3_3 : ∀ x : ℕ, 427500000 ≤ x → x ≤ 427999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 427500000) (x1 := 427999998) (lo := 427500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 428000000 through 428499998. It proves primality
of small complements only. -/
private theorem win_f6745_4_0 : ∀ x : ℕ, 428000000 ≤ x → x ≤ 428499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 428000000) (x1 := 428499998) (lo := 428000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 428500000 through 428999998. It proves primality
of small complements only. -/
private theorem win_f6745_4_1 : ∀ x : ℕ, 428500000 ≤ x → x ≤ 428999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 428500000) (x1 := 428999998) (lo := 428500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 429000000 through 429499998. It proves primality
of small complements only. -/
private theorem win_f6745_4_2 : ∀ x : ℕ, 429000000 ≤ x → x ≤ 429499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 429000000) (x1 := 429499998) (lo := 429000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 429500000 through 429999998. It proves primality
of small complements only. -/
private theorem win_f6745_4_3 : ∀ x : ℕ, 429500000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 429500000) (x1 := 429999998) (lo := 429500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Parity bookkeeping for the block split: the range ends are even and the
windows are 500000 wide, so an even x past a window end lies in the next window. -/
private theorem step500000 {a x : ℕ} (ha : 2 ∣ a) (hx : 2 ∣ x) (h1 : a ≤ x)
    (h2 : ¬ x ≤ a + 499998) : a + 500000 ≤ x := by
  obtain ⟨i, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := hx
  omega

/-- LEAF. Block one: every even x in [420000000, 421999998] has a prime
complement in the banded list. This covers the first 4 windows of chunk 42,
each window being a kernel-checked bitmap range of 500,000. -/
theorem leaf_block_one : ∀ x : ℕ, 420000000 ≤ x → x ≤ 421999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hw0 : x ≤ 420499998
  · exact win_f6745_0_0 x h0 hw0 he
  · have h0' : 420500000 ≤ x := step500000 (a := 420000000) (by norm_num) he h0 hw0
    by_cases hw1 : x ≤ 420999998
    · exact win_f6745_0_1 x h0' hw1 he
    · have h1' : 421000000 ≤ x := step500000 (a := 420500000) (by norm_num) he h0' hw1
      by_cases hw2 : x ≤ 421499998
      · exact win_f6745_0_2 x h1' hw2 he
      · have h2' : 421500000 ≤ x := step500000 (a := 421000000) (by norm_num) he h1' hw2
        exact win_f6745_0_3 x h2' h1 he

/-- LEAF. Block two: every even x in [422000000, 423999998] has a prime
complement in the banded list. This covers the second 4 windows of chunk 42. -/
theorem leaf_block_two : ∀ x : ℕ, 422000000 ≤ x → x ≤ 423999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hw0 : x ≤ 422499998
  · exact win_f6745_1_0 x h0 hw0 he
  · have h0' : 422500000 ≤ x := step500000 (a := 422000000) (by norm_num) he h0 hw0
    by_cases hw1 : x ≤ 422999998
    · exact win_f6745_1_1 x h0' hw1 he
    · have h1' : 423000000 ≤ x := step500000 (a := 422500000) (by norm_num) he h0' hw1
      by_cases hw2 : x ≤ 423499998
      · exact win_f6745_1_2 x h1' hw2 he
      · have h2' : 423500000 ≤ x := step500000 (a := 423000000) (by norm_num) he h1' hw2
        exact win_f6745_1_3 x h2' h1 he

/-- LEAF. Block three: every even x in [424000000, 425999998] has a prime
complement in the banded list. This covers the third 4 windows of chunk 42. -/
theorem leaf_block_three : ∀ x : ℕ, 424000000 ≤ x → x ≤ 425999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hw0 : x ≤ 424499998
  · exact win_f6745_2_0 x h0 hw0 he
  · have h0' : 424500000 ≤ x := step500000 (a := 424000000) (by norm_num) he h0 hw0
    by_cases hw1 : x ≤ 424999998
    · exact win_f6745_2_1 x h0' hw1 he
    · have h1' : 425000000 ≤ x := step500000 (a := 424500000) (by norm_num) he h0' hw1
      by_cases hw2 : x ≤ 425499998
      · exact win_f6745_2_2 x h1' hw2 he
      · have h2' : 425500000 ≤ x := step500000 (a := 425000000) (by norm_num) he h1' hw2
        exact win_f6745_2_3 x h2' h1 he

/-- LEAF. Block four: every even x in [426000000, 427999998] has a prime
complement in the banded list. This covers the fourth 4 windows of chunk 42. -/
theorem leaf_block_four : ∀ x : ℕ, 426000000 ≤ x → x ≤ 427999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hw0 : x ≤ 426499998
  · exact win_f6745_3_0 x h0 hw0 he
  · have h0' : 426500000 ≤ x := step500000 (a := 426000000) (by norm_num) he h0 hw0
    by_cases hw1 : x ≤ 426999998
    · exact win_f6745_3_1 x h0' hw1 he
    · have h1' : 427000000 ≤ x := step500000 (a := 426500000) (by norm_num) he h0' hw1
      by_cases hw2 : x ≤ 427499998
      · exact win_f6745_3_2 x h1' hw2 he
      · have h2' : 427500000 ≤ x := step500000 (a := 427000000) (by norm_num) he h1' hw2
        exact win_f6745_3_3 x h2' h1 he

/-- LEAF. Block five: every even x in [428000000, 429999998] has a prime
complement in the banded list. This covers the last 4 windows of chunk 42. -/
theorem leaf_block_five : ∀ x : ℕ, 428000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x h0 h1 he
  by_cases hw0 : x ≤ 428499998
  · exact win_f6745_4_0 x h0 hw0 he
  · have h0' : 428500000 ≤ x := step500000 (a := 428000000) (by norm_num) he h0 hw0
    by_cases hw1 : x ≤ 428999998
    · exact win_f6745_4_1 x h0' hw1 he
    · have h1' : 429000000 ≤ x := step500000 (a := 428500000) (by norm_num) he h0' hw1
      by_cases hw2 : x ≤ 429499998
      · exact win_f6745_4_2 x h1' hw2 he
      · have h2' : 429500000 ≤ x := step500000 (a := 429000000) (by norm_num) he h1' hw2
        exact win_f6745_4_3 x h2' h1 he

/-- Assembly theorem: every even x in [420000000, 429999998] has a prime
complement in the banded list. Proved from the five block leaves by case
analysis on which 2,000,000 block x falls into. -/
theorem cover_chunk42_F6745 : ∀ x : ℕ, 420000000 ≤ x → x ≤ 429999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have h : x ≤ 429999998 := hhi
  have h₁ : 420000000 ≤ x := hlo
  -- Split into the five 2,000,000 blocks
  by_cases h₂ : x < 422000000
  · -- Block one: 420000000 ≤ x < 422000000
    have h₃ : x ≤ 421999998 := by omega
    exact leaf_block_one x h₁ h₃ he
  · -- x ≥ 422000000
    have h₂' : 422000000 ≤ x := by omega
    by_cases h₃ : x < 424000000
    · -- Block two: 422000000 ≤ x < 424000000
      have h₄ : x ≤ 423999998 := by omega
      exact leaf_block_two x h₂' h₄ he
    · -- x ≥ 424000000
      have h₃' : 424000000 ≤ x := by omega
      by_cases h₄ : x < 426000000
      · -- Block three: 424000000 ≤ x < 426000000
        have h₅ : x ≤ 425999998 := by omega
        exact leaf_block_three x h₃' h₅ he
      · -- x ≥ 426000000
        have h₄' : 426000000 ≤ x := by omega
        by_cases h₅ : x < 428000000
        · -- Block four: 426000000 ≤ x < 428000000
          have h₆ : x ≤ 427999998 := by omega
          exact leaf_block_four x h₄' h₆ he
        · -- Block five: 428000000 ≤ x ≤ 429999998
          have h₅' : 428000000 ≤ x := by omega
          have h₆ : x ≤ 429999998 := h
          exact leaf_block_five x h₅' h₆ he

#print axioms leaf_block_one
#print axioms leaf_block_two
#print axioms leaf_block_three
#print axioms leaf_block_four
#print axioms leaf_block_five
#print axioms cover_chunk42_F6745

end LeanLab.DtRS1998.DecompF6745