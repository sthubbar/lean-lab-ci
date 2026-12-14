/-
The open coverage leaves of the Decomp splits DecompF8105.lean, DecompF8145.lean, DecompF8176.lean, DecompF8177.lean, DecompF8190.lean, DecompF8208.lean, DecompF8210.lean, DecompF8215.lean, DecompF8242.lean
in DtRS1998, proved here under fresh names with the statements character for
character unchanged. Those files keep their own statements and their own sorries;
this file does not edit them.

Each leaf is one Certificate294.offset_window call on its own window: lo = x0 + 189
and W = (x1 - x0) + 399351, because the banded list offsets of Table2Band200 run
from 189 to 399539, so every bit index (x - x0) + (d - 189) is at most
(x1 - x0) + 399350, one below W, and lo + W stays below
B2 = 31700 * 31700 = 1004890000.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.DecompLeavesB7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The statement of LEAF_cover_chunk36_part2 in DecompF8105.lean, unchanged: ∀ x : ℕ, 362500000 ≤ x → x ≤ 364999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem LEAF_cover_chunk36_part2_F7974 : ∀ x : ℕ, 362500000 ≤ x → x ≤ 364999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 362500000) (x1 := 364999998) (lo := 362500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of LEAF_cover_chunk36_part3 in DecompF8105.lean, unchanged: ∀ x : ℕ, 365000000 ≤ x → x ≤ 367499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem LEAF_cover_chunk36_part3_F7974 : ∀ x : ℕ, 365000000 ≤ x → x ≤ 367499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 365000000) (x1 := 367499998) (lo := 365000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of LEAF_cover_chunk36_part4 in DecompF8105.lean, unchanged: ∀ x : ℕ, 367500000 ≤ x → x ≤ 369999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem LEAF_cover_chunk36_part4_F7974 : ∀ x : ℕ, 367500000 ≤ x → x ≤ 369999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 367500000) (x1 := 369999998) (lo := 367500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk55_1 in DecompF8145.lean, unchanged: ∀ x : ℕ, 550000000 ≤ x → x ≤ 551999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk55_1_F7974 : ∀ x : ℕ, 550000000 ≤ x → x ≤ 551999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 550000000) (x1 := 551999998) (lo := 550000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk55_2 in DecompF8145.lean, unchanged: ∀ x : ℕ, 552000000 ≤ x → x ≤ 553999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk55_2_F7974 : ∀ x : ℕ, 552000000 ≤ x → x ≤ 553999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 552000000) (x1 := 553999998) (lo := 552000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk55_3 in DecompF8145.lean, unchanged: ∀ x : ℕ, 554000000 ≤ x → x ≤ 555999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk55_3_F7974 : ∀ x : ℕ, 554000000 ≤ x → x ≤ 555999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 554000000) (x1 := 555999998) (lo := 554000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk55_4 in DecompF8145.lean, unchanged: ∀ x : ℕ, 556000000 ≤ x → x ≤ 557999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk55_4_F7974 : ∀ x : ℕ, 556000000 ≤ x → x ≤ 557999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 556000000) (x1 := 557999998) (lo := 556000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk55_5 in DecompF8145.lean, unchanged: ∀ x : ℕ, 558000000 ≤ x → x ≤ 559999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk55_5_F7974 : ∀ x : ℕ, 558000000 ≤ x → x ≤ 559999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 558000000) (x1 := 559999998) (lo := 558000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk76_0 in DecompF8176.lean, unchanged: ∀ x : ℕ, 760000000 ≤ x → x ≤ 761999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk76_0_F7974 : ∀ x : ℕ, 760000000 ≤ x → x ≤ 761999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 760000000) (x1 := 761999998) (lo := 760000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk76_1 in DecompF8176.lean, unchanged: ∀ x : ℕ, 762000000 ≤ x → x ≤ 763999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk76_1_F7974 : ∀ x : ℕ, 762000000 ≤ x → x ≤ 763999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 762000000) (x1 := 763999998) (lo := 762000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk76_2 in DecompF8176.lean, unchanged: ∀ x : ℕ, 764000000 ≤ x → x ≤ 765999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk76_2_F7974 : ∀ x : ℕ, 764000000 ≤ x → x ≤ 765999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 764000000) (x1 := 765999998) (lo := 764000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk76_3 in DecompF8176.lean, unchanged: ∀ x : ℕ, 766000000 ≤ x → x ≤ 767999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk76_3_F7974 : ∀ x : ℕ, 766000000 ≤ x → x ≤ 767999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 766000000) (x1 := 767999998) (lo := 766000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk76_4 in DecompF8176.lean, unchanged: ∀ x : ℕ, 768000000 ≤ x → x ≤ 769999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk76_4_F7974 : ∀ x : ℕ, 768000000 ≤ x → x ≤ 769999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 768000000) (x1 := 769999998) (lo := 768000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk83_first_quarter in DecompF8177.lean, unchanged: ∀ x : ℕ, 830000000 ≤ x → x ≤ 832499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_chunk83_first_quarter_F7974 : ∀ x : ℕ, 830000000 ≤ x → x ≤ 832499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 830000000) (x1 := 832499998) (lo := 830000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk83_second_quarter in DecompF8177.lean, unchanged: ∀ x : ℕ, 832500000 ≤ x → x ≤ 834999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_chunk83_second_quarter_F7974 : ∀ x : ℕ, 832500000 ≤ x → x ≤ 834999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 832500000) (x1 := 834999998) (lo := 832500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk83_third_quarter in DecompF8177.lean, unchanged: ∀ x : ℕ, 835000000 ≤ x → x ≤ 837499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_chunk83_third_quarter_F7974 : ∀ x : ℕ, 835000000 ≤ x → x ≤ 837499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 835000000) (x1 := 837499998) (lo := 835000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk83_fourth_quarter in DecompF8177.lean, unchanged: ∀ x : ℕ, 837500000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_chunk83_fourth_quarter_F7974 : ∀ x : ℕ, 837500000 ≤ x → x ≤ 839999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 837500000) (x1 := 839999998) (lo := 837500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk87_block_one in DecompF8190.lean, unchanged: ∀ x : ℕ, 870000000 ≤ x → x ≤ 871999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk87_block_one_F7974 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 871999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 870000000) (x1 := 871999998) (lo := 870000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk87_block_two in DecompF8190.lean, unchanged: ∀ x : ℕ, 872000000 ≤ x → x ≤ 873999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk87_block_two_F7974 : ∀ x : ℕ, 872000000 ≤ x → x ≤ 873999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 872000000) (x1 := 873999998) (lo := 872000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk87_block_three in DecompF8190.lean, unchanged: ∀ x : ℕ, 874000000 ≤ x → x ≤ 875999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk87_block_three_F7974 : ∀ x : ℕ, 874000000 ≤ x → x ≤ 875999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 874000000) (x1 := 875999998) (lo := 874000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk87_block_four in DecompF8190.lean, unchanged: ∀ x : ℕ, 876000000 ≤ x → x ≤ 877999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk87_block_four_F7974 : ∀ x : ℕ, 876000000 ≤ x → x ≤ 877999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 876000000) (x1 := 877999998) (lo := 876000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk87_block_five in DecompF8190.lean, unchanged: ∀ x : ℕ, 878000000 ≤ x → x ≤ 879999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk87_block_five_F7974 : ∀ x : ℕ, 878000000 ≤ x → x ≤ 879999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 878000000) (x1 := 879999998) (lo := 878000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk93_first_fifth in DecompF8208.lean, unchanged: ∀ x : ℕ, 930000000 ≤ x → x ≤ 931999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk93_first_fifth_F7974 : ∀ x : ℕ, 930000000 ≤ x → x ≤ 931999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 930000000) (x1 := 931999998) (lo := 930000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk93_second_fifth in DecompF8208.lean, unchanged: ∀ x : ℕ, 932000000 ≤ x → x ≤ 933999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk93_second_fifth_F7974 : ∀ x : ℕ, 932000000 ≤ x → x ≤ 933999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 932000000) (x1 := 933999998) (lo := 932000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk93_third_fifth in DecompF8208.lean, unchanged: ∀ x : ℕ, 934000000 ≤ x → x ≤ 935999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk93_third_fifth_F7974 : ∀ x : ℕ, 934000000 ≤ x → x ≤ 935999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 934000000) (x1 := 935999998) (lo := 934000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk93_fourth_fifth in DecompF8208.lean, unchanged: ∀ x : ℕ, 936000000 ≤ x → x ≤ 937999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk93_fourth_fifth_F7974 : ∀ x : ℕ, 936000000 ≤ x → x ≤ 937999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 936000000) (x1 := 937999998) (lo := 936000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk93_fifth_fifth in DecompF8208.lean, unchanged: ∀ x : ℕ, 938000000 ≤ x → x ≤ 939999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk93_fifth_fifth_F7974 : ∀ x : ℕ, 938000000 ≤ x → x ≤ 939999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 938000000) (x1 := 939999998) (lo := 938000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk94_block0 in DecompF8210.lean, unchanged: ∀ x : ℕ, 940000000 ≤ x → x ≤ 942499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk94_block0_F7974 : ∀ x : ℕ, 940000000 ≤ x → x ≤ 942499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 940000000) (x1 := 942499998) (lo := 940000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk94_block1 in DecompF8210.lean, unchanged: ∀ x : ℕ, 942500000 ≤ x → x ≤ 944999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk94_block1_F7974 : ∀ x : ℕ, 942500000 ≤ x → x ≤ 944999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 942500000) (x1 := 944999998) (lo := 942500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk94_block2 in DecompF8210.lean, unchanged: ∀ x : ℕ, 945000000 ≤ x → x ≤ 947499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk94_block2_F7974 : ∀ x : ℕ, 945000000 ≤ x → x ≤ 947499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 945000000) (x1 := 947499998) (lo := 945000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk94_block3 in DecompF8210.lean, unchanged: ∀ x : ℕ, 947500000 ≤ x → x ≤ 949999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk94_block3_F7974 : ∀ x : ℕ, 947500000 ≤ x → x ≤ 949999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 947500000) (x1 := 949999998) (lo := 947500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk96_block0 in DecompF8215.lean, unchanged: ∀ x : ℕ, 960000000 ≤ x → x ≤ 961999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk96_block0_F7974 : ∀ x : ℕ, 960000000 ≤ x → x ≤ 961999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 960000000) (x1 := 961999998) (lo := 960000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk96_block1 in DecompF8215.lean, unchanged: ∀ x : ℕ, 962000000 ≤ x → x ≤ 963999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk96_block1_F7974 : ∀ x : ℕ, 962000000 ≤ x → x ≤ 963999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 962000000) (x1 := 963999998) (lo := 962000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk96_block2 in DecompF8215.lean, unchanged: ∀ x : ℕ, 964000000 ≤ x → x ≤ 965999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk96_block2_F7974 : ∀ x : ℕ, 964000000 ≤ x → x ≤ 965999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 964000000) (x1 := 965999998) (lo := 964000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk96_block3 in DecompF8215.lean, unchanged: ∀ x : ℕ, 966000000 ≤ x → x ≤ 967999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk96_block3_F7974 : ∀ x : ℕ, 966000000 ≤ x → x ≤ 967999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 966000000) (x1 := 967999998) (lo := 966000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk96_block4 in DecompF8215.lean, unchanged: ∀ x : ℕ, 968000000 ≤ x → x ≤ 969999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk96_block4_F7974 : ∀ x : ℕ, 968000000 ≤ x → x ≤ 969999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 968000000) (x1 := 969999998) (lo := 968000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1_0 in DecompF8242.lean, unchanged: ∀ x : ℕ, 782100000 ≤ x → x ≤ 782119998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem window1564_part1_0_F7974 : ∀ x : ℕ, 782100000 ≤ x → x ≤ 782119998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782100000) (x1 := 782119998) (lo := 782100189) (W := 419349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1_1 in DecompF8242.lean, unchanged: ∀ x : ℕ, 782120000 ≤ x → x ≤ 782139998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem window1564_part1_1_F7974 : ∀ x : ℕ, 782120000 ≤ x → x ≤ 782139998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782120000) (x1 := 782139998) (lo := 782120189) (W := 419349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1_2 in DecompF8242.lean, unchanged: ∀ x : ℕ, 782140000 ≤ x → x ≤ 782159998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem window1564_part1_2_F7974 : ∀ x : ℕ, 782140000 ≤ x → x ≤ 782159998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782140000) (x1 := 782159998) (lo := 782140189) (W := 419349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1_3 in DecompF8242.lean, unchanged: ∀ x : ℕ, 782160000 ≤ x → x ≤ 782179998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem window1564_part1_3_F7974 : ∀ x : ℕ, 782160000 ≤ x → x ≤ 782179998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782160000) (x1 := 782179998) (lo := 782160189) (W := 419349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of window1564_part1_4 in DecompF8242.lean, unchanged: ∀ x : ℕ, 782180000 ≤ x → x ≤ 782199998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem window1564_part1_4_F7974 : ∀ x : ℕ, 782180000 ≤ x → x ≤ 782199998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 782180000) (x1 := 782199998) (lo := 782180189) (W := 419349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

end LeanLab.DtRS1998.DecompLeavesB7974
