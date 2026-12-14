/-
The open coverage leaves of the Decomp splits DecompF6769.lean, DecompF6805.lean, DecompF6813.lean, DecompF6825.lean, DecompF7902.lean, DecompF7948.lean, DecompF8081.lean, DecompF8090.lean, DecompF8096.lean, DecompF8104.lean, DecompF8105.lean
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

namespace LeanLab.DtRS1998.DecompLeavesA7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The statement of leaf_chunk50_0 in DecompF6769.lean, unchanged: ∀ x : ℕ, 500000000 ≤ x → x ≤ 501999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_0_F7974 : ∀ x : ℕ, 500000000 ≤ x → x ≤ 501999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 500000000) (x1 := 501999998) (lo := 500000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_1 in DecompF6769.lean, unchanged: ∀ x : ℕ, 502000000 ≤ x → x ≤ 503999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_1_F7974 : ∀ x : ℕ, 502000000 ≤ x → x ≤ 503999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 502000000) (x1 := 503999998) (lo := 502000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_2 in DecompF6769.lean, unchanged: ∀ x : ℕ, 504000000 ≤ x → x ≤ 505999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_2_F7974 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 505999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 504000000) (x1 := 505999998) (lo := 504000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_3 in DecompF6769.lean, unchanged: ∀ x : ℕ, 506000000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_3_F7974 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 506000000) (x1 := 507999998) (lo := 506000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_4 in DecompF6769.lean, unchanged: ∀ x : ℕ, 508000000 ≤ x → x ≤ 509999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_4_F7974 : ∀ x : ℕ, 508000000 ≤ x → x ≤ 509999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 508000000) (x1 := 509999998) (lo := 508000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of cover_chunk68_leaf0 in DecompF6805.lean, unchanged: ∀ x : ℕ, 680000000 ≤ x → x ≤ 681999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem cover_chunk68_leaf0_F7974 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 681999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 680000000) (x1 := 681999998) (lo := 680000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of cover_chunk68_leaf1 in DecompF6805.lean, unchanged: ∀ x : ℕ, 682000000 ≤ x → x ≤ 683999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem cover_chunk68_leaf1_F7974 : ∀ x : ℕ, 682000000 ≤ x → x ≤ 683999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 682000000) (x1 := 683999998) (lo := 682000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of cover_chunk68_leaf3 in DecompF6805.lean, unchanged: ∀ x : ℕ, 686000000 ≤ x → x ≤ 687999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem cover_chunk68_leaf3_F7974 : ∀ x : ℕ, 686000000 ≤ x → x ≤ 687999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 686000000) (x1 := 687999998) (lo := 686000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of cover_chunk68_leaf4 in DecompF6805.lean, unchanged: ∀ x : ℕ, 688000000 ≤ x → x ≤ 689999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem cover_chunk68_leaf4_F7974 : ∀ x : ℕ, 688000000 ≤ x → x ≤ 689999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 688000000) (x1 := 689999998) (lo := 688000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_0 in DecompF6813.lean, unchanged: ∀ x : ℕ, 740000000 ≤ x → x ≤ 741999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_0_F7974 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 741999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 740000000) (x1 := 741999998) (lo := 740000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_1 in DecompF6813.lean, unchanged: ∀ x : ℕ, 742000000 ≤ x → x ≤ 743999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_1_F7974 : ∀ x : ℕ, 742000000 ≤ x → x ≤ 743999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 742000000) (x1 := 743999998) (lo := 742000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_2 in DecompF6813.lean, unchanged: ∀ x : ℕ, 744000000 ≤ x → x ≤ 745999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_2_F7974 : ∀ x : ℕ, 744000000 ≤ x → x ≤ 745999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 744000000) (x1 := 745999998) (lo := 744000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_3 in DecompF6813.lean, unchanged: ∀ x : ℕ, 746000000 ≤ x → x ≤ 747999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_3_F7974 : ∀ x : ℕ, 746000000 ≤ x → x ≤ 747999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746000000) (x1 := 747999998) (lo := 746000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_4 in DecompF6813.lean, unchanged: ∀ x : ℕ, 748000000 ≤ x → x ≤ 749999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_4_F7974 : ∀ x : ℕ, 748000000 ≤ x → x ≤ 749999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 748000000) (x1 := 749999998) (lo := 748000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk86_block_one in DecompF6825.lean, unchanged: ∀ x : ℕ, 860000000 ≤ x → x ≤ 861999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk86_block_one_F7974 : ∀ x : ℕ, 860000000 ≤ x → x ≤ 861999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 860000000) (x1 := 861999998) (lo := 860000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk86_block_two in DecompF6825.lean, unchanged: ∀ x : ℕ, 862000000 ≤ x → x ≤ 863999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk86_block_two_F7974 : ∀ x : ℕ, 862000000 ≤ x → x ≤ 863999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 862000000) (x1 := 863999998) (lo := 862000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk86_block_three in DecompF6825.lean, unchanged: ∀ x : ℕ, 864000000 ≤ x → x ≤ 865999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk86_block_three_F7974 : ∀ x : ℕ, 864000000 ≤ x → x ≤ 865999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 864000000) (x1 := 865999998) (lo := 864000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk86_block_four in DecompF6825.lean, unchanged: ∀ x : ℕ, 866000000 ≤ x → x ≤ 867999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk86_block_four_F7974 : ∀ x : ℕ, 866000000 ≤ x → x ≤ 867999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 866000000) (x1 := 867999998) (lo := 866000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk86_block_five in DecompF6825.lean, unchanged: ∀ x : ℕ, 868000000 ≤ x → x ≤ 869999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk86_block_five_F7974 : ∀ x : ℕ, 868000000 ≤ x → x ≤ 869999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 868000000) (x1 := 869999998) (lo := 868000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_3_F7902_q1 in DecompF7902.lean, unchanged: ∀ x : ℕ, 506000000 ≤ x → x ≤ 506499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_3_F7902_q1_F7974 : ∀ x : ℕ, 506000000 ≤ x → x ≤ 506499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 506000000) (x1 := 506499998) (lo := 506000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_3_F7902_q2 in DecompF7902.lean, unchanged: ∀ x : ℕ, 506500000 ≤ x → x ≤ 506999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_3_F7902_q2_F7974 : ∀ x : ℕ, 506500000 ≤ x → x ≤ 506999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 506500000) (x1 := 506999998) (lo := 506500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_3_F7902_q3 in DecompF7902.lean, unchanged: ∀ x : ℕ, 507000000 ≤ x → x ≤ 507499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_3_F7902_q3_F7974 : ∀ x : ℕ, 507000000 ≤ x → x ≤ 507499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 507000000) (x1 := 507499998) (lo := 507000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_3_F7902_q4 in DecompF7902.lean, unchanged: ∀ x : ℕ, 507500000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_3_F7902_q4_F7974 : ∀ x : ℕ, 507500000 ≤ x → x ≤ 507999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 507500000) (x1 := 507999998) (lo := 507500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_3_F7948_0 in DecompF7948.lean, unchanged: ∀ x : ℕ, 746000000 ≤ x → x ≤ 746499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_3_F7948_0_F7974 : ∀ x : ℕ, 746000000 ≤ x → x ≤ 746499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746000000) (x1 := 746499998) (lo := 746000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_3_F7948_1 in DecompF7948.lean, unchanged: ∀ x : ℕ, 746500000 ≤ x → x ≤ 746999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_3_F7948_1_F7974 : ∀ x : ℕ, 746500000 ≤ x → x ≤ 746999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 746500000) (x1 := 746999998) (lo := 746500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_3_F7948_2 in DecompF7948.lean, unchanged: ∀ x : ℕ, 747000000 ≤ x → x ≤ 747499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_3_F7948_2_F7974 : ∀ x : ℕ, 747000000 ≤ x → x ≤ 747499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 747000000) (x1 := 747499998) (lo := 747000189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk74_3_F7948_3 in DecompF7948.lean, unchanged: ∀ x : ℕ, 747500000 ≤ x → x ≤ 747999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk74_3_F7948_3_F7974 : ∀ x : ℕ, 747500000 ≤ x → x ≤ 747999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 747500000) (x1 := 747999998) (lo := 747500189) (W := 899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_2_window0_q0 in DecompF8081.lean, unchanged: ∀ x : ℕ, 504000000 ≤ x → x ≤ 504124998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_2_window0_q0_F7974 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 504124998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 504000000) (x1 := 504124998) (lo := 504000189) (W := 524349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_2_window0_q1 in DecompF8081.lean, unchanged: ∀ x : ℕ, 504125000 ≤ x → x ≤ 504249998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_2_window0_q1_F7974 : ∀ x : ℕ, 504125000 ≤ x → x ≤ 504249998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 504125000) (x1 := 504249998) (lo := 504125189) (W := 524349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_2_window0_q2 in DecompF8081.lean, unchanged: ∀ x : ℕ, 504250000 ≤ x → x ≤ 504374998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_2_window0_q2_F7974 : ∀ x : ℕ, 504250000 ≤ x → x ≤ 504374998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 504250000) (x1 := 504374998) (lo := 504250189) (W := 524349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk50_2_window0_q3 in DecompF8081.lean, unchanged: ∀ x : ℕ, 504375000 ≤ x → x ≤ 504499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk50_2_window0_q3_F7974 : ∀ x : ℕ, 504375000 ≤ x → x ≤ 504499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 504375000) (x1 := 504499998) (lo := 504375189) (W := 524349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk24_range0 in DecompF8090.lean, unchanged: ∀ x : ℕ, 240000000 ≤ x → x ≤ 242499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk24_range0_F7974 : ∀ x : ℕ, 240000000 ≤ x → x ≤ 242499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 240000000) (x1 := 242499998) (lo := 240000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk24_range1 in DecompF8090.lean, unchanged: ∀ x : ℕ, 242500000 ≤ x → x ≤ 244999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk24_range1_F7974 : ∀ x : ℕ, 242500000 ≤ x → x ≤ 244999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 242500000) (x1 := 244999998) (lo := 242500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk24_range2 in DecompF8090.lean, unchanged: ∀ x : ℕ, 245000000 ≤ x → x ≤ 247499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk24_range2_F7974 : ∀ x : ℕ, 245000000 ≤ x → x ≤ 247499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 245000000) (x1 := 247499998) (lo := 245000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk24_range3 in DecompF8090.lean, unchanged: ∀ x : ℕ, 247500000 ≤ x → x ≤ 249999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk24_range3_F7974 : ∀ x : ℕ, 247500000 ≤ x → x ≤ 249999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 247500000) (x1 := 249999998) (lo := 247500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk33_first_quarter in DecompF8096.lean, unchanged: ∀ x : ℕ, 330000000 ≤ x → x ≤ 332499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk33_first_quarter_F7974 : ∀ x : ℕ, 330000000 ≤ x → x ≤ 332499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 330000000) (x1 := 332499998) (lo := 330000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk33_second_quarter in DecompF8096.lean, unchanged: ∀ x : ℕ, 332500000 ≤ x → x ≤ 334999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk33_second_quarter_F7974 : ∀ x : ℕ, 332500000 ≤ x → x ≤ 334999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 332500000) (x1 := 334999998) (lo := 332500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk33_third_quarter in DecompF8096.lean, unchanged: ∀ x : ℕ, 335000000 ≤ x → x ≤ 337499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk33_third_quarter_F7974 : ∀ x : ℕ, 335000000 ≤ x → x ≤ 337499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 335000000) (x1 := 337499998) (lo := 335000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_chunk33_fourth_quarter in DecompF8096.lean, unchanged: ∀ x : ℕ, 337500000 ≤ x → x ≤ 339999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_chunk33_fourth_quarter_F7974 : ∀ x : ℕ, 337500000 ≤ x → x ≤ 339999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 337500000) (x1 := 339999998) (lo := 337500189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_3500 in DecompF8104.lean, unchanged: ∀ x : ℕ, 350000000 ≤ x → x ≤ 351999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_3500_F7974 : ∀ x : ℕ, 350000000 ≤ x → x ≤ 351999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 350000000) (x1 := 351999998) (lo := 350000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_3501 in DecompF8104.lean, unchanged: ∀ x : ℕ, 352000000 ≤ x → x ≤ 353999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_3501_F7974 : ∀ x : ℕ, 352000000 ≤ x → x ≤ 353999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 352000000) (x1 := 353999998) (lo := 352000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_3502 in DecompF8104.lean, unchanged: ∀ x : ℕ, 354000000 ≤ x → x ≤ 355999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_3502_F7974 : ∀ x : ℕ, 354000000 ≤ x → x ≤ 355999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 354000000) (x1 := 355999998) (lo := 354000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_3503 in DecompF8104.lean, unchanged: ∀ x : ℕ, 356000000 ≤ x → x ≤ 357999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_3503_F7974 : ∀ x : ℕ, 356000000 ≤ x → x ≤ 357999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 356000000) (x1 := 357999998) (lo := 356000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_3504 in DecompF8104.lean, unchanged: ∀ x : ℕ, 358000000 ≤ x → x ≤ 359999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem leaf_cover_3504_F7974 : ∀ x : ℕ, 358000000 ≤ x → x ≤ 359999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 358000000) (x1 := 359999998) (lo := 358000189) (W := 2399349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of LEAF_cover_chunk36_part1 in DecompF8105.lean, unchanged: ∀ x : ℕ, 360000000 ≤ x → x ≤ 362499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime -/
theorem LEAF_cover_chunk36_part1_F7974 : ∀ x : ℕ, 360000000 ≤ x → x ≤ 362499998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 360000000) (x1 := 362499998) (lo := 360000189) (W := 2899349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

end LeanLab.DtRS1998.DecompLeavesA7974
