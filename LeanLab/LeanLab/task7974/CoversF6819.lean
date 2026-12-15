/-
The eight leaves and the assembly of DecompF6819.lean, its split of
`cover_chunk80` (FREE split of the chunk cover of 800000000 through 809999998),
proved here under fresh names with the statements character for character
unchanged. DecompF6819.lean keeps its own statements and its own sorries; this
file does not edit it.

Each leaf is one Certificate294.offset_window call: lo = x0 + 189 and
W = 1649349, since the banded list offsets of Table2Band200 run from 189 to
399539, so every bit index (x - x0) + (d - 189) is at most
1249998 + 399350 = 1649348 and the sieve reaches to x0 + 1649538, well below
B2 = 31700 * 31700 = 1004890000.

AI wrote the Lean code for REPAIR/free-nv-13~task7974. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.CoverChunk80F7974

open LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- The statement of leaf_cover_chunk80_1 in DecompF6819.lean, unchanged: every
even offset from 800000000 through 801249998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_1_F7974 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 801249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 800000000) (x1 := 801249998) (lo := 800000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_2 in DecompF6819.lean, unchanged: every
even offset from 801250000 through 802499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_2_F7974 : ∀ x : ℕ, 801250000 ≤ x → x ≤ 802499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 801250000) (x1 := 802499998) (lo := 801250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_3 in DecompF6819.lean, unchanged: every
even offset from 802500000 through 803749998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_3_F7974 : ∀ x : ℕ, 802500000 ≤ x → x ≤ 803749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 802500000) (x1 := 803749998) (lo := 802500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_4 in DecompF6819.lean, unchanged: every
even offset from 803750000 through 804999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_4_F7974 : ∀ x : ℕ, 803750000 ≤ x → x ≤ 804999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 803750000) (x1 := 804999998) (lo := 803750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_5 in DecompF6819.lean, unchanged: every
even offset from 805000000 through 806249998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_5_F7974 : ∀ x : ℕ, 805000000 ≤ x → x ≤ 806249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 805000000) (x1 := 806249998) (lo := 805000189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_6 in DecompF6819.lean, unchanged: every
even offset from 806250000 through 807499998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_6_F7974 : ∀ x : ℕ, 806250000 ≤ x → x ≤ 807499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 806250000) (x1 := 807499998) (lo := 806250189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_7 in DecompF6819.lean, unchanged: every
even offset from 807500000 through 808749998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_7_F7974 : ∀ x : ℕ, 807500000 ≤ x → x ≤ 808749998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 807500000) (x1 := 808749998) (lo := 807500189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- The statement of leaf_cover_chunk80_8 in DecompF6819.lean, unchanged: every
even offset from 808750000 through 809999998 has a prime small complement in the banded list. -/
theorem leaf_cover_chunk80_8_F7974 : ∀ x : ℕ, 808750000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact LeanLab.DtRS1998.Certificate294.offset_window
    (x0 := 808750000) (x1 := 809999998) (lo := 808750189) (W := 1649349)
    (Ds := offsets) (by norm_num)
    (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (fun d hd => by have hb := offset_bounds d hd; omega)
    (by decide +kernel) (by omega) (by omega) (Nat.dvd_sub he (by decide))

/-- Assembly, character for character the statement of cover_chunk80_F6819 and of
`cover_chunk80` in Table2Band200Leaves.lean: every even offset from 800000000
through 809999998 has a prime small complement in the banded list. -/
theorem cover_chunk80_F7974 : ∀ x : ℕ, 800000000 ≤ x → x ≤ 809999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hcases : x ≤ 801249998 ∨
      (801250000 ≤ x ∧ x ≤ 802499998) ∨
      (802500000 ≤ x ∧ x ≤ 803749998) ∨
      (803750000 ≤ x ∧ x ≤ 804999998) ∨
      (805000000 ≤ x ∧ x ≤ 806249998) ∨
      (806250000 ≤ x ∧ x ≤ 807499998) ∨
      (807500000 ≤ x ∧ x ≤ 808749998) ∨
      (808750000 ≤ x ∧ x ≤ 809999998) := by
    omega
  rcases hcases with hc | hc | hc | hc | hc | hc | hc | hc
  · exact leaf_cover_chunk80_1_F7974 x hlo hc he
  · exact leaf_cover_chunk80_2_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_3_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_4_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_5_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_6_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_7_F7974 x hc.1 hc.2 he
  · exact leaf_cover_chunk80_8_F7974 x hc.1 hc.2 he

end LeanLab.DtRS1998.CoverChunk80F7974
