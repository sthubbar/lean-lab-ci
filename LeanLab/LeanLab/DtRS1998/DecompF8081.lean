/-
Split of leaf_chunk50_2_window0 from DecompF7901.lean (FREE-nv-5 task8081).
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF7901

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: first step of the window 10008 split, the even offsets from 504000000 through 504124998 have a prime small complement in the banded list. First quarter of window 10008. -/
theorem leaf_chunk50_2_window0_q0 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 504124998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504000000) (x1 := 504124998) (lo := 504000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: second step of the window 10008 split, the even offsets from 504125000 through 504249998 have a prime small complement in the banded list. Second quarter of window 10008. -/
theorem leaf_chunk50_2_window0_q1 : ∀ x : ℕ, 504125000 ≤ x → x ≤ 504249998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504000000) (x1 := 504249998) (lo := 504000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: third step of the window 10008 split, the even offsets from 504250000 through 504374998 have a prime small complement in the banded list. Third quarter of window 10008. -/
theorem leaf_chunk50_2_window0_q2 : ∀ x : ℕ, 504250000 ≤ x → x ≤ 504374998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504000000) (x1 := 504374998) (lo := 504000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: fourth step of the window 10008 split, the even offsets from 504375000 through 504499998 have a prime small complement in the banded list. Fourth quarter of window 10008. -/
theorem leaf_chunk50_2_window0_q3 : ∀ x : ℕ, 504375000 ≤ x → x ≤ 504499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 504000000) (x1 := 504499998) (lo := 504000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) (by omega) hx1 (Nat.dvd_sub he (by decide))

/-- Assembly theorem for the split of leaf_chunk50_2_window0: every even offset from 504000000 through 504499998 has a prime small complement in the banded list. Proved from the 4 quarter leaves above. -/
theorem leaf_chunk50_2_window0_F8081 : ∀ x : ℕ, 504000000 ≤ x → x ≤ 504499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit : (504000000 ≤ x ∧ x ≤ 504124998) ∨
      (504125000 ≤ x ∧ x ≤ 504249998) ∨
      (504250000 ≤ x ∧ x ≤ 504374998) ∨
      (504375000 ≤ x ∧ x ≤ 504499998) := by
    omega
  rcases hsplit with h | h | h | h
  · exact leaf_chunk50_2_window0_q0 x h.1 h.2 he
  · exact leaf_chunk50_2_window0_q1 x h.1 h.2 he
  · exact leaf_chunk50_2_window0_q2 x h.1 h.2 he
  · exact leaf_chunk50_2_window0_q3 x h.1 h.2 he

end LeanLab.DtRS1998.Table2Band200
