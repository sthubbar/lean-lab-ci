/-
SPLIT of leaf_chunk74_0 for FREE-nv-4 task7940.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem leaf_chunk74_0 in DecompF6813 asks for:
∀ x : ℕ, 740000000 ≤ x → x ≤ 741999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime

This file splits the range 740000000 through 741999998 into four consecutive windows:

  window 0   740000000 ≤ x ≤ 740499998
  window 1   740500000 ≤ x ≤ 740999998
  window 2   741000000 ≤ x ≤ 741499998
  window 3   741500000 ≤ x ≤ 741999998

Each leaf is one kernel-checked window, strictly easier than the target.
-/
import LeanLab.DtRS1998.Table2Band200Data

namespace LeanLab.DtRS1998.DecompF7940

open LeanLab LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: kernel-checked window covering the even offsets 740000000 through 740499998.
Each such x has a prime complement x + d with d in the banded list. -/
theorem leaf_window_7400 :
  ∀ x : ℕ, 740000000 ≤ x → x ≤ 740499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 740000000) (x1 := 740499998) (lo := 740000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: kernel-checked window covering the even offsets 740500000 through 740999998.
Each such x has a prime complement x + d with d in the banded list. -/
theorem leaf_window_7401 :
  ∀ x : ℕ, 740500000 ≤ x → x ≤ 740999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 740500000) (x1 := 740999998) (lo := 740500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: kernel-checked window covering the even offsets 741000000 through 741499998.
Each such x has a prime complement x + d with d in the banded list. -/
theorem leaf_window_7402 :
  ∀ x : ℕ, 741000000 ≤ x → x ≤ 741499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 741000000) (x1 := 741499998) (lo := 741000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: kernel-checked window covering the even offsets 741500000 through 741999998.
Each such x has a prime complement x + d with d in the banded list. -/
theorem leaf_window_7403 :
  ∀ x : ℕ, 741500000 ≤ x → x ≤ 741999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 741500000) (x1 := 741999998) (lo := 741500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly theorem for leaf_chunk74_0: every even offset from 740000000
through 741999998 has a prime small complement in the banded list.
Proved from the 4 window leaves above. -/
theorem leaf_chunk74_0_F7940 : ∀ x : ℕ, 740000000 ≤ x → x ≤ 741999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hlo hhi he
  have hsplit : x ≤ 740499998 ∨ (740500000 ≤ x ∧ x ≤ 740999998) ∨ (741000000 ≤ x ∧ x ≤ 741499998) ∨ (741500000 ≤ x ∧ x ≤ 741999998) := by
    omega
  rcases hsplit with (h | h | h | h)
  · exact leaf_window_7400 x hlo h he
  · exact leaf_window_7401 x h.1 h.2 he
  · exact leaf_window_7402 x h.1 h.2 he
  · exact leaf_window_7403 x h.1 h.2 he

#print axioms leaf_chunk74_0_F7940

end LeanLab.DtRS1998.DecompF7940
