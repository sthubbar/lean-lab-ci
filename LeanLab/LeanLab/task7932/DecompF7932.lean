/-
Decomposition of cover_chunk68_leaf3 for Table 2 row 200, banded list, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6805
import LeanLab.DtRS1998.Table2Band200Windows0
import LeanLab.DtRS1998.Certificate294

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 686000000 through 686499998. It proves primality
of small complements only. -/
theorem leaf_window0 : ∀ x : ℕ, 686000000 ≤ x → x ≤ 686499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 686000000) (x1 := 686499998) (lo := 686000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 686500000 through 686999998. It proves primality
of small complements only. -/
theorem leaf_window1 : ∀ x : ℕ, 686500000 ≤ x → x ≤ 686999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 686500000) (x1 := 686999998) (lo := 686500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 687000000 through 687499998. It proves primality
of small complements only. -/
theorem leaf_window2 : ∀ x : ℕ, 687000000 ≤ x → x ≤ 687499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 687000000) (x1 := 687499998) (lo := 687000189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: this kernel
checked window covers the even offsets 687500000 through 687999998. It proves primality
of small complements only. -/
theorem leaf_window3 : ∀ x : ℕ, 687500000 ≤ x → x ≤ 687999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  exact Certificate294.offset_window (x0 := 687500000) (x1 := 687999998) (lo := 687500189) (W := 899349)
    (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
    (by decide +kernel) (by decide +kernel) hx0 hx1 (Nat.dvd_sub he (by decide))

/-- Assembly theorem: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 686000000 through 687999998 has a prime small complement in the banded list.
Proved from the four leaf windows above by case analysis on which sub-range x falls into. -/
theorem cover_chunk68_leaf3_F7932 : ∀ x : ℕ, 686000000 ≤ x → x ≤ 687999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 686499998 ∨ (686500000 ≤ x ∧ x ≤ 686999998) ∨ (687000000 ≤ x ∧ x ≤ 687499998) ∨ (687500000 ≤ x ∧ x ≤ 687999998) := by
    omega
  rcases h with (h | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩)
  · -- Case: 686000000 ≤ x ≤ 686499998
    exact leaf_window0 x hx0 h he
  · -- Case: 686500000 ≤ x ≤ 686999998
    exact leaf_window1 x h2 h3 he
  · -- Case: 687000000 ≤ x ≤ 687499998
    exact leaf_window2 x h2 h3 he
  · -- Case: 687500000 ≤ x ≤ 687999998
    exact leaf_window3 x h2 h3 he

end LeanLab.DtRS1998.Table2Band200