/-
Decomposition of cover_chunk68 for Table 2 row 200, banded list, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207 and Table 2
page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.DecompLeavesA7974

namespace LeanLab.DtRS1998.Table2Band200

open LeanLab LeanLab.DtRS1998.DQ3

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 680000000 through 681999998 has a prime small complement in the banded list.
EASY. 4 windows of 500000 each, kernel checked as in Table2Band200Windows0.lean. -/
theorem cover_chunk68_leaf0 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 681999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.cover_chunk68_leaf0_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 682000000 through 683999998 has a prime small complement in the banded list.
EASY. 4 windows of 500000 each, kernel checked as in Table2Band200Windows0.lean. -/
theorem cover_chunk68_leaf1 : ∀ x : ℕ, 682000000 ≤ x → x ≤ 683999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.cover_chunk68_leaf1_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 684000000 through 685999998 has a prime small complement in the banded list.
EASY. 4 windows of 500000 each, kernel checked as in Table2Band200Windows0.lean. -/
theorem cover_chunk68_leaf2 : ∀ x : ℕ, 684000000 ≤ x → x ≤ 685999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
      intro x hx0 hx1 he
      have h1 : ∀ y : ℕ, 684000000 ≤ y → y ≤ 684499998 → 2 ∣ y →
          ∃ d ∈ offsets, (y + d).Prime := by
        intro y hy0 hy1 hye
        exact Certificate294.offset_window (x0 := 684000000) (x1 := 684499998) (lo := 684000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hy0 hy1 (Nat.dvd_sub hye (by decide))
      have h2 : ∀ y : ℕ, 684500000 ≤ y → y ≤ 684999998 → 2 ∣ y →
          ∃ d ∈ offsets, (y + d).Prime := by
        intro y hy0 hy1 hye
        exact Certificate294.offset_window (x0 := 684500000) (x1 := 684999998) (lo := 684500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hy0 hy1 (Nat.dvd_sub hye (by decide))
      have h3 : ∀ y : ℕ, 685000000 ≤ y → y ≤ 685499998 → 2 ∣ y →
          ∃ d ∈ offsets, (y + d).Prime := by
        intro y hy0 hy1 hye
        exact Certificate294.offset_window (x0 := 685000000) (x1 := 685499998) (lo := 685000189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hy0 hy1 (Nat.dvd_sub hye (by decide))
      have h4 : ∀ y : ℕ, 685500000 ≤ y → y ≤ 685999998 → 2 ∣ y →
          ∃ d ∈ offsets, (y + d).Prime := by
        intro y hy0 hy1 hye
        exact Certificate294.offset_window (x0 := 685500000) (x1 := 685999998) (lo := 685500189) (W := 899349)
          (Ds := offsets) (by norm_num) (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hy0 hy1 (Nat.dvd_sub hye (by decide))
      by_cases hb1 : x ≤ 684499998
      · exact h1 x hx0 hb1 he
      · by_cases hb2 : x ≤ 684999998
        · exact h2 x (by omega) hb2 he
        · by_cases hb3 : x ≤ 685499998
          · exact h3 x (by omega) hb3 he
          · exact h4 x (by omega) hx1 he

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 686000000 through 687999998 has a prime small complement in the banded list.
EASY. 4 windows of 500000 each, kernel checked as in Table2Band200Windows0.lean. -/
theorem cover_chunk68_leaf3 : ∀ x : ℕ, 686000000 ≤ x → x ≤ 687999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  exact _root_.LeanLab.DtRS1998.DecompLeavesA7974.cover_chunk68_leaf3_F7974

/-- LEAF: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 688000000 through 689999998 has a prime small complement in the banded list.
EASY. 4 windows of 500000 each, kernel checked as in Table2Band200Windows0.lean. -/
theorem cover_chunk68_leaf4 : ∀ x : ℕ, 688000000 ≤ x → x ≤ 689999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.cover_chunk68_leaf4_F7974

/-- Assembly theorem: P0037 page 207, the F recurrence, for Table 2 page 214 row 200: every even offset from 680000000 through 689999998 has a prime small complement in the banded list.
Proved from the five leaves above by case analysis on which sub-range x falls into. -/
theorem cover_chunk68_F6805 : ∀ x : ℕ, 680000000 ≤ x → x ≤ 689999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  have h : x ≤ 681999998 ∨ (682000000 ≤ x ∧ x ≤ 683999998) ∨ (684000000 ≤ x ∧ x ≤ 685999998) ∨ (686000000 ≤ x ∧ x ≤ 687999998) ∨ (688000000 ≤ x ∧ x ≤ 689999998) := by
    omega
  rcases h with (h | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩)
  · -- Case: 680000000 ≤ x ≤ 681999998
    exact cover_chunk68_leaf0 x hx0 h he
  · -- Case: 682000000 ≤ x ≤ 683999998
    exact cover_chunk68_leaf1 x h2 h3 he
  · -- Case: 684000000 ≤ x ≤ 685999998
    exact cover_chunk68_leaf2 x h2 h3 he
  · -- Case: 686000000 ≤ x ≤ 687999998
    exact cover_chunk68_leaf3 x h2 h3 he
  · -- Case: 688000000 ≤ x ≤ 689999998
    exact cover_chunk68_leaf4 x h2 h3 he

end LeanLab.DtRS1998.Table2Band200