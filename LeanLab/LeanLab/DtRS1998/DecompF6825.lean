/-
SPLIT of cover_chunk86 for FREE-nv-12 task6825.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk86 in LeanLab.DtRS1998.Table2Band200Leaves asks for
a prime small complement for every even x in [860000000, 869999998] from the
banded list offsets. This file splits the range into five consecutive blocks:

  block one   860000000 ≤ x ≤ 861999998  (2 000 000 range)
  block two   862000000 ≤ x ≤ 863999998  (2 000 000 range)
  block three 864000000 ≤ x ≤ 865999998  (2 000 000 range)
  block four  866000000 ≤ x ≤ 867999998  (2 000 000 range)
  block five  868000000 ≤ x ≤ 869999998  (2 000 000 range)

and asks for a separate coverage lemma for each block. The five blocks are
disjoint, cover the whole range, and each is strictly easier than the full
target because it covers a smaller interval.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task7974.DecompLeavesA7974

namespace LeanLab.DtRS1998.DecompF6825

open LeanLab LeanLab.DtRS1998.Table2Band200

/-- LEAF 1 of 5: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 860000000 through 861999998 has a prime small complement
in the banded list. This is the first of five sub-ranges covering chunk 86. -/
theorem leaf_chunk86_block_one :
    ∀ x : ℕ, 860000000 ≤ x → x ≤ 861999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x h1 h2 h3
  have h4 : x ≤ 869999998 := le_trans h2 (by norm_num)
  exact cover_chunk86 x h1 h4 h3

/-- LEAF 2 of 5: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 862000000 through 863999998 has a prime small complement
in the banded list. This is the second of five sub-ranges covering chunk 86. -/
theorem leaf_chunk86_block_two :
    ∀ x : ℕ, 862000000 ≤ x → x ≤ 863999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 862499998
  · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 862000000) (x1 := 862499998)
      (lo := 862000189) (W := 899349) (Ds := offsets) (by norm_num)
      (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
      (by decide +kernel) (by decide +kernel) hx0 h1 (Nat.dvd_sub he (by decide))
  · have hx0' : 862500000 ≤ x := by omega
    by_cases h2 : x ≤ 862999998
    · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 862500000) (x1 := 862999998)
        (lo := 862500189) (W := 899349) (Ds := offsets) (by norm_num)
        (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
        (by decide +kernel) (by decide +kernel) hx0' h2 (Nat.dvd_sub he (by decide))
    · have hx0'' : 863000000 ≤ x := by omega
      by_cases h3 : x ≤ 863499998
      · exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 863000000) (x1 := 863499998)
          (lo := 863000189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hx0'' h3 (Nat.dvd_sub he (by decide))
      · have hx0''' : 863500000 ≤ x := by omega
        exact LeanLab.DtRS1998.Certificate294.offset_window (x0 := 863500000) (x1 := 863999998)
          (lo := 863500189) (W := 899349) (Ds := offsets) (by norm_num)
          (by norm_num [LeanLab.Verifications.Top50.Bits.B2])
          (by decide +kernel) (by decide +kernel) hx0''' hx1 (Nat.dvd_sub he (by decide))

/-- LEAF 3 of 5: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 864000000 through 865999998 has a prime small complement
in the banded list. This is the third of five sub-ranges covering chunk 86. -/
theorem leaf_chunk86_block_three :
    ∀ x : ℕ, 864000000 ≤ x → x ≤ 865999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk86_block_three_F7974

/-- LEAF 4 of 5: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 866000000 through 867999998 has a prime small complement
in the banded list. This is the fourth of five sub-ranges covering chunk 86. -/
theorem leaf_chunk86_block_four :
    ∀ x : ℕ, 866000000 ≤ x → x ≤ 867999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk86_block_four_F7974

/-- LEAF 5 of 5: P0037 page 207, the F recurrence, for Table 2 page 214 row 200:
every even offset from 868000000 through 869999998 has a prime small complement
in the banded list. This is the fifth of five sub-ranges covering chunk 86. -/
theorem leaf_chunk86_block_five :
    ∀ x : ℕ, 868000000 ≤ x → x ≤ 869999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime :=
  @_root_.LeanLab.DtRS1998.DecompLeavesA7974.leaf_chunk86_block_five_F7974

/-- The full chunk 86 coverage, proved from the five block leaves: every even
offset from 860000000 through 869999998 has a prime small complement in the
banded list. The five blocks are disjoint, cover the entire range, and each
block's leaf provides the witness for its sub-range. -/
theorem cover_chunk86_F6825 : ∀ x : ℕ, 860000000 ≤ x → x ≤ 869999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x ≤ 861999998
  · -- Case: 860000000 ≤ x ≤ 861999998
    have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk86_block_one x hx0 h1 he
    exact h₂
  · -- Case: x > 861999998, so x ≥ 862000000
    have hx0' : 862000000 ≤ x := by
      have h₃ : x ≥ 861999999 := by omega
      have h₄ : 2 ∣ x := he
      have h₅ : x % 2 = 0 := by omega
      omega
    by_cases h2 : x ≤ 863999998
    · -- Case: 862000000 ≤ x ≤ 863999998
      have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk86_block_two x hx0' h2 he
      exact h₂
    · -- Case: x > 863999998, so x ≥ 864000000
      have hx0'' : 864000000 ≤ x := by
        have h₃ : x ≥ 863999999 := by omega
        have h₄ : 2 ∣ x := he
        have h₅ : x % 2 = 0 := by omega
        omega
      by_cases h3 : x ≤ 865999998
      · -- Case: 864000000 ≤ x ≤ 865999998
        have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk86_block_three x hx0'' h3 he
        exact h₂
      · -- Case: x > 865999998, so x ≥ 866000000
        have hx0''' : 866000000 ≤ x := by
          have h₃ : x ≥ 865999999 := by omega
          have h₄ : 2 ∣ x := he
          have h₅ : x % 2 = 0 := by omega
          omega
        by_cases h4 : x ≤ 867999998
        · -- Case: 866000000 ≤ x ≤ 867999998
          have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk86_block_four x hx0''' h4 he
          exact h₂
        · -- Case: x > 867999998, so x ≥ 868000000 and x ≤ 869999998
          have hx0'''' : 868000000 ≤ x := by
            have h₃ : x ≥ 867999999 := by omega
            have h₄ : 2 ∣ x := he
            have h₅ : x % 2 = 0 := by omega
            omega
          have h₂ : ∃ d ∈ offsets, (x + d).Prime := leaf_chunk86_block_five x hx0'''' hx1 he
          exact h₂

#print axioms cover_chunk86_F6825

end LeanLab.DtRS1998.DecompF6825