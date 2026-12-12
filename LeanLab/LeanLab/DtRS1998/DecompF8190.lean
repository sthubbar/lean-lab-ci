/-
SPLIT of cover_chunk87 for FREE-nv-12 task8190.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem cover_chunk87 in LeanLab.DtRS1998.Table2Band200Leaves asks for
a prime small complement for every even x in [870000000, 879999998] from the
banded list offsets. This file splits the range into five consecutive blocks:

  block one   870000000 ≤ x ≤ 871999998  (2 000 000 range)
  block two   872000000 ≤ x ≤ 873999998  (2 000 000 range)
  block three 874000000 ≤ x ≤ 875999998  (2 000 000 range)
  block four  876000000 ≤ x ≤ 877999998  (2 000 000 range)
  block five  878000000 ≤ x ≤ 879999998  (2 000 000 range)

The five blocks cover the whole range, and each is strictly easier than the full
target because it covers a smaller interval. The intended proof of each block is
a union of four consecutive half-million shifted-bitmap window checks.
-/
import LeanLab.DtRS1998.Table2Band200Leaves

namespace LeanLab.DtRS1998.DecompF8190

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Band200

/-- LEAF block one of five: every even offset from 870000000 through 871999998
has a prime small complement in the banded list. This is the union of the first
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_one :
    ∀ x : ℕ, 870000000 ≤ x → x ≤ 871999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF block two of five: every even offset from 872000000 through 873999998
has a prime small complement in the banded list. This is the union of the second
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_two :
    ∀ x : ℕ, 872000000 ≤ x → x ≤ 873999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF block three of five: every even offset from 874000000 through 875999998
has a prime small complement in the banded list. This is the union of the third
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_three :
    ∀ x : ℕ, 874000000 ≤ x → x ≤ 875999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF block four of five: every even offset from 876000000 through 877999998
has a prime small complement in the banded list. This is the union of the fourth
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_four :
    ∀ x : ℕ, 876000000 ≤ x → x ≤ 877999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- LEAF block five of five: every even offset from 878000000 through 879999998
has a prime small complement in the banded list. This is the union of the last
four half-million window checks for chunk 87. -/
theorem leaf_chunk87_block_five :
    ∀ x : ℕ, 878000000 ≤ x → x ≤ 879999998 → 2 ∣ x →
      ∃ d ∈ offsets, (x + d).Prime := by
  sorry

/-- The full chunk 87 coverage, assembled from the five consecutive block leaves.
Each block supplies the same existential witness required by the full target. -/
theorem cover_chunk87_F8190 : ∀ x : ℕ, 870000000 ≤ x → x ≤ 879999998 → 2 ∣ x → ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h1 : x < 872000000
  · exact leaf_chunk87_block_one x hx0 (by omega) he
  by_cases h2 : x < 874000000
  · exact leaf_chunk87_block_two x (by omega) (by omega) he
  by_cases h3 : x < 876000000
  · exact leaf_chunk87_block_three x (by omega) (by omega) he
  by_cases h4 : x < 878000000
  · exact leaf_chunk87_block_four x (by omega) (by omega) he
  exact leaf_chunk87_block_five x (by omega) hx1 he

#print axioms cover_chunk87_F8190

end LeanLab.DtRS1998.DecompF8190
