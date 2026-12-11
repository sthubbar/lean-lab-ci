/-
SPLIT of cover_chunk62 for FREE-nv-10 task6796.
AI wrote this Lean code. Binary Goldbach is open.

The target cover_chunk62 in Table2Band200Leaves.lean states that every
even x with 620000000 <= x <= 629999998 has some d in offsets with x + d prime.
This file splits that range into four consecutive sub-ranges of 2500000 even
numbers each, matching the 20 windows of 500000 even offsets per chunk used in
the proved chunks 0 to 21. Each leaf is one sub-range, strictly easier than the
whole chunk. The four leaves are proved by five kernel checked windows each in
task6796/Chunk62Windows.lean. The assembly cover_chunk62_F6796 combines the
four leaves by a case split on which sub-range x falls in.
-/
import LeanLab.DtRS1998.Table2Band200Leaves
import LeanLab.task6796.Chunk62Windows

namespace LeanLab.DtRS1998.DecompF6796

open LeanLab LeanLab.DtRS1998.Table2Band200

/-- First sub-range of chunk 62: every even x with 620000000 <= x <= 622499998
has a prime small complement in the banded list, from leaf_chunk62_q0. -/
theorem cover_chunk62_sub0 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 622499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  leaf_chunk62_q0

/-- Second sub-range of chunk 62: every even x with 622500000 <= x <= 624999998
has a prime small complement in the banded list, from leaf_chunk62_q1. -/
theorem cover_chunk62_sub1 : ∀ x : ℕ, 622500000 ≤ x → x ≤ 624999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  leaf_chunk62_q1

/-- Third sub-range of chunk 62: every even x with 625000000 <= x <= 627499998
has a prime small complement in the banded list, from leaf_chunk62_q2. -/
theorem cover_chunk62_sub2 : ∀ x : ℕ, 625000000 ≤ x → x ≤ 627499998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  leaf_chunk62_q2

/-- Fourth sub-range of chunk 62: every even x with 627500000 <= x <= 629999998
has a prime small complement in the banded list, from leaf_chunk62_q3. -/
theorem cover_chunk62_sub3 : ∀ x : ℕ, 627500000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime :=
  leaf_chunk62_q3

/-- Assembly theorem for cover_chunk62: every even x with 620000000 <= x <= 629999998
has a prime small complement in the banded list. Proved from the four sub-range
leaves by a case split on which quarter of the chunk x falls in. -/
theorem cover_chunk62_F6796 : ∀ x : ℕ, 620000000 ≤ x → x ≤ 629999998 → 2 ∣ x →
    ∃ d ∈ offsets, (x + d).Prime := by
  intro x hx0 hx1 he
  by_cases h : x ≤ 622499998
  · exact cover_chunk62_sub0 x hx0 h he
  · have hx0' : 622500000 ≤ x := by omega
    by_cases h' : x ≤ 624999998
    · exact cover_chunk62_sub1 x hx0' h' he
    · have hx0'' : 625000000 ≤ x := by omega
      by_cases h'' : x ≤ 627499998
      · exact cover_chunk62_sub2 x hx0'' h'' he
      · have hx0''' : 627500000 ≤ x := by omega
        exact cover_chunk62_sub3 x hx0''' hx1 he

#print axioms cover_chunk62_F6796

end LeanLab.DtRS1998.DecompF6796
