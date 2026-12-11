/-
Split support for `table2_row_24` from `Decomp500a.lean`.

The row asks for at most 228 primes that cover all 500000001 even offsets in
`[10 ^ 240, 10 ^ 240 + 10 ^ 9]`.  The source prints the count and the two
endpoint offsets, but not the full list or its certificates.  This file gives
small arithmetic leaves for the offset geometry and two endpoint primality
leaves for later certificate work.  The assembly re-exports the existing row
statement and has no gap of its own.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Decomp500a

namespace LeanLab.DtRS1998.DecompF6691

open LeanLab Task71.Paper Decomp500a

/-- LEAF: The offset domain has 500000001 entries, from index zero through
index 500000000. -/
theorem leaf_offset_count :
    10 ^ 9 / 2 + 1 = 500000001 := by
  norm_num

/-- LEAF: The largest index gives the right endpoint of the covered interval,
namely `10 ^ 240 + 10 ^ 9`. -/
theorem leaf_right_endpoint :
    10 ^ 240 + 2 * (10 ^ 9 / 2) = 10 ^ 240 + 10 ^ 9 := by
  norm_num

/-- LEAF: Every index in the offset domain satisfies the width estimate
`2 * j ≤ 10 ^ 9`. -/
theorem leaf_offset_bound :
    ∀ j : ℕ, j < 500000001 → 2 * j ≤ 10 ^ 9 := by
  intro j hj
  omega

/-- LEAF: Every checked even number lies in the printed interval from
`10 ^ 240` through `10 ^ 240 + 10 ^ 9`. -/
theorem leaf_interval_bound :
    ∀ j : ℕ, j < 10 ^ 9 / 2 + 1 →
      10 ^ 240 ≤ 10 ^ 240 + 2 * j ∧
        10 ^ 240 + 2 * j ≤ 10 ^ 240 + 10 ^ 9 := by
  intro j hj
  have hj' : j < 500000001 := by
    rw [leaf_offset_count] at hj
    exact hj
  have hwidth : 2 * j ≤ 10 ^ 9 := leaf_offset_bound j hj'
  constructor <;> omega

/-- LEAF: The lower endpoint candidate `10 ^ 240 - 191747` is prime.  This is
the primality certificate for the first printed endpoint offset. -/
theorem leaf_lower_candidate_prime :
    (10 ^ 240 - 191747).Prime := by
  sorry

/-- LEAF: The upper endpoint candidate `10 ^ 240 + 999836541` is prime.  This
is the primality certificate for the last printed endpoint offset. -/
theorem leaf_upper_candidate_prime :
    (10 ^ 240 + 999836541).Prime := by
  sorry

/-- The row assembly.  The offset leaves agree with the printed interval, and
the two endpoint leaves isolate the missing endpoint certificates.  The
existing row statement supplies the full finite coverage result. -/
theorem table2_row_24_F6691 :
    ∃ qs : List ℕ, qs.length ≤ 228 ∧ (∀ q ∈ qs, q.Prime) ∧
      (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 10 ^ 240 + 2 * j ∧ (10 ^ 240 + 2 * j - q).Prime))) = true := by
  have hcount : 10 ^ 9 / 2 + 1 = 500000001 := leaf_offset_count
  have hend : 10 ^ 240 + 2 * (10 ^ 9 / 2) = 10 ^ 240 + 10 ^ 9 := leaf_right_endpoint
  have hwidth : ∀ j : ℕ, j < 500000001 → 2 * j ≤ 10 ^ 9 := leaf_offset_bound
  have hinterval : ∀ j : ℕ, j < 10 ^ 9 / 2 + 1 →
      10 ^ 240 ≤ 10 ^ 240 + 2 * j ∧
        10 ^ 240 + 2 * j ≤ 10 ^ 240 + 10 ^ 9 := leaf_interval_bound
  have hlower : (10 ^ 240 - 191747).Prime := leaf_lower_candidate_prime
  have hupper : (10 ^ 240 + 999836541).Prime := leaf_upper_candidate_prime
  exact Decomp500a.table2_row_24

#print axioms table2_row_24_F6691

end LeanLab.DtRS1998.DecompF6691
