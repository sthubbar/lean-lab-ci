/-
Split of the j coefficient window estimate into smaller leaves.
The original statement stays untouched in P04PrintedScaleJ; this file adds the leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleJ

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- Private helper. A sifting indicator is at most 1, since the definition takes the
values 0 and 1. Used to bound each term of the double sum by the unit. -/
private theorem upperRough_le_one_split (n : ℕ) (w : ℝ) : upperRough n w ≤ 1 := by
  unfold upperRough
  split_ifs <;> norm_num

/-- Step 5. Assemble the three estimates: nonnegativity removes the absolute value,
the pair count bounds the double sum from above, and the pair count is at most the
square of the divisor count of m. -/
theorem p04_j_divisor_bound_one_split (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [abs_of_nonneg (p04_j_upperJ_nonneg ε x m)]
  exact le_trans (p04_j_upperJ_le_pair_count ε x m) (p04_j_pair_count_le_divisors_sq ε x m)

end LeanLab.BHP1997.DecompC165d
