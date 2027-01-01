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

/-- LEAF: Step 1. Every summand of the double sum is a sifting indicator, and each
sifting indicator is nonnegative, so the whole double sum is nonnegative. This is the
step that removes the absolute value on the left side. -/
theorem p04_j_upperJ_nonneg (ε x : ℝ) (m : ℕ) :
    0 ≤ upperJ ε (x ^ (11 / 20 + ε)) m := by
  sorry

/-- LEAF: Step 2. Each sifting indicator is at most 1, so the double sum is at most the
number of prime factor pairs in the range, read as a real number. -/
theorem p04_j_upperJ_le_pair_count (ε x : ℝ) (m : ℕ) :
    upperJ ε (x ^ (11 / 20 + ε)) m ≤
      ∑ p1 ∈ m.primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        (((m / p1 : ℕ).primeFactors.filter
          (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
            (p : ℝ) < (p1 : ℝ))).card : ℝ) := by
  sorry

/-- LEAF: Step 3a. The inner sum runs over prime factors of m / p1 lying below p1, and
every such prime factor is a divisor of m / p1. Since p1 divides m, every divisor of
m / p1 is a divisor of m, so the inner count is at most the divisor count of m. -/
theorem p04_j_inner_card_le_divisors (ε x : ℝ) (m p1 : ℕ) (hp1 : p1 ∈ m.primeFactors) :
    ((m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (p1 : ℝ))).card ≤ m.divisors.card := by
  sorry

/-- LEAF: Step 3b. The outer sum runs over prime factors of m in the cutoff range, and
every prime factor of m is a divisor of m, so the outer count is at most the divisor
count of m. -/
theorem p04_j_outer_card_le_divisors (ε x : ℝ) (m : ℕ) :
    (m.primeFactors.filter
      (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card ≤ m.divisors.card := by
  sorry

/-- LEAF: Step 4. The number of prime factor pairs is the sum over the outer prime
factors of the inner count. Each inner count is at most the divisor count of m and
there are at most the divisor count of m outer terms, so the total is at most the
square of the divisor count of m. -/
theorem p04_j_pair_count_le_divisors_sq (ε x : ℝ) (m : ℕ) :
    ∑ p1 ∈ m.primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
      (((m / p1 : ℕ).primeFactors.filter
        (fun p : ℕ => (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (p1 : ℝ))).card : ℝ) ≤
      (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  sorry

/-- Step 5. Assemble the three estimates: nonnegativity removes the absolute value,
the pair count bounds the double sum from above, and the pair count is at most the
square of the divisor count of m. -/
theorem p04_j_divisor_bound_one_split (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [abs_of_nonneg (p04_j_upperJ_nonneg ε x m)]
  exact le_trans (p04_j_upperJ_le_pair_count ε x m) (p04_j_pair_count_le_divisors_sq ε x m)

end LeanLab.BHP1997.DecompC165d
