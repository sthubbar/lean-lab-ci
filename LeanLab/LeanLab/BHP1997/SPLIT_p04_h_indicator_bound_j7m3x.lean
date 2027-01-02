import LeanLab.BHP1997.SPLIT_p04_h_printed_51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the absolute value of the zero-one indicator of the prime and interval condition is at most one. -/
theorem p04_h_indicator_abs_le_one_j7m3x {ε : ℝ} (x : ℝ) (n : ℕ) :
    |(if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
        (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0)| ≤ 1 := by
  by_cases h :
      n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
        (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
  · simp [h]
  · simp [h]

/-- LEAF: raising the cardinality of the divisor set to the real exponent zero gives one. -/
theorem p04_h_divisor_card_rpow_zero_j7m3x (n : ℕ) :
    ((n.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) = 1 := by
  simpa using Real.rpow_zero ((n.divisors.card : ℕ) : ℝ)

/-- The indicator bound reassembled from the two leaves: the zero-one indicator has absolute value at most one, and the divisor cardinality raised to the real exponent zero is one. -/
theorem p04_h_indicator_bound_j7m3x_split {ε : ℝ} (x : ℝ) (n : ℕ) :
    |(if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
        (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0)| ≤
      (1 : ℝ) * ((n.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) := by
  have h1 : |(if n.Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (n : ℝ) ∧
      (n : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then (1 : ℝ) else 0)| ≤ 1 :=
    p04_h_indicator_abs_le_one_j7m3x x n
  have h2 : ((n.divisors.card : ℕ) : ℝ) ^ (0 : ℝ) = 1 :=
    p04_h_divisor_card_rpow_zero_j7m3x n
  rw [h2, mul_one]
  exact h1

end LeanLab.BHP1997.DecompC165d
