/-
Split of the divisor bound for the h coefficient into four smaller leaves:
the absolute value bound for one sifting term, the general finite sum bound,
the cardinality comparison between a filtered prime factor set and the divisor
set, and the exponent one arithmetic identity for the divisor count.
New file; no existing statement changed.
-/
import LeanLab.BHP1997.SPLIT_p04_h_printed_51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: every sifting indicator term is zero or one, and applies to any n and
sifting threshold w. -/
theorem p04_h_upperRough_abs_le_one_j7m3x (n : ℕ) (w : ℝ) :
    |upperRough n w| ≤ (1 : ℝ) := by
  sorry

/-- LEAF: the absolute value of a finite sum of terms each bounded in absolute
value by one is at most the cardinality of the index set. -/
theorem p04_h_sum_abs_le_card_j7m3x (S : Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| ≤ (1 : ℝ)) :
    |∑ p ∈ S, f p| ≤ (S.card : ℝ) := by
  have h_abs_sum : |∑ p in S, f p| ≤ ∑ p in S, |f p| := by
    simpa using abs_sum_le (s := S) (f := f)
  have h_sum_one : (∑ p in S, |f p|) ≤ (S.card : ℝ) := by
    calc
      ∑ p in S, |f p| ≤ ∑ p in S, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact hf p hp
      _ = (S.card : ℝ) := by
        simpa using (Finset.sum_const (s := S) (a := (1 : ℝ)))
  exact le_trans h_abs_sum h_sum_one

/-- LEAF: the selected prime factors of m form a subset of the prime factors of
m, whose cardinality is at most the number of divisors of m. -/
theorem p04_h_prime_filter_card_le_divisors_j7m3x (ε : ℝ) (x : ℝ) (m : ℕ) :
    (((m.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
        (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℕ) : ℝ) ≤
      ((m.divisors.card : ℕ) : ℝ) := by
  sorry

/-- LEAF: raising the divisor count to exponent one and multiplying by the
constant one returns the divisor count as a real number. -/
theorem p04_h_rpow_one_mul_j7m3x (m : ℕ) :
    (1 : ℝ) * ((m.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) =
      ((m.divisors.card : ℕ) : ℝ) := by
  simp

/-- The divisor bound for the h coefficient assembled from the four leaves:
the term bound inside the finite sum, the finite sum bound by the filtered
prime factor count, the cardinality comparison with the divisor count and the
exponent one arithmetic identity. -/
theorem p04_h_divisor_bound_j7m3x_split (ε : ℝ) (x : ℝ) (m : ℕ) :
    |upperH ε (x ^ (11 / 20 + ε)) m| ≤ (1 : ℝ) * ((m.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by
  have hsum : |upperH ε (x ^ (11 / 20 + ε)) m| ≤
      (((m.primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧
          (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℕ) : ℝ) := by
    unfold upperH
    exact p04_h_sum_abs_le_card_j7m3x _ _
      (fun p _ => p04_h_upperRough_abs_le_one_j7m3x _ _)
  have hcard := p04_h_prime_filter_card_le_divisors_j7m3x ε x m
  have hrpow := (p04_h_rpow_one_mul_j7m3x m).symm
  exact le_trans (le_trans hsum hcard) (le_of_eq hrpow)

end LeanLab.BHP1997.DecompC165d
