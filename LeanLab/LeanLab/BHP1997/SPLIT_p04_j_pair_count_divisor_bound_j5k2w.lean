/-
Split of the prime-pair counting divisor growth bound into smaller leaves.
The sealed statement stays untouched in its own module; this new file adds a
chain of elementary counting leaves and an assembly theorem that derives the
bound from those leaves without using the target theorem.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_p04_j_printed_51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1. The absolute value of the real cast of a cardinality equals the
cardinality itself, since a cardinality cast to the reals is nonnegative. Used to
remove the absolute value on the left side of the bound. -/
theorem p04_pair_count_abs_cast_card (s : Finset ℕ) :
    |((s.card : ℕ) : ℝ)| = ((s.card : ℕ) : ℝ) :=
  abs_of_nonneg (Nat.cast_nonneg _)

/-- LEAF: Step 2. Filtering the prime factors of n by the prime-pair predicate
cannot increase the cardinality, so the count of admissible prime factors is at
most the total number of prime factors of n. -/
theorem p04_pair_count_card_le_prime_factors_card (ε : ℝ) (x : ℝ) (n : ℕ) :
    ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) ≤ (n.primeFactors.card : ℝ) := by
  exact Nat.cast_le.2 (Finset.card_filter_le _ _)

/-- LEAF: Step 3. Every prime factor of n is a divisor of n, so the number of prime
factors of n is at most the number of divisors of n. -/
theorem p04_prime_factors_card_le_divisors_card (n : ℕ) :
    (n.primeFactors.card : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
  have hsub : n.primeFactors ⊆ n.divisors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Nat.mem_divisors]
    exact ⟨hp.2.1, hp.2.2⟩
  exact Nat.cast_le.2 (Finset.card_le_card hsub)

/-- LEAF: Step 4. The real divisor count is at most the square of itself at exponent
two, since the divisor count is zero only when n is zero and is at least one
otherwise; this is the growth estimate that produces the exponent two. -/
theorem p04_divisors_card_le_rpow_two (n : ℕ) :
    ((n.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  by_cases hn : n = 0
  · subst hn
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  · have hne : n.divisors.Nonempty := Nat.nonempty_divisors.2 hn
    have hcard : 1 ≤ n.divisors.card := Finset.card_pos.2 hne
    have hd1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : ((n.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℕ) := by
      rw [pow_two]
      have hd0 : (0 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := le_trans zero_le_one hd1
      calc ((n.divisors.card : ℕ) : ℝ) = ((n.divisors.card : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((n.divisors.card : ℕ) : ℝ) * ((n.divisors.card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hd1 hd0
    have hcast : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
    rw [← hcast, Real.rpow_natCast]
    exact h2

/-- Step 5. Assemble the chain: the absolute value of the admissible prime-factor
count is the count itself, the count is at most the prime-factor count, the
prime-factor count is at most the divisor count, and the divisor count is at most
its square, so the constant one works. -/
theorem p04_j_pair_count_divisor_bound_j5k2w_split (ε : ℝ) : ∃ C : ℝ, ∀ (x : ℝ) (n : ℕ), |((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  refine ⟨1, fun x n => ?_⟩
  calc |((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)|
      = ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) :=
        p04_pair_count_abs_cast_card _
    _ ≤ (n.primeFactors.card : ℝ) :=
        p04_pair_count_card_le_prime_factors_card ε x n
    _ ≤ ((n.divisors.card : ℕ) : ℝ) :=
        p04_prime_factors_card_le_divisors_card n
    _ ≤ ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) :=
        p04_divisors_card_le_rpow_two n
    _ = 1 * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := (one_mul _).symm

end LeanLab.BHP1997.DecompC165d
