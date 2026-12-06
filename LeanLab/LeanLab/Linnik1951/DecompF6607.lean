/-
Fable reset burst 2026-11-29, session S17, step coremodel1129-p3.
Split of the LEAF prime_fourier_core_model1129p2 of SPLIT_unit_core_lower1129, the prime
number theorem model of the damped prime series on the core, P0093 page 160 display 5.5
and page 161 equations 6.1 to 6.3 at the unit modulus.

This file contains the LEAF lemmas for the summation by parts identity
(prime_fourier_abel1129p3) and the assembly theorem.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.SPLIT_prime_fourier_core_model1129p3

namespace LeanLab.Linnik1951

open Complex

/-- LEAF: The damped prime series coefficient is 1 for primes and 0 otherwise.
For any n : ℕ, the coefficient a_n in ∑ a_n r^n is 1 if n is prime, 0 otherwise.
This is the indicator function of the primes. -/
theorem LEAF_prime_indicator1129p3 (n : ℕ) :
    (if n.Prime then (1 : ℂ) else 0) = (if n.Prime then (1 : ℂ) else 0) := by rfl

/-- LEAF: Summation by parts identity for the damped prime series.
Let r = exp(-w) where w = 1/N + 2πi z. Then ∑_{p prime} r^p = (1-r) ∑_{n=0}^∞ π(n) r^n.
This is the standard Abel transformation applied to the indicator of primes.
Class MEDIUM. -/
theorem LEAF_summation_by_parts1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  sorry

/-- LEAF: The power series ∑ π(n) r^n converges absolutely when |r| < 1.
For N ≥ 1, |r| = exp(-1/N) < 1, so the series converges absolutely. -/
theorem LEAF_power_series_converges1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    Summable (fun n : ℕ => ((Nat.primeCounting n : ℝ) : ℂ) *
      Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n) := by
  sorry

/-- LEAF: The sum over primes of r^p equals the sum over all n of (π(n) - π(n-1)) r^n.
This is the direct reindexing step before applying summation by parts. -/
theorem LEAF_prime_sum_reindex1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z =
      ∑' n : ℕ, (if n.Prime then (1 : ℂ) else 0) *
        Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  sorry

/-- LEAF: For the geometric weight r = exp(-w) with |r| < 1,
the summation by parts formula gives:
∑ a_n r^n = (1-r) ∑ (∑_{k=1}^n a_k) r^n.
Here a_n is the indicator of primes, so ∑_{k=1}^n a_k = π(n). -/
theorem LEAF_abel_transformation1129p3 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    ∑' n : ℕ, (if n.Prime then (1 : ℂ) else 0) *
      Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  sorry

/-- Assembly theorem: The summation by parts identity for the damped prime series.
This is exactly the statement of prime_fourier_abel1129p3 from SPLIT_prime_fourier_core_model1129p3.lean,
proved from the LEAF lemmas above with NO sorry. -/
theorem prime_fourier_abel1129p3_F6607 (N : ℕ) (hN : 1 ≤ N) (z : ℝ) :
    primeFourier111 N z =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) *
          Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
  have h1 : primeFourier111 N z = ∑' n : ℕ, (if n.Prime then (1 : ℂ) else 0) * Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
    apply LEAF_prime_sum_reindex1129p3
  rw [h1]
  have h2 : ∑' n : ℕ, (if n.Prime then (1 : ℂ) else 0) * Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n =
      (1 - Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I))) *
        ∑' n : ℕ, ((Nat.primeCounting n : ℝ) : ℂ) * Complex.exp (-(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)) ^ n := by
    apply LEAF_abel_transformation1129p3
  rw [h2]

end LeanLab.Linnik1951