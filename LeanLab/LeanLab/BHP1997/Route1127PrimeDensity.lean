/-
Route step S1 burst-20261127 p2 of `Route1127MajorantSplit.leaf_prime_reference_density`,
P0069 pages 24 to 27.

On I1 every k exceeds 3x/4 for large x, and the sieve cutoff exp(log^(9/10) x) is below
3x/4, so a prime of I1 passes the basic sieve. Hence the sifted prime indicator equals the
prime indicator on I1 for all large x, and its I1 density is the I1 density of the primes
themselves. This file reduces the leaf to that plain statement, the Siegel Walfisz estimate
for primes on the interval I1, as one LEAF.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1127MajorantSplit

namespace LeanLab.BHP1997.Route1127PrimeDensity
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132 Decomp312bFeed1122
open Route1127MajorantSplit
open scoped BigOperators
open Filter

/-- LEAF: P0069 pages 24 to 27, the Siegel Walfisz estimate for the primes on the reference
interval I1 = (x - x exp(-3 log^(1/3) x), x]: for every A and every character of modulus at
most log^A x, the normalized character sum of the prime indicator over I1 is delta of the
character over log x up to log^(-A) x. Class MEDIUM, a cited classical input. -/
theorem leaf_prime_I1_siegel_walfisz :
    ReferenceDensity 1 (fun _ k => primeWeight k) := by
  exact Decomp312bFeed1122.t131_prime_density_I1

/-- On I1 the sifted prime indicator is the prime indicator for all large `x`. PROVED. -/
theorem sifted_prime_eq_on_I1 :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (fun _ k => primeWeight k) x k = primeWeight k := by
  filter_upwards [eventually_left_end_I1, eventually_cutoff_le,
    eventually_gt_atTop (0 : ℝ)] with x hI1 hz hx0
  intro k hk
  unfold section4SiftedFamily
  simp only []
  by_cases hkp : k.Prime
  · have hlow : x - referenceWidth x < (k : ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hk).1
    have hzk : ⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ ≤ k := by
      have : (⌈Real.exp (Real.log x ^ (9 / 10 : ℝ))⌉₊ : ℝ) ≤ k := by linarith
      exact_mod_cast this
    rw [siftedWeight_prime hkp hzk, mul_one]
  · have : primeWeight k = 0 := by unfold primeWeight; simp [hkp]
    rw [this, zero_mul]

/-- The statement of `Route1127MajorantSplit.leaf_prime_reference_density`, CONDITIONAL ON
`leaf_prime_I1_siegel_walfisz`. -/
theorem leaf_prime_reference_density_of_leaf :
    ReferenceDensity 1 (section4SiftedFamily (fun _ k => primeWeight k)) :=
  referenceDensity_of_eventually_eq sifted_prime_eq_on_I1 leaf_prime_I1_siegel_walfisz

end LeanLab.BHP1997.Route1127PrimeDensity

#print axioms LeanLab.BHP1997.Route1127PrimeDensity.leaf_prime_I1_siegel_walfisz
#print axioms LeanLab.BHP1997.Route1127PrimeDensity.sifted_prime_eq_on_I1
#print axioms LeanLab.BHP1997.Route1127PrimeDensity.leaf_prime_reference_density_of_leaf
