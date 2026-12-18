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
import LeanLab.BHP1997.LowerBuchstab860

namespace LeanLab.BHP1997.Route1127PrimeDensity
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132 Decomp312bFeed1122
open Route1127MajorantSplit
open scoped BigOperators
open Filter

/-- The statement of the sifted prime reference density of P0069 page 33. -/
theorem leaf_prime_reference_density_of_leaf :
    ReferenceDensity 1 (section4SiftedFamily (fun _ k => primeWeight k)) :=
  referenceDensity_of_eventually_eq sifted_prime_eq_on_I1 leaf_prime_I1_siegel_walfisz

/-- P0069 pages 24 and 33. The top sieve has the prime reference density. -/
theorem lowerRho_referenceDensity_one :
    ReferenceDensity 1 MinorantDefs1208.lowerRho :=
  LowerSupply795.lowerRho_referenceDensity_of_prime leaf_prime_I1_siegel_walfisz

end LeanLab.BHP1997.Route1127PrimeDensity

#print axioms LeanLab.BHP1997.Route1127PrimeDensity.leaf_prime_I1_siegel_walfisz
#print axioms LeanLab.BHP1997.Route1127PrimeDensity.sifted_prime_eq_on_I1
#print axioms LeanLab.BHP1997.Route1127PrimeDensity.leaf_prime_reference_density_of_leaf
