/-
AGY task131 route step for `leaf_upper_sifted_tapered` in
LeanLab.BHP1997.Decomp312bFeed1122UpperSupply, P0069 Section 4, pages 24 to 27 and 41 to 42.

The two LEAF statements below are those of Route1127MajorantSplit, with the page 42 taper
written inline as the Mathlib `ContDiffBump` centred at 9/8 with inner radius 3/8 and outer
radius 1/2, equal to 1 on [3/4, 3/2] and supported in (5/8, 13/8). It is the same bump as
`upperTaperBump` of SPLIT_leaf_upper_sifted_tapered, which imports the target file, so it
cannot be reused there. Decomp312bFeed1122UpperSupply imports this file and proves
`leaf_upper_sifted_tapered` from these two leaves with no other sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a

namespace LeanLab.BHP1997.Decomp312bFeed1122
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open scoped BigOperators

/-- LEAF, ROUTE STEP AGY task131: P0069 pages 41 and 42, the discarded regions of the
seven step Buchstab upper construction, Lemma 17 c, Lemma 28 and the page 42 density
count, with display 4.1 of page 24 for the tapered kept family by Theorem 4 and Lemmas 10,
12 to 17. Class HARD. It gives a nonnegative excess `D` with a linear divisor bound, I1
density `v` below 0.0001, and 4.1 for the taper times the sifted family of
`primeWeight + D`. Same statement as Route1127MajorantSplit.leaf_upper_discarded_excess. -/
theorem t131_leaf_upper_discarded_excess (h4 : Thm4.Theorem4Paper) (ε : ℝ) (hε : 0 < ε)
    (hε10 : ε ≤ 1 / 10) :
    ∃ (v : ℝ) (D : ℝ → ℕ → ℝ),
      0 ≤ v ∧ v < 0.0001 ∧
      (∀ x k, 0 ≤ D x k) ∧
      (∃ C : ℝ, ∀ x k, |D x k| ≤ C * ((k.divisors.card : ℕ) : ℝ)) ∧
      ReferenceDensity v (section4SiftedFamily D) ∧
      MeanValue41 ε (fun x k =>
        (⟨3 / 8, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (9 / 8 : ℝ)) ((k : ℝ) / x) *
        section4SiftedFamily (fun x k => primeWeight k + D x k) x k) := by
  sorry

/-- LEAF, ROUTE STEP AGY task131: P0069 pages 24 to 27, the I1 density of the primes, the
Siegel Walfisz theorem on the reference interval I1 of length x exp(-3 log^(1/3) x), with
the principal character counted by delta. Class MEDIUM, a cited classical input. Same
statement as Route1127MajorantSplit.leaf_prime_reference_density. -/
theorem t131_leaf_prime_reference_density :
    ReferenceDensity 1 (section4SiftedFamily (fun _ k => primeWeight k)) := by
  sorry

end LeanLab.BHP1997.Decomp312bFeed1122
