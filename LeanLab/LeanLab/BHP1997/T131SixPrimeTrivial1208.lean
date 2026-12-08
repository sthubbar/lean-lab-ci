/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimePrincipal1208.leaf_sixPrime_trivial_density`, on branch
claude/BHP1997-S3-01-princ. The declaration `sixPrime_trivial_density_of_leaves` has its exact
statement and is proved from two new LEAF pieces with no other gap:
- the prime number theorem in the short intervals that p6 runs over, the count of primes in
  u to w against the integral of 1 over log t, with error a multiple of w over x times the
  width of I1 times any negative power of log x, a cited classical input, HARD;
- the summation over p1 to p5 as Riemann sums of the polytope D, giving the density v at most
  the page 42 integral, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeTrivial1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-- LEAF: P0069 page 42, the prime number theorem in the short intervals that p6 runs over.
Class HARD, a cited classical input. For w between x to the power 0.15 and x and u at most
w, the number of primes in u to w differs from the integral of 1 over log t from u to w by at
most C times w over x times the width of I1 times log x to the power minus A. The de la
Vallee Poussin error w exp of minus c root log w is below that bound for large x; when u is
below w times exp of minus 4 log x to the 1/3 the part below that point is bounded
trivially on both sides. -/
theorem leaf_pnt_short (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → 2 ≤ u → u ≤ w →
      |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
          ∫ t in u..w, 1 / Real.log t| ≤
        C * (w / x) * referenceWidth x * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 42, the summation over p1 to p5 for the trivial character. Class HARD.
Given the short interval prime number theorem, the I1 average of the six prime count is v
over log x up to every power of log x. Write k as m times p6; the count of p6 in I1 over m is
the width of I1 over m times 1 over log of x over m, and the sum over p1 to p5 is a Riemann
sum for the page 42 integrand over D, with v at most the page 42 integral. -/
theorem leaf_sixPrime_trivial_summation (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l)
    (hPNT : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w →
      w ≤ x → 2 ≤ u → u ≤ w →
        |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ t in u..w, 1 / Real.log t| ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
          (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The exact statement of `T131SixPrimePrincipal1208.leaf_sixPrime_trivial_density`, PROVED
from the two LEAF pieces above. -/
theorem sixPrime_trivial_density_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
          (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) :=
  leaf_sixPrime_trivial_summation D hD hpoly leaf_pnt_short

end LeanLab.BHP1997.T131SixPrimeTrivial1208

#print axioms LeanLab.BHP1997.T131SixPrimeTrivial1208.sixPrime_trivial_density_of_leaves
