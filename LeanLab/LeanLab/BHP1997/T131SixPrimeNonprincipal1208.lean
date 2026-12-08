/-
P0069, Baker Harman Pintz 1997, page 42 with display 4.2 of page 24. ROUTE BURST S3
burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeChar1208.leaf_sixPrime_nonprincipal`, on branch
claude/BHP1997-S3-01-char. The declaration `sixPrime_nonprincipal_of_leaves` has its exact
statement and is proved from two new LEAF pieces with no other gap:
- the Siegel Walfisz theorem for primes twisted by a non principal character in an interval
  ending at w between x to the power 0.15 and x, with error a multiple of w over x times the
  width of I1 times any negative power of log x, a cited classical input, HARD, close to
  `LeanLab.PNTPort.PsiChi.siegelWalfisz` and `Decomp312bFeed1122.t131_theta_window`;
- the elementary summation: writing k as m times p6, with m the product of p1 to p5, the I1
  average is a sum over m of chi of m times a twisted prime sum over I1 divided by m, and the
  sum of 1 over m over the region is bounded, MEDIUM.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeNonprincipal1208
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

/-- LEAF: P0069 page 24, display 4.2 for the primes, the Siegel Walfisz theorem in the short
intervals that p6 runs over. Class HARD, a cited classical input. For q at most log x to the
power A and a non principal character chi mod q, the sum of chi of p over primes p in u to w,
with w between x to the power 0.15 and x, is at most C times w over x times the width of I1
times log x to the power minus A. The Siegel Walfisz error w exp of minus c root log w is
below that bound for large x, since root log x outgrows 3 log x to the 1/3 plus A log log x;
when u is below w times exp of minus 4 log x to the 1/3 the part below that point is
bounded trivially. -/
theorem leaf_siegelWalfisz_short (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
        ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 42, the summation over p1 to p5 for a non principal character. Class
MEDIUM. Given the short interval Siegel Walfisz bound for every exponent, the I1 average of
the six prime count against chi saves every power of log x: the average is 1 over the width
of I1 times a sum over the products m of p1 to p5, with exponents in D, of chi of m times the
twisted sum over primes p6 at least p5 with m p6 in I1; each p6 runs over an interval ending
at x over m, which lies between x to the power 0.15 and x, so the bound gives C over m times
the width times log x to the power minus A, and the sum of 1 over m over D is bounded since
every p i lies between x to the power 0.10 and x to the power 0.18. -/
theorem leaf_sixPrime_nonprincipal_summation (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (sixPrime D) x χ‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The exact statement of `T131SixPrimeChar1208.leaf_sixPrime_nonprincipal`, PROVED from the
two LEAF pieces above. -/
theorem sixPrime_nonprincipal_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (sixPrime D) x χ‖ ≤ C * Real.log x ^ (-A) :=
  leaf_sixPrime_nonprincipal_summation D hD leaf_siegelWalfisz_short

end LeanLab.BHP1997.T131SixPrimeNonprincipal1208

#print axioms LeanLab.BHP1997.T131SixPrimeNonprincipal1208.sixPrime_nonprincipal_of_leaves
