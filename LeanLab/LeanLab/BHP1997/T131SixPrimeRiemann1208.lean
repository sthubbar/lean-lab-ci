/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeTrivial1208.leaf_sixPrime_trivial_summation`, on branch
claude/BHP1997-S3-01-trivial. The declaration `sixPrime_trivial_summation_of_leaves` has its
exact statement and is proved from two new LEAF pieces with no other gap:
- the Riemann sum: log x times the sum over ordered prime 5 tuples p1 to p5 with exponents in
  D of 1 over m log of x over m, m their product, tends to v, the integral over D of 1 over
  alpha1 to alpha5 times 1 minus their sum, with error every power of log x, and v is at most
  the page 42 integral, HARD;
- the passage from the six prime count on I1 to that sum, by the short interval prime number
  theorem for p6, MEDIUM.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeRiemann1208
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

/-- P0069 page 42, the ordered prime 5 tuples p1 at most p5, each at most x, with exponents
in D, over which the page 42 integral is a Riemann sum. -/
local notation "tuples5" D:max x:max => ((Fintype.piFinset fun _ : Fin 5 => Finset.range (⌊x⌋₊ + 1)).filter
  (fun t : Fin 5 → ℕ => (∀ i, (t i).Prime) ∧ Monotone t ∧
    D (fun i : Fin 5 => Real.log (t i : ℝ) / Real.log x)))

/-- LEAF: P0069 page 42, the page 42 integral as a limit of prime sums. Class HARD. Each term
1 over m log of x over m times log x is 1 over p1 to p5 times 1 over 1 minus the sum of the
alpha i; by the prime number theorem with error for each p i, the sum over the polytope D
is the integral over D up to every power of log x; this integral v is at most the integral
over the page 42 region since the integrand is positive there. -/
theorem leaf_sixPrime_riemann (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        |Real.log x * (∑ t ∈ tuples5 D x,
            1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ)))) - v| ≤
          C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 42, from the six prime count on I1 to the prime sum. Class MEDIUM. The
I1 average of the six prime count is 1 over the width of I1 times the sum over the ordered
prime 5 tuples m of the number of primes p6 at least p5 with m p6 in I1; by the short
interval prime number theorem each count is the width over m times 1 over log of x over m
up to every power of log x, and the region keeps every p6 count in the range of that
theorem. So any v that the prime sum approaches is the density. -/
theorem leaf_sixPrime_to_riemann (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hPNT : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w →
      w ≤ x → 2 ≤ u → u ≤ w →
        |((((Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime).card : ℕ) : ℝ) -
            ∫ t in u..w, 1 / Real.log t| ≤
          C * (w / x) * referenceWidth x * Real.log x ^ (-A))
    (v : ℝ)
    (hR : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        |Real.log x * (∑ t ∈ tuples5 D x,
            1 / ((∏ i, (t i : ℝ)) * Real.log (x / ∏ i, (t i : ℝ)))) - v| ≤
          C * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
        (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The exact statement of `T131SixPrimeTrivial1208.leaf_sixPrime_trivial_summation`, PROVED
from the two LEAF pieces above. -/
theorem sixPrime_trivial_summation_of_leaves (D : (Fin 5 → ℝ) → Prop)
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
  obtain ⟨v, hv0, hvI, hR⟩ := leaf_sixPrime_riemann D hD hpoly
  exact ⟨v, hv0, hvI, leaf_sixPrime_to_riemann D hD hPNT v hR⟩

end LeanLab.BHP1997.T131SixPrimeRiemann1208

#print axioms LeanLab.BHP1997.T131SixPrimeRiemann1208.sixPrime_trivial_summation_of_leaves
