/-
P0069, Baker Harman Pintz 1997, pages 25 to 27 and 42. ROUTE BURST S3 burst-20261208, KEEP
GOING after S3-01.

Split of the HARD LEAF `T131C5SixPrime1208.leaf_sixPrime_density`, on branch
claude/BHP1997-S3-01-sixprime. The declaration `sixPrime_density_of_leaves` below has its exact
statement and is proved from two new LEAF pieces with no other gap:
- the basic sieve weight of pages 25 to 27, psi at exp of log x to the 9/10, is 1 on the six
  prime count on I1 for large x, since every prime factor is at least x to the power 0.10,
  EASY;
- the I1 density of the six prime count itself, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131SixPrimeSiftedEq1208
import LeanLab.BHP1997.T131SixPrimeChar1208
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.T131SixPrimeChar1208
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.T131SixPrimeSiftedEq1208

namespace LeanLab.BHP1997.T131SixPrimeSifted1208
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

/-- LEAF: P0069 pages 25 to 27 and 42, the basic sieve weight on the discarded C5 count.
Class EASY. A nonzero count on k has k a product of six primes n1 to n6, each at least
x to the power 0.10 since the page 42 region gives every alpha i at least 0.10 and n6 is at
least n5; for log x at least 10 to the 10, x to the power 0.10 is at least exp of log x to
the 9/10, so k passes the sieve and the weight is 1. -/
theorem leaf_sixPrime_sifted_eq_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      section4SiftedFamily (sixPrime D) x k = (sixPrime D) x k := by
  exact T131SixPrimeSiftedEq1208.sixPrime_sifted_eq_on_I1 D hD

/-- LEAF: P0069 page 42, the I1 density of the six prime count of one discarded C5 region,
before sieving. Class HARD. By the prime number theorem with the Siegel Walfisz error for
p6 in I1 divided by p1 to p5, far below the width of I1 times any power of log x, and the
prime sums over p1 to p5 as Riemann sums of the polytope D, the density is the integral
over D of 1 over alpha1 to alpha5 times 1 minus their sum, at most the integral over the
page 42 region. -/
theorem leaf_sixPrime_density_unsifted (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (sixPrime D) := by
  exact T131SixPrimeChar1208.sixPrime_density_of_char_leaves D hD hpoly

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED, verbatim
transplant of `Decomp312bFeed1122.t131_referenceDensity_of_eventually_eq`. -/
theorem referenceDensity_of_eventually_eq {u : ℝ} {a b : ℝ → ℕ → ℝ}
    (h : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      b x k = a x k)
    (ha : ReferenceDensity u a) : ReferenceDensity u b := by
  intro A hA
  obtain ⟨X, hX⟩ := eventually_atTop.mp h
  obtain ⟨C, X', hC⟩ := ha A hA
  refine ⟨C, max X X', fun x hx q hq hqA χ => ?_⟩
  have heq : referenceAverage b x χ = referenceAverage a x χ := by
    unfold referenceAverage
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  rw [heq]
  exact hC x (le_trans (le_max_right _ _) hx) q hq hqA χ

/-- The exact statement of `T131C5SixPrime1208.leaf_sixPrime_density`, PROVED from the two
LEAF pieces above. -/
theorem sixPrime_density_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (sixPrime D)) := by
  obtain ⟨v, hv0, hvI, hvd⟩ := leaf_sixPrime_density_unsifted D hD hpoly
  exact ⟨v, hv0, hvI, referenceDensity_of_eventually_eq (leaf_sixPrime_sifted_eq_on_I1 D hD) hvd⟩

end LeanLab.BHP1997.T131SixPrimeSifted1208

#print axioms LeanLab.BHP1997.T131SixPrimeSifted1208.referenceDensity_of_eventually_eq
#print axioms LeanLab.BHP1997.T131SixPrimeSifted1208.sixPrime_density_of_leaves
