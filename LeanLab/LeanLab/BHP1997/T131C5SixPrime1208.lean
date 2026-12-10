/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131DiscardedSplit1208.leaf_discarded_c5_density`, on branch
claude/BHP1997-S3-01. The declaration `c5_density_of_leaves` below has its exact statement
and is proved from two new LEAF pieces with no other gap:
- on I1 for large x, a discarded C5 sum with the Lemma 28 cutoffs counts the ordered six
  prime products p1 at most p6 with exponents of p1 to p5 in the region, page 42, the
  sentence before the integral display, EASY;
- the I1 density of that six prime count is at most the page 42 integral, the prime number
  theorem with the Siegel Walfisz error in p6, HARD.
This file does not import the split file, so that it can merge on its own; the statement is
written with the same two notations.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.T131C5SixPrimeEq1208

namespace LeanLab.BHP1997.T131C5SixPrime1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208. -/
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

/-- LEAF: P0069 page 42, the sentence before the integral display: in a discarded C5 with
n1 n2 n3 at least x to the power 0.46, n6 is prime. Class EASY. For k in I1 and large x the
region gives n1 to n5 prime and ordered, alpha5 above 0.15 and 1 minus the sum of the
alpha i below 0.18, so n6 is at least 2, at most x to the power 0.18 and below n5 squared;
psi of n6 and n5 then makes n6 prime. So minus the Buchstab sum, a sum of products of psi
values, counts the six prime tuples. -/
theorem leaf_c5_sum_eq_sixPrime_on_I1 (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      -buchstabSum 5 D c5Cut x k = (sixPrime D) x k := by
  exact LeanLab.BHP1997.T131C5SixPrimeEq1208.c5_sum_eq_sixPrime_on_I1 D hD

/-- LEAF: P0069 page 42, the density of the six prime count of one discarded C5 region.
Class HARD. Summing the prime count of p6 over the short interval I1 divided by p1 to p5,
by the prime number theorem with the Siegel Walfisz error, which is far below the width
of I1 times any power of log x, and then the prime sums over p1 to p5 as Riemann sums of
the polytope D, gives density the integral over D of 1 over alpha1 to alpha5 times 1 minus
their sum, at most the integral over the page 42 region. -/
theorem leaf_sixPrime_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (sixPrime D)) := by
  sorry

/-- Agreement on I1 for all large `x` transfers the reference density. PROVED, verbatim
transplant of `Decomp312bFeed1122.t131_referenceDensity_of_eventually_eq`, whose file is not
imported. -/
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

/-- The exact statement of `T131DiscardedSplit1208.leaf_discarded_c5_density`, PROVED from
the two LEAF pieces above. -/
theorem c5_density_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (section4SiftedFamily (fun x k => -buchstabSum 5 D c5Cut x k)) := by
  obtain ⟨v, hv0, hvI, hvd⟩ := leaf_sixPrime_density D hD hpoly
  refine ⟨v, hv0, hvI, referenceDensity_of_eventually_eq ?_ hvd⟩
  filter_upwards [leaf_c5_sum_eq_sixPrime_on_I1 D hD] with x hx k hk
  unfold section4SiftedFamily
  simp only []
  rw [hx k hk]

end LeanLab.BHP1997.T131C5SixPrime1208

#print axioms LeanLab.BHP1997.T131C5SixPrime1208.referenceDensity_of_eventually_eq
#print axioms LeanLab.BHP1997.T131C5SixPrime1208.c5_density_of_leaves
