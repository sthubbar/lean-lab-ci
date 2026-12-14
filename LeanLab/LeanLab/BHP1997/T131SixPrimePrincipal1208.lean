/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeChar1208.leaf_sixPrime_principal`, on branch
claude/BHP1997-S3-01-char. The declaration `sixPrime_principal_of_leaves` has its exact
statement and is proved from two new LEAF pieces with no other gap:
- for large x and q at most a power of log x, the principal character mod q is 1 on the six
  prime count, since every prime factor is at least x to the power 0.10, so the I1 average
  against it is the average against the trivial character mod 1, EASY;
- the I1 density of the six prime count with no character, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimePrincipal1208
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

/-- LEAF: P0069 page 42, the principal character on the six prime count. Class EASY. Every
prime factor of a counted k is one of n1 to n6, each at least x to the power 0.10 by the
page 42 region, and x to the power 0.10 exceeds log x to the power A for large x; so k is
prime to q and the principal character mod q is 1 at k, as is the trivial character mod 1. -/
theorem leaf_sixPrime_principal_mod_one (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) := by
  sorry

/-- LEAF: P0069 page 42, the I1 density of the six prime count of one discarded C5 region,
with no character. Class HARD. By the prime number theorem with the de la Vallee Poussin
error for p6 in I1 divided by p1 to p5, an interval of length at least x to the power 0.15
times exp of minus 3 log x to the 1/3, and the prime sums over p1 to p5 as Riemann sums of
the polytope D, the I1 average is v over log x up to every power of log x, where v is the
integral over D of 1 over alpha1 to alpha5 times 1 minus their sum, at most the integral
over the page 42 region. -/
theorem leaf_sixPrime_trivial_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
          (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The exact statement of `T131SixPrimeChar1208.leaf_sixPrime_principal`, PROVED from the two
LEAF pieces above. -/
theorem sixPrime_principal_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨v, hv0, hvI, hT⟩ := leaf_sixPrime_trivial_density D hD hpoly
  refine ⟨v, hv0, hvI, fun A hA => ?_⟩
  obtain ⟨C, X1, h1⟩ := hT A hA
  obtain ⟨X2, h2⟩ := eventually_atTop.mp (leaf_sixPrime_principal_mod_one D hD A hA)
  refine ⟨C, max X1 X2, fun x hx q hq hqA => ?_⟩
  rw [h2 x ((le_max_right _ _).trans hx) q hq hqA]
  exact h1 x ((le_max_left _ _).trans hx)

end LeanLab.BHP1997.T131SixPrimePrincipal1208

#print axioms LeanLab.BHP1997.T131SixPrimePrincipal1208.sixPrime_principal_of_leaves
