/-
P0069, Baker Harman Pintz 1997, page 42 with pages 24 to 27. ROUTE BURST S3 burst-20261208,
KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeSifted1208.leaf_sixPrime_density_unsifted`, on branch
claude/BHP1997-S3-01-sifted, by the character. The declaration `sixPrime_density_of_char_leaves`
has its exact statement and is proved from two new LEAF pieces with no other gap:
- for a non principal character the I1 average of the six prime count saves every power of
  log x, by the Siegel Walfisz theorem for p6 in I1 divided by p1 to p5, HARD;
- for the principal character the I1 average is v over log x up to every power of log x, with
  v at most the page 42 integral, by the prime number theorem for p6 and Riemann sums over
  the polytope D, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeChar1208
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

/-- LEAF: P0069 page 42 with display 4.2 of page 24, the six prime count of one discarded C5
region against a non principal character. Class HARD. Writing k as m times p6 with m the
product of p1 to p5, the I1 average is a sum over m of chi of m times the chi twisted count
of primes p6 at least p5 in I1 divided by m, an interval of length at least x to the power
0.15 times exp of minus 3 log x to the 1/3; the Siegel Walfisz theorem bounds each count by
that length times exp of minus c root log x, which saves every power of log x. -/
theorem leaf_sixPrime_nonprincipal (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖referenceAverage (sixPrime D) x χ‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: P0069 page 42, the density of the six prime count of one discarded C5 region
against the principal character. Class HARD. Every prime factor exceeds q, so the principal
character is 1 on the count; the prime number theorem for p6 in I1 divided by p1 to p5 and the
prime sums over p1 to p5 as Riemann sums of the polytope D give the density v, the integral
over D of 1 over alpha1 to alpha5 times 1 minus their sum, at most the integral over the
page 42 region. -/
theorem leaf_sixPrime_principal (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The exact statement of `T131SixPrimeSifted1208.leaf_sixPrime_density_unsifted`, PROVED
from the two LEAF pieces above, since delta of chi is 1 at the principal character and 0
otherwise. -/
theorem sixPrime_density_of_char_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ReferenceDensity v (sixPrime D) := by
  obtain ⟨v, hv0, hvI, hP⟩ := leaf_sixPrime_principal D hD hpoly
  refine ⟨v, hv0, hvI, fun A hA => ?_⟩
  obtain ⟨C1, X1, h1⟩ := leaf_sixPrime_nonprincipal D hD A hA
  obtain ⟨C2, X2, h2⟩ := hP A hA
  refine ⟨max C1 C2, max (max X1 X2) 1, fun x hx' q hq hqA χ => ?_⟩
  have hx : max X1 X2 ≤ x := (le_max_left _ _).trans hx'
  have hx1 : (1 : ℝ) ≤ x := (le_max_right _ _).trans hx'
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  by_cases hχ : χ = 1
  · subst hχ
    have hd : Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by
      unfold Thm2.delta; simp
    rw [hd, one_mul]
    exact (h2 x ((le_max_right _ _).trans hx) q hq hqA).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hLA)
  · have hd : Thm2.delta χ = 0 := by
      unfold Thm2.delta; simp [hχ]
    rw [hd, zero_mul, zero_div, sub_zero]
    exact (h1 x ((le_max_left _ _).trans hx) q hq hqA χ hχ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hLA)

end LeanLab.BHP1997.T131SixPrimeChar1208

#print axioms LeanLab.BHP1997.T131SixPrimeChar1208.sixPrime_density_of_char_leaves
