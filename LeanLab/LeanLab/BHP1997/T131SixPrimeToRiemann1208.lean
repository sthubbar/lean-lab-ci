/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the MEDIUM LEAF `T131SixPrimeRiemann1208.leaf_sixPrime_to_riemann`, on branch
claude/BHP1997-S3-01-riemann. The declaration `sixPrime_to_riemann_of_leaves` has its exact
statement and is proved from two new LEAF pieces with no other gap:
- the count swap: the sum over k in I1 of the six prime count equals the sum over ordered
  prime 5 tuples with exponents in D of the number of primes p6 at least p5 with m p6 in I1,
  m the tuple product, EASY;
- the asymptotic step: by the short interval prime number theorem for p6 and the prime sum
  limit, that weighted count over the width of I1 is v over log x up to every power of
  log x, MEDIUM.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimeToRiemann1208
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

/-- P0069 page 42, the primes p6 at least p5 that complete the 5 tuple t to a product in I1. -/
local notation "p6set" t:max x:max => ((Finset.range (⌊x⌋₊ + 1)).filter (fun p : ℕ =>
  p.Prime ∧ t 4 ≤ p ∧ (∏ i, t i) * p ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊))

/-- LEAF: P0069 page 42, the count swap behind the page 42 integral. Class EASY. A six prime
tuple n with product k in I1 is the 5 tuple of its first five entries, sorted since D lies in
the ordered region and log x is positive, followed by the prime n6 at least n5 with the
product in I1; the map is a bijection. -/
theorem leaf_sixPrime_count_swap (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (x : ℝ) (hx : 2 ≤ x) :
    ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k =
      ∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ) := by
  sorry

/-- LEAF: P0069 page 42, the asymptotic step for p6. Class MEDIUM. For a fixed tuple with
product m the count of p6 is the number of primes in an interval of length the I1 width over
m, which by the short interval prime number theorem is that length times 1 over log of x over
m; summing over tuples and using the prime sum limit gives v over log x. -/
theorem leaf_sixPrime_count_asymptotic (D : (Fin 5 → ℝ) → Prop)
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
      |(∑ t ∈ tuples5 D x, (((p6set t x).card : ℕ) : ℝ)) / referenceWidth x -
        v / Real.log x| ≤ C * Real.log x ^ (-A) := by
  sorry

/-- The principal character mod 1 is 1 at every k, so the I1 average is the real sum over the
width, cast to the complex numbers. -/
theorem referenceAverage_mod_one (a : ℝ → ℕ → ℝ) (x : ℝ) :
    referenceAverage a x (1 : DirichletCharacter ℂ 1) =
      (((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, a x k) / referenceWidth x : ℝ) : ℂ) := by
  unfold referenceAverage
  have h1 : ∀ k : ℕ, (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := fun k =>
    MulChar.one_apply (isUnit_of_subsingleton _)
  simp only [h1, mul_one, Complex.ofReal_div, Complex.ofReal_sum]

/-- P0069 page 42, the exact statement of `T131SixPrimeRiemann1208.leaf_sixPrime_to_riemann`,
proved from the two LEAF pieces above. -/
theorem sixPrime_to_riemann_of_leaves (D : (Fin 5 → ℝ) → Prop)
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
  intro A hA
  obtain ⟨C, X, h⟩ := leaf_sixPrime_count_asymptotic D hD hPNT v hR A hA
  refine ⟨C, max X 2, fun x hx => ?_⟩
  rw [referenceAverage_mod_one, leaf_sixPrime_count_swap D hD x (le_of_max_le_right hx),
    ← Complex.ofReal_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h x (le_of_max_le_left hx)

end LeanLab.BHP1997.T131SixPrimeToRiemann1208

#print axioms LeanLab.BHP1997.T131SixPrimeToRiemann1208.sixPrime_to_riemann_of_leaves
