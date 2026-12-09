/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the MEDIUM LEAF `T131P6Interval1208.leaf_twisted_interval_sum`, on branch
claude/BHP1997-S3-01-interval. The declaration `twisted_interval_sum_of_leaves` has its exact
statement and is proved by the triangle inequality, the bound 1 for the norm of a Dirichlet
character, and two new LEAF pieces:
- the per tuple bound from the short interval Siegel Walfisz theorem, MEDIUM;
- the bound of the sum of 1 over m over the tuples by a constant times log x, EASY.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131P6PerTuple1208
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

/-- LEAF: P0069 page 42, the per tuple twisted bound. Class MEDIUM. For a tuple with product m
the primes run over an integer interval ending at the floor of x over m, at least x to the 1
over 6 in the region; the short interval Siegel Walfisz bound at exponent A plus 1, with w the
floor of x over m, gives C times 1 over m times the width times log x to the power minus A
minus 1. -/
theorem leaf_twisted_per_tuple (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ t ∈ tuples5 D x, ‖∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * (1 / ∏ i, (t i : ℝ)) * referenceWidth x * Real.log x ^ (-(A + 1)) := by
  sorry

/-- LEAF: P0069 page 42, the reciprocal sum over the tuples. Class EASY. The sum of 1 over m
over ordered prime 5 tuples with each p i at most x is at most the fifth power of the sum of 1
over p for p at most x, which by the elementary Mertens bound is at most a constant times log
log x to the fifth, below a constant times log x. -/
theorem leaf_tuples5_recip_sum (D : (Fin 5 → ℝ) → Prop) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      ∑ t ∈ tuples5 D x, 1 / ∏ i, (t i : ℝ) ≤ C * Real.log x := by
  sorry

/-- P0069 page 42, the exact statement of `T131P6Interval1208.leaf_twisted_interval_sum`, proved
from the two LEAF pieces above. -/
theorem twisted_interval_sum_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hSW : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ u w : ℝ, x ^ (0.15 : ℝ) ≤ w → w ≤ x → u ≤ w →
          ‖∑ p ∈ (Finset.Ioc ⌊u⌋₊ ⌊w⌋₊).filter Nat.Prime, χ (p : ZMod q)‖ ≤
            C * (w / x) * referenceWidth x * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ t ∈ tuples5 D x, χ ((∏ i, t i : ℕ) : ZMod q) *
            ∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C * referenceWidth x * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, X1, h1⟩ := leaf_twisted_per_tuple D hD hSW A hA
  obtain ⟨C2, X2, h2⟩ := leaf_tuples5_recip_sum D
  refine ⟨max C1 0 * C2, max (max X1 X2) 3, fun x hx q hq hqA χ hχ => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hx2 : X2 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hw : 0 < referenceWidth x := by unfold referenceWidth; positivity
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  set w := referenceWidth x
  set L := Real.log x
  have hK : 0 ≤ max C1 0 * w * L ^ (-(A + 1)) := by positivity
  calc _ ≤ ∑ t ∈ tuples5 D x, ‖χ ((∏ i, t i : ℕ) : ZMod q) *
          ∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ tuples5 D x, max C1 0 * w * L ^ (-(A + 1)) * (1 / ∏ i, (t i : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [norm_mul]
        have hc := DirichletCharacter.norm_le_one χ ((∏ i, t i : ℕ) : ZMod q)
        have hb := h1 x hx1 q hq hqA χ hχ t ht
        have hm : 0 ≤ 1 / ∏ i, (t i : ℝ) := by positivity
        have hs := norm_nonneg (∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q))
        have hC : C1 * (1 / ∏ i, (t i : ℝ)) * w * L ^ (-(A + 1)) ≤
            max C1 0 * w * L ^ (-(A + 1)) * (1 / ∏ i, (t i : ℝ)) := by
          have : 0 ≤ (1 / ∏ i, (t i : ℝ)) * w * L ^ (-(A + 1)) := by positivity
          nlinarith [le_max_left C1 0]
        calc _ ≤ 1 * ‖∑ p ∈ (Finset.Ioc (max (t 4 - 1) (⌊x - referenceWidth x⌋₊ / ∏ i, t i)) (⌊x⌋₊ / ∏ i, t i)).filter Nat.Prime, χ (p : ZMod q)‖ :=
              mul_le_mul_of_nonneg_right hc hs
          _ ≤ _ := by linarith
    _ = max C1 0 * w * L ^ (-(A + 1)) * ∑ t ∈ tuples5 D x, 1 / ∏ i, (t i : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ max C1 0 * w * L ^ (-(A + 1)) * (C2 * L) := mul_le_mul_of_nonneg_left (h2 x hx2) hK
    _ = max C1 0 * C2 * w * (L ^ (-(A + 1)) * L) := by ring
    _ = max C1 0 * C2 * w * L ^ (-A) := by
        rw [show L ^ (-(A + 1)) * L = L ^ (-A) by
          rw [Real.rpow_neg hL.le, Real.rpow_neg hL.le, Real.rpow_add_one hL.ne']
          field_simp]

end LeanLab.BHP1997.T131P6PerTuple1208

#print axioms LeanLab.BHP1997.T131P6PerTuple1208.twisted_interval_sum_of_leaves
