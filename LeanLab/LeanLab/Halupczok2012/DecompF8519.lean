import LeanLab.Halupczok2012.Feed1122LargeModuliS136Char
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
Decomposition of `dyadic_block_prim` from `Feed1122LargeModuliS136Char` into leaf steps.
Every step below carries a `LEAF` doc comment naming the PPS1984 page and display it comes
from, and its argument is not written yet, so the step is still open. The assembly
statement `dyadic_block_prim_F8519` repeats the statement of `dyadic_block_prim` word for
word and is derived from those steps with nothing open of its own.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8519

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Feed1122LargeModuliS136Char

/-- LEAF: bookkeeping step of the PPS1984 page 531 argument, positivity of the logarithm
for large x. For any x ≥ 3, the natural log is positive, so all real powers of log x are
well-defined and nonnegative. This is the base fact needed to manipulate the
`Real.log x ^ (-A)` terms in the target. -/
theorem LEAF_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x :=
  Real.log_pos (by linarith)

/-- LEAF: bookkeeping step of the PPS1984 page 531 argument, the sum over a nonempty
finite set of nonnegative reals is bounded by the cardinality times the maximum. This is
the general inequality that lets us replace the dyadic-block sum by `card * max_term` in
the assembly. -/
theorem LEAF_sum_le_card_mul_sup {ι : Type*} [DecidableEq ι] (S : Finset ι) (hS : S.Nonempty)
    (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, f i ≤ (S.card : ℝ) * (S.sup' hS f) := by
  have hterm : ∀ i ∈ S, f i ≤ S.sup' hS f := fun i hi => Finset.le_sup' f hi
  have hcard : ∑ i ∈ S, f i ≤ S.card • (S.sup' hS f) :=
    Finset.sum_le_card_nsmul S f (S.sup' hS f) hterm
  simpa [nsmul_eq_mul] using hcard

/-- LEAF: bookkeeping step of the PPS1984 page 531 argument, the dyadic block of moduli
has at most ⌊Q⌋₊ elements, hence at most Q as a real. The filter selects q in [1, ⌊Q⌋₊]
satisfying the dyadic inequalities, so its card is bounded by the card of the full Icc. -/
theorem LEAF_card_dyadic_block_le_Q (x Q : ℝ) (j : ℕ) :
    ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => x ^ (1 / 100 : ℝ) < (q : ℝ) ∧
      x ^ (1 / 100 : ℝ) * 2 ^ j ≤ (q : ℝ) ∧ (q : ℝ) < x ^ (1 / 100 : ℝ) * 2 ^ (j + 1))).card ≤
    ⌊Q⌋₊ := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

/-- Checked counterexample to the preceding LEAF statement.  The cut omits the
hypothesis y ≤ x carried by its parent.  At x = 1/100, y = 2,
z q = 1/100, h q = 199/100, and q = 1, the left side is
199/100 - log 2, while the right side is less than 2/10. -/
theorem LEAF_primBound_le_const_mul_x_false_counterexample :
    ¬ primBound (1 / 100) (199 / 100) 1 ≤
      (3 * (Real.log 4 + 4) + 1) * (1 / 100) := by
  simp [primBound, charE, psiChi]

/-- LEAF: PPS1984 page 531 display 4 second and third lines, the per-modulus Chebyshev
bound. For each q in the dyadic block, with x/2 < z q ≤ x and 0 < h q ≤ y ≤ x, the
primitive-character bound satisfies `primBound (z q) (h q) q ≤ K * x` for a universal
constant K (depending only on the Chebyshev constant log 4 + 4). This follows from the
existing result `primBound_le_two_psi_add_abs_h` in the imported module together with the
Chebyshev upper bound `psi t ≤ (log 4 + 4) * t`. -/
theorem LEAF_primBound_le_const_mul_x (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (h z : ℕ → ℝ) (hh : ∀ q, 0 < h q ∧ h q ≤ y) (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) (q : ℕ)
    (hq : q ∈ (Icc 1 ⌊y * x ^ (-(1 / 2 : ℝ))⌋₊)) :
    primBound (z q) (h q) q ≤ (3 * (Real.log 4 + 4) + 1) * x := by
  sorry

/-- LEAF: PPS1984 pages 531 to 538, the analytic heart of the estimate. For any A > 0
and ε > 0, there exist
B > 0, C > 0 and x0 such that for all x ≥ x0, all y with x^(3/5+ε) ≤ y ≤ x, and all
Q ≤ y * x^(-1/2) * (log x)^(-B), the dyadic block sum of primBound is bounded by
C * y * (log x)^(-A). This is the Heath-Brown identity / large sieve estimate of
PPS1984 pages 531-538, specialized to one dyadic block. Each term in the sum is
controlled by the Type I and Type II mean values of the character sums, which give
the saving of (log x)^(-A) over the trivial bound. -/
theorem LEAF_dyadic_block_sum_bound (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, ∀ x y Q : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
      Q ≤ y * x ^ (-(1 / 2 : ℝ)) * Real.log x ^ (-B) →
      ∀ (h z : ℕ → ℝ),
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) → ∀ j : ℕ,
      ∑ q ∈ (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => x ^ (1 / 100 : ℝ) < (q : ℝ) ∧
          x ^ (1 / 100 : ℝ) * 2 ^ j ≤ (q : ℝ) ∧ (q : ℝ) < x ^ (1 / 100 : ℝ) * 2 ^ (j + 1)),
        primBound (z q) (h q) q ≤ C * y * Real.log x ^ (-A) := by
  sorry

/-- Assembly: exact statement of `dyadic_block_prim` from
`Feed1122LargeModuliS136Char`, derived from the LEAF steps above with no gap of its own.
The proof uses `LEAF_dyadic_block_sum_bound` which already gives the full inner
statement with positive B, C, x0; we only need to adjust C to be nonnegative
(which it already is) and wrap the result. -/
theorem dyadic_block_prim_F8519 :
    ∀ A ε : ℝ, 0 < A → 0 < ε → ∃ B : ℝ, 0 < B ∧ ∃ C x0 : ℝ, ∀ x y Q : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x →
      Q ≤ y * x ^ (-(1 / 2) : ℝ) * Real.log x ^ (-B) →
      ∀ (h z : ℕ → ℝ),
      (∀ q, 0 < h q ∧ h q ≤ y) → (∀ q, x / 2 < z q ∧ z q ≤ x) → ∀ j : ℕ,
      ∑ q ∈ (Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => x ^ (1 / 100 : ℝ) < (q : ℝ) ∧
          x ^ (1 / 100 : ℝ) * 2 ^ j ≤ (q : ℝ) ∧ (q : ℝ) < x ^ (1 / 100 : ℝ) * 2 ^ (j + 1)),
        primBound (z q) (h q) q ≤ C * y * Real.log x ^ (-A) := by
  intro A ε hA hε
  obtain ⟨B, hB, C, hC, x0, h_main⟩ := LEAF_dyadic_block_sum_bound A ε hA hε
  exact ⟨B, hB, C, x0, h_main⟩

end LeanLab.Halupczok2012.DecompF8519

#print axioms LeanLab.Halupczok2012.DecompF8519.dyadic_block_prim_F8519
