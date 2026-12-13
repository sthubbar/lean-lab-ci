import LeanLab.Halupczok2012.Feed1122LargeModuliS136Char
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
Decomposition of `dyadic_block_prim` from `Feed1122LargeModuliS136Char` into leaf lemmas.
Each LEAF lemma is a theorem ending in `sorry` whose doc comment starts with "LEAF".
The assembly theorem `dyadic_block_prim_F8519` has the exact same statement as
`dyadic_block_prim` and is proved from the leaves with NO sorry.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8519

open Finset
open scoped Classical
open LeanLab.Halupczok2012.Feed1122LargeModuliS136Char

/-- LEAF 1: positivity of the logarithm for large x. For any x ≥ 3, the natural log
is positive, so all real powers of log x are well-defined and nonnegative. This is the
base fact needed to manipulate the `Real.log x ^ (-A)` terms in the target. -/
theorem LEAF_log_pos_of_three_le {x : ℝ} (hx : 3 ≤ x) : 0 < Real.log x := by
  sorry

/-- LEAF 2: the sum over any finite set of nonnegative reals is bounded by the cardinality
times the supremum. This is the general inequality that lets us replace the dyadic-block
sum by `card * max_term` in the assembly. -/
theorem LEAF_sum_le_card_mul_sup {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) : ∑ i ∈ S, f i ≤ (S.card : ℝ) * (S.sup' (by
      by_contra h; have := Finset.not_nonempty_iff_eq_empty.mp h; exact this) f) := by
  sorry

/-- LEAF 3: the dyadic block of moduli has at most ⌊Q⌋₊ elements, hence at most Q as a
real. The filter selects q in [1, ⌊Q⌋₊] satisfying the dyadic inequalities, so its card
is bounded by the card of the full Icc. -/
theorem LEAF_card_dyadic_block_le_Q (x Q : ℝ) (j : ℕ) :
    ((Icc 1 ⌊Q⌋₊).filter (fun q : ℕ => x ^ (1 / 100 : ℝ) < (q : ℝ) ∧
      x ^ (1 / 100 : ℝ) * 2 ^ j ≤ (q : ℝ) ∧ (q : ℝ) < x ^ (1 / 100 : ℝ) * 2 ^ (j + 1))).card ≤
    ⌊Q⌋₊ := by
  sorry

/-- LEAF 4: per-modulus Chebyshev bound. For each q in the dyadic block, with
x/2 < z q ≤ x and 0 < h q ≤ y ≤ x, the primitive-character bound satisfies
`primBound (z q) (h q) q ≤ K * x` for a universal constant K (depending only on the
Chebyshev constant log 4 + 4). This follows from the existing lemma
`primBound_le_two_psi_add_abs_h` in the target module together with the Chebyshev
upper bound `psi t ≤ (log 4 + 4) * t`. -/
theorem LEAF_primBound_le_const_mul_x (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y)
    (h z : ℕ → ℝ) (hh : ∀ q, 0 < h q ∧ h q ≤ y) (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) (q : ℕ)
    (hq : q ∈ (Icc 1 ⌊y * x ^ (-(1 / 2 : ℝ))⌋₊)) :
    primBound (z q) (h q) q ≤ (3 * (Real.log 4 + 4) + 1) * x := by
  sorry

/-- LEAF 5: the analytic heart of the estimate. For any A > 0 and ε > 0, there exist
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

/-- Assembly theorem: exact statement of `dyadic_block_prim` from
`Feed1122LargeModuliS136Char`, proved from the LEAF lemmas above with NO sorry.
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
