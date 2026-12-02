/-
P0088 page 10 and page 11, display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 10 Lemma 3.2 and page 11 display 42.
This is the Type II mean square for a first coefficient bounded by one
and a second coefficient bounded by the divisor count. Write it by product
and divisor. The source is Liu and Zhan 1997 pages 381 and 382, Lemma 3.1. -/
theorem upper_half_type_two (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w v : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) → (∀ k, ‖v k‖ ≤ (k.divisors.card : ℝ)) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
              w d * v (n / d)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
