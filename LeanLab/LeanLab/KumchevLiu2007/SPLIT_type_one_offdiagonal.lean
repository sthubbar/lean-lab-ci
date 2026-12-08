/-
P0088 page 10 Lemma 3.1, off diagonal part of the mean square, burst-20261208 S2-01.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 10 Lemma 3.1, the pairs m not equal n of the exact overlap expansion
of the Type I mean square, with the hypotheses of the paper, x to the one half at most y.
The coefficient c m is the divisor sum over the window M to 2 M times the phase e of alpha m squared.
The diagonal pairs are bounded separately by the divisor moment, so only the phase cancellation
from the rational approximation of alpha remains. The source is Liu and Zhan 1997 page 383 and
pages 384 and 385. Class HARD. WAITING COPY of Liu and Zhan 1997, no copy in papers. -/
theorem type_one_offdiagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        ∀ c : ℕ → ℂ, (∀ n : ℕ, c n =
          (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) →
        |∑ m ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
            ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).erase m,
              max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
                max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y)) *
                (c m * (starRingEnd ℂ) (c n)).re| ≤
          C * y ^ 2 / Real.log x ^ A := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
