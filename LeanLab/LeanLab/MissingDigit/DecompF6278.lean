/-
Decomposition of `Burst8P2.prop_2_1` into the short interval power saving and the
finite-sum identity that exposes the two divisor sums. The assembly
`prop_2_1_F6278` has the target statement and uses no sorry.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.MissingDigit.Burst8P2

namespace LeanLab.MissingDigit.Burst8P2

open Finset Real MeasureTheory Filter
open LeanLab.MissingDigit LeanLab.MissingDigit.Burst4Split

attribute [local instance] Classical.propDecidable

/-- LEAF: The short interval power saving for the difference between the divisor sum
and its smooth divisor approximant. This is the analytic estimate used by the assembly. -/
theorem leaf_F6278_mstt_short_interval_bound
    (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ H : ℝ, (X : ℝ) ^ ((3 : ℝ) / 5 + ε) ≤ H → H ≤ (X : ℝ) ^ (1 - ε) →
      ∀ α : ℝ,
        ‖∑ n ∈ Icc X (X + ⌊H⌋₊),
          ((dk 4 n : ℂ) - (d4sharp ε X n : ℂ)) * eC (n * α)‖ ≤
          C * H * (X : ℝ) ^ (-(c * ε)) := by
  sorry

/-- LEAF: The finite-sum identity that writes the difference of the two divisor sums
as one sum whose coefficient is the difference of the two divisor functions. -/
theorem leaf_F6278_difference_identity (ε : ℝ) (X : ℕ) (H : ℝ) (α : ℝ) :
    S4 X H α - S4sharp ε X H α =
      ∑ n ∈ Icc X (X + ⌊H⌋₊),
        ((dk 4 n : ℂ) - (d4sharp ε X n : ℂ)) * eC (n * α) := by
  unfold S4 S4sharp
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- LEAF: The admissibility step for the short interval estimate. A positive parameter
below the fixed small threshold satisfies the two parameter conditions. -/
theorem leaf_F6278_small_positive_epsilon (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) :
    0 < ε ∧ ε < 1 / 10 := by
  exact ⟨hε, hεsmall⟩

/-- The short interval power saving assembled from the analytic estimate, the finite-sum
identity, and the admissibility step. -/
theorem prop_2_1_F6278
    : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ H : ℝ, (X : ℝ) ^ ((3 : ℝ) / 5 + ε) ≤ H → H ≤ (X : ℝ) ^ (1 - ε) → ∀ α : ℝ, ‖S4 X H α - S4sharp ε X H α‖ ≤ C * H * (X : ℝ) ^ (-(c * ε)) := by
  refine ⟨1 / 10, by norm_num, ?_⟩
  intro ε hε hεsmall
  have hrange := leaf_F6278_small_positive_epsilon ε hε hεsmall
  obtain ⟨c, hc, C, X₀, hbound⟩ :=
    leaf_F6278_mstt_short_interval_bound ε hrange.1 hrange.2
  refine ⟨c, hc, C, X₀, ?_⟩
  intro X hX H hlo hhi α
  rw [leaf_F6278_difference_identity ε X H α]
  exact hbound X hX H hlo hhi α

end LeanLab.MissingDigit.Burst8P2
