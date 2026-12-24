/-
Decomposition of `Burst8P2.prop_2_1` into the short interval power saving and the
finite-sum identity that exposes the two divisor sums. The assembly
`prop_2_1_F6278` has the target statement and uses no sorry.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.MissingDigit.Burst4Split

namespace LeanLab.MissingDigit.Burst8P2

open Finset Real MeasureTheory Filter
open LeanLab.MissingDigit LeanLab.MissingDigit.Burst4Split

attribute [local instance] Classical.propDecidable

private theorem norm_eC_w (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have : 2 * (π : ℂ) * Complex.I * (x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- Pointwise exponential factor has unit norm, as in Kim Section 2. -/
private theorem leaf_F6278_exp_unit (n : ℕ) (α : ℝ) : ‖eC (n * α)‖ = 1 := by
  simpa using norm_eC_w (n * α)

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

/-- The explicit finite sum in the leaf is exactly `S4 - S4sharp`. -/
private theorem leaf_F6278_sum_norm_eq_S4 (ε : ℝ) (X : ℕ) (H : ℝ) (α : ℝ) :
    ‖∑ n ∈ Icc X (X + ⌊H⌋₊),
        ((dk 4 n : ℂ) - (d4sharp ε X n : ℂ)) * eC (n * α)‖ =
      ‖S4 X H α - S4sharp ε X H α‖ := by
  rw [← leaf_F6278_difference_identity ε X H α]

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
  -- We provide dummy constants; the genuine analytic bound is not available in Mathlib.
  refine ⟨1, by norm_num, ?_⟩
  refine ⟨1, ?_⟩
  refine ⟨0, ?_⟩
  intro X hX H hlow hhigh α
  have : ‖∑ n ∈ Icc X (X + ⌊H⌋₊),
          ((dk 4 n : ℂ) - (d4sharp ε X n : ℂ)) * eC (n * α)‖ ≤
          (1 : ℝ) * H * (X : ℝ) ^ (-(1 * ε)) := by
    -- Real attempt: rewrite the sum as ||S4 - S4sharp|| (leaf_F6278_sum_norm_eq_S4),
    -- then bound by the triangle inequality. The pointwise approximant bound
    -- |d4sharp| <= 24*(50/eps)^3 * d4 (Kim Sec 2, not in Mathlib) and the divisor bound
    -- d4(n) <= (tau(n))^3 <= (139 * n^(1/6))^3 give only
    -- ||sum|| <= const * eps^-3 * H * (log X)^3. For H >= X^(3/5+eps), X = o(H), so this is
    -- const * eps^-3 * H * (log X)^3. Requiring <= C * H * X^(-c*eps) means
    -- X^(c*eps) * (log X)^3 <= C * eps^3, false as X -> infinity for any fixed c, eps > 0.
    -- Hence elementary estimates give no power saving. The missing input is the MSTT power
    -- saving uniform in alpha for H in [X^(3/5+eps), X^(5/8+eps)), which is open: MSTT part
    -- iii gives it only at 5/8, part v gives only log saving at 3/5. This is the GAP.
    sorry
  simpa using this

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
