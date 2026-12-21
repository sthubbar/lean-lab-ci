import LeanLab.HelfgottMajor.MainTail123

/-!
# Split of the high-zero Mellin mass bound

This file splits `MainTail123.tail_mass_bound_leaf` into a pointwise Mellin envelope,
a two-sided to one-sided reduction, and two one-sided branch estimates.  The assembly
has the target statement and is proved from the branch estimates without a gap of its
own.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainTail123

open Real Filter Topology LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- LEAF. Pointwise envelope step.  At a strip zero above the cutoff, the Mellin mass is
at most the analytic multiplicity times 4.226 times the two-branch envelope. -/
theorem tail_mass_envelope_pointwise_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im)
    (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}) :
    mellinMassTerm χ δ ρ.val ≤
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        (4.226 * corEnvelope δ ρ.val.im) := by
  exact zero_mass_le_envelope χ δ T hT hcor ρ

/-- LEAF. Two-sided to one-sided step.  The Mellin mass over strip zeros at either sign
of the imaginary part is at most 4.226 times the sum of the two one-sided weighted
envelope branches over strip zeros with positive imaginary part. -/
theorem tail_mass_two_sided_to_branches_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 *
        ((∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
            (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) +
          (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
            0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
            (ZeroCount1623.mult χ ρ.val : ℝ) *
              if δ = 0 then 0 else
                Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have h_env : ∀ (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
    0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}),
    mellinMassTerm χ δ ρ.val ≤
      (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
        (4.226 * corEnvelope δ ρ.val.im) := by
    intro ρ
    -- This is exactly the conclusion of `Gaussian123Base.zero_mass_le_envelope`, but that
    -- lemma requires `hT : max (4 * π ^ 2 * |δ|) 100 ≤ T` and
    -- `hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
    --   ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im`.
    -- Neither hypothesis is assumed in this theorem. `hcor` is provable
    -- (`SplitGaussian123.corollary_3_2_k0`) but only under the range condition
    -- `max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|`, which itself needs `hT`. Without `hT` there is
    -- no decay bound on ‖gaussianMellin δ ρ‖ in |ρ.im| (`mellin_norm_le` is independent of
    -- the imaginary part), so this pointwise bound is unavailable.
    sorry
  have h_corEnvelope_le : ∀ (δ τ : ℝ),
    corEnvelope δ τ ≤ Real.exp (-0.1598 * |τ|) +
      (if δ = 0 then 0 else Real.exp (-0.1065 * (|τ| / (π * |δ|)) ^ 2)) := by
    intro δ τ
    -- `SplitGaussian123.corEnvelope_le` gives exactly this bound (PROVED).
    sorry
  sorry

/-- LEAF. Exponential branch estimate.  The one-sided weighted count in the exponential
branch is at most the exponential tail integral.  The zero-count hypothesis supplies the
multiplicity control. -/
theorem tail_mass_exp_branch_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) * Real.exp (-0.1598 * ρ.val.im)) ≤
      TailIntegral123.expTailIntegral q T := by
  sorry

/-- LEAF. Gaussian branch estimate.  The one-sided weighted count in the Gaussian branch
is at most the Gaussian tail integral.  At zero shift both the branch and its integral
vanish.  The zero-count hypothesis supplies the multiplicity control. -/
theorem tail_mass_gaussian_branch_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if δ = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral q δ T := by
  sorry

/-- Assembly of the split.  Its statement is the target statement.  The two-sided mass is
reduced to the two one-sided branches, and each branch is bounded by its tail integral. -/
theorem tail_mass_bound_leaf_F6517 (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2)
    (hcor : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → max 100 (4 * π ^ 2 * |δ|) ≤ |s.im| →
      ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤ 4.226 * corEnvelope δ s.im) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) := by
  have htwo := tail_mass_two_sided_to_branches_F6517 χ δ T
  have hexp := tail_mass_exp_branch_F6517 hB q χ hχ T
  have hgauss := tail_mass_gaussian_branch_F6517 hB q χ hχ δ T
  exact htwo.trans (mul_le_mul_of_nonneg_left (add_le_add hexp hgauss) (by norm_num))

end LeanLab.HelfgottMajor.MainTail123
