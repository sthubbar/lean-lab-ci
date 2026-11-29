import LeanLab.HelfgottMajor.FALSE_gaussian_branch_count_le
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
The one sided Gaussian branch counting inequality fails at a high zeta zero.
This checks the split of P0014 page 41 display 4.35 and page 42 display 4.41.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733
open Real Filter Set
open scoped Topology

/-- The one sided, multiplicity weighted Gaussian counting leaf of P0014 display 4.35
has a counterexample at conductor one. Take a positive Hardy zero and let the
cutoff approach it from below after fixing the reciprocal ordinate as the shift. -/
theorem gaussian_branch_count_le_false :
    ¬ (type_of% @SplitGaussian123.gaussian_branch_count_le) := by
  intro h
  obtain ⟨γ, hγ, hzero⟩ := exists_critical_line_zero_above 100
  let χ : DirichletCharacter ℂ 1 := 1
  let z : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  let δ : ℝ := 1 / γ
  have hγ0 : 0 < γ := by linarith
  have hδ : 0 < δ := one_div_pos.mpr hγ0
  have hδcut : 4 * π ^ 2 * |δ| ≤ 100 := by
    rw [abs_of_pos hδ]
    change 4 * π ^ 2 * (1 / γ) ≤ 100
    rw [mul_one_div, div_le_iff₀ hγ0]
    have hπ : π ^ 2 ≤ 16 := by nlinarith [pi_lt_four, pi_pos]
    linarith
  let w : ℝ → ℝ := fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2)
  have hcont : Continuous w := by dsimp [w]; fun_prop
  have hstrict : 0.18787 * w γ < w γ := by nlinarith [show 0 < w γ from exp_pos _]
  have hweight : ∀ᶠ t in 𝓝[<] γ, 0.18787 * w t < w γ :=
    ((continuous_const.mul hcont).tendsto γ).eventually (eventually_lt_nhds hstrict)
      |>.filter_mono nhdsWithin_le_nhds
  have habove : ∀ᶠ t in 𝓝[<] γ, 100 < t :=
    (eventually_gt_nhds hγ).filter_mono nhdsWithin_le_nhds
  have hbelow : ∀ᶠ t in 𝓝[<] γ, t < γ := self_mem_nhdsWithin
  obtain ⟨T, hT, hTγ, hw⟩ := (habove.and (hbelow.and hweight)).exists
  have hcut : max (4 * π ^ 2 * |δ|) 100 ≤ T :=
    (max_le hδcut le_rfl).trans hT.le
  have hlog : log (T / (2 * π)) ≤ γ := by
    have hT0 : 0 < T := by linarith
    have hdiv : T / (2 * π) ≤ T := div_le_self hT0.le (by linarith [pi_gt_three])
    exact (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hcoef : 0.18787 * |δ| * log ((1 : ℝ) * T / (2 * π)) ≤ (0.18787 : ℝ) := by
    rw [one_mul, abs_of_pos hδ]
    calc
      _ ≤ 0.18787 * δ * γ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by dsimp [δ]; field_simp [hγ0.ne']
  apply Feed1124GaussianBranch.refute_general 1 χ δ T hδ.ne' hcut _ (h 1 χ δ T hcut)
  refine ⟨z, DirichletCharacter.LFunction_modOne_eq.symm ▸ hzero, ?_, ?_, ?_, ?_⟩
  · norm_num [z]
  · norm_num [z]
  · simpa [z] using hTγ
  · have h₁ := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ w T from exp_nonneg _)
    simpa [z, w] using h₁.trans_lt hw

end LeanLab.HelfgottMajor.Task733
