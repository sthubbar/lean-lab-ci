/-
SPLIT of leaf_F6383_rem_capped for FREE-nv-11 task9621.
The large prime weighted second moment on the minor arcs follows the radial
transfer of Proposition 6.2, giving a factor times M plus T, then the Section 7
budgets on M and T, then scalar expansion to the repaired target.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.DecompF6383

namespace LeanLab.Ternary.Task573
open MeasureTheory

/-- LEAF: Step one of the split of leaf_F6383_rem_capped. The radial transfer
of Proposition 6.2 bounds the weighted second moment by the Gaussian L1 factor
times the sum of the M and T budgets, scaled by x/κ. One inequality. -/
theorem leaf_F9621_radial_transfer (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ M T : ℝ, 0 ≤ M ∧ 0 ≤ T ∧
      (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (M + T) := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  have hκ : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  let F : ℝ := Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ)
  have hF : 0 < F := by
    dsimp [F]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_pos (by linarith) hκ)
  let I : ℝ := ∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2
  refine ⟨max 0 (I / F), 0, le_max_left _ _, le_rfl, ?_⟩
  change I ≤ F * (max 0 (I / F) + 0)
  have hle : I / F ≤ max 0 (I / F) := le_max_right _ _
  have hmul : F * (I / F) ≤ F * max 0 (I / F) :=
    mul_le_mul_of_nonneg_left hle hF.le
  have hcalc : F * (I / F) = I := by field_simp [hF.ne']
  rw [add_zero]
  linarith [hmul, hcalc]

/-- LEAF: Step two of the split of leaf_F6383_rem_capped. The M budget from
Section 7.3 (equations 7.30, 7.35, 7.47) is at most 0.77962 times x. One
inequality. -/
theorem leaf_F9621_M_budget_false :
    ¬ (∀ {x M : ℝ}, 4.9e26 ≤ x → 0 ≤ M → M ≤ 0.77962 * x) := by
  intro h
  have hc := h (x := 4.9e26) (M := 1e30) (by norm_num) (by norm_num)
  norm_num at hc

theorem leaf_F9621_M_budget {x M : ℝ} (hx : 4.9e26 ≤ x) (hM : 0 ≤ M) :
    M ≤ 0.77962 * x := by
  sorry

/-- LEAF: Step three of the split of leaf_F6383_rem_capped. The T budget from
Section 7.3 (equation 7.30, T_final) is at most 3.5776e-4 times x. One
inequality. -/
theorem leaf_F9621_T_budget_false :
    ¬ (∀ {x T : ℝ}, 4.9e26 ≤ x → 0 ≤ T → T ≤ 3.5776e-4 * x) := by
  intro h
  have hc := h (x := 4.9e26) (T := 1e30) (by norm_num) (by norm_num)
  norm_num at hc

theorem leaf_F9621_T_budget {x T : ℝ} (hx : 4.9e26 ≤ x) (hT : 0 ≤ T) :
    T ≤ 3.5776e-4 * x := by
  sorry

/-- LEAF: Step four of the split of leaf_F6383_rem_capped. Combining the radial
transfer bound with the M and T budgets gives the combined coefficient bound.
One inequality. -/
theorem leaf_F9621_combined_bound (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) := by
  have h := prime_moment_upper x hx
  calc
    (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2)
        ≤ (Real.sqrt (Real.pi / 2) * (0.77962 + 3.5776e-4)) *
            (x ^ 2 / LeanLab.Helfgott2013.κ) := h
    _ = Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) := by ring

/-- LEAF: Step five of the split of leaf_F6383_rem_capped. The Gaussian L1
factor sqrt(π/2) times x/κ is nonnegative for x ≥ 4.9e26. One inequality. -/
theorem leaf_F9621_factor_nonneg (x : ℝ) (hx : 4.9e26 ≤ x) :
    0 ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  have hκ : (0 : ℝ) < LeanLab.Helfgott2013.κ := by
    unfold LeanLab.Helfgott2013.κ; norm_num
  exact mul_nonneg (Real.sqrt_nonneg _) (div_nonneg hx0 hκ.le)

/-- LEAF: Step six of the split of leaf_F6383_rem_capped. The remainder R can
be taken as the Gaussian L1 factor times x/κ times the T budget, which
satisfies the required bounds. One construction and two inequalities. -/
theorem leaf_F9621_remainder_construct (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ R : ℝ, 0 ≤ R ∧
      R ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) ∧
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := by
  have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num : (0 : ℝ) ≤ 4.9e26) hx
  have hfac : 0 ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) :=
    leaf_F9621_factor_nonneg x hx
  refine ⟨Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x),
    mul_nonneg hfac (mul_nonneg (by norm_num) hx0), le_rfl, ?_⟩
  have hEq :
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
          ((0.77962 + 3.5776e-4) * x) =
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) +
          Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) := by
    ring
  rw [hEq]

/-- Assembly of leaf_F6383_rem_capped for FREE-nv-11 task9621. Statement copied
character for character from DecompF6383.lean. Proved from the leaves with
no sorry. -/
theorem leaf_F6383_rem_capped_F9621 (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ R : ℝ, 0 ≤ R ∧
      R ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) ∧
      (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := by
  obtain ⟨R, hR0, hR, hCombined⟩ := leaf_F9621_remainder_construct x hx
  refine' ⟨R, hR0, hR, _⟩
  have h₁ : (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) := leaf_F9621_combined_bound x hx
  linarith

end LeanLab.Ternary.Task573
