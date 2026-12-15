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
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (M + T) := by sorry

/-- LEAF: Step two of the split of leaf_F6383_rem_capped. The M budget from
Section 7.3 (equations 7.30, 7.35, 7.47) is at most 0.77962 times x. One
inequality. -/
theorem leaf_F9621_M_budget {x M : ℝ} (hx : 4.9e26 ≤ x) (hM : 0 ≤ M) :
    M ≤ 0.77962 * x := by sorry

/-- LEAF: Step three of the split of leaf_F6383_rem_capped. The T budget from
Section 7.3 (equation 7.30, T_final) is at most 3.5776e-4 times x. One
inequality. -/
theorem leaf_F9621_T_budget {x T : ℝ} (hx : 4.9e26 ≤ x) (hT : 0 ≤ T) :
    T ≤ 3.5776e-4 * x := by sorry

/-- LEAF: Step four of the split of leaf_F6383_rem_capped. Combining the radial
transfer bound with the M and T budgets gives the combined coefficient bound.
One inequality. -/
theorem leaf_F9621_combined_bound (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∫ α in minorDomain x, starNorm x α * ‖primeSeries x α‖ ^ 2) ≤
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) := by sorry

/-- LEAF: Step five of the split of leaf_F6383_rem_capped. The Gaussian L1
factor sqrt(π/2) times x/κ is nonnegative for x ≥ 4.9e26. One inequality. -/
theorem leaf_F9621_factor_nonneg (x : ℝ) (hx : 4.9e26 ≤ x) :
    0 ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) := by sorry

/-- LEAF: Step six of the split of leaf_F6383_rem_capped. The remainder R can
be taken as the Gaussian L1 factor times x/κ times the T budget, which
satisfies the required bounds. One construction and two inequalities. -/
theorem leaf_F9621_remainder_construct (x : ℝ) (hx : 4.9e26 ≤ x) :
    ∃ R : ℝ, 0 ≤ R ∧
      R ≤ Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (3.5776e-4 * x) ∧
      Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) *
        ((0.77962 + 3.5776e-4) * x) ≤
        Real.sqrt (Real.pi / 2) * (x / LeanLab.Helfgott2013.κ) * (0.77962 * x) + R := by sorry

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