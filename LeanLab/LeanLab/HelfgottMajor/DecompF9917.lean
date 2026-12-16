import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Split of the conductor seventeen derivative bound

The derivative estimate follows from the Cauchy bound on circles of radius one.  The two leaves
bound the L-function on the left and right halves of the rectangle containing those circles.
AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF: left rectangle step.  Bound the L-function on the half of the radius-one Cauchy
rectangle with real part at most one half, using the functional equation and a finite numerical
certificate after reflection to the right half plane. -/
theorem seventeen_left_rectangle_bound_F9917 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    -1 / 2 ≤ z.re → z.re ≤ 1 / 2 → -1 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  sorry

/-- LEAF: right rectangle step.  Bound the L-function on the half of the radius-one Cauchy
rectangle with real part at least one half, using a finite numerical certificate for the
Dirichlet series and its analytic continuation. -/
theorem seventeen_right_rectangle_bound_F9917 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    1 / 2 ≤ z.re → z.re ≤ 3 / 2 → -1 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  sorry

/-- Assembly of the conductor seventeen derivative bound from the two rectangle leaves and the
proved Cauchy estimate in the parent module. -/
theorem seventeen_deriv_bound_F9917 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖deriv (DirichletCharacter.LFunction χ) ⟨1 / 2, t⟩‖ ≤ 2 := by
  have hχ1 : χ ≠ 1 := ne_one_of_isPrimitive χ hχ (by rw [hq]; norm_num)
  have hpt : (⟨1 / 2, t⟩ : ℂ) = 1 / 2 + t * I := by
    apply Complex.ext <;> simp
  rw [hpt]
  have hrect : ∀ z : ℂ, 1 / 2 - 1 ≤ z.re → z.re ≤ 1 / 2 + 1 →
      -(1 : ℝ) ≤ z.im → z.im ≤ 1 + 1 → ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
    intro z hre0 hre1 him0 him1
    rcases le_total z.re (1 / 2) with hre | hre
    · exact seventeen_left_rectangle_bound_F9917 χ hχ hq z (by linarith) hre him0 (by linarith)
    · exact seventeen_right_rectangle_bound_F9917 χ hχ hq z hre (by linarith) him0 (by linarith)
  simpa using norm_deriv_le_of_critical_rect χ hχ1 (r := 1) (M := 2) (by norm_num) hrect ht0 ht1

end LeanLab.HelfgottMajor.B1129S3_czh
