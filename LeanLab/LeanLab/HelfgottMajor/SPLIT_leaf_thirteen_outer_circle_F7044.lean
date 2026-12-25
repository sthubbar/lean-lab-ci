import LeanLab.HelfgottMajor.DecompF7044

/-!
# Split of the conductor thirteen outer circle estimate

The target theorem `leaf_thirteen_outer_circle_F7044` bounds the norm of the L-function by
`5` on the outer circle of radius `101 / 100 + 1 / 2` about `c = 1 / 2 + 88396 / 100000 * I`.
The boundary circle estimate is reduced here to two inputs: a derivative bound on the circle
and finite value bounds at a uniform angular grid of `1024` steps. The grid plus Lipschitz
estimate `B1129S3_LnormCircle.norm_le_on_sphere_of_grid` assembles them: the derivative bound
`12` gives a deviation of at most `453 / 12800`, and the grid bound `495 / 100` plus this
deviation is at most `5`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LderivCauchy
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- LEAF: outer circle derivative estimate. On the outer circle of radius
`101 / 100 + 1 / 2` about `c = 1 / 2 + 88396 / 100000 * I`, the derivative of the Dirichlet
L-function has norm at most `12`. This supplies the Lipschitz constant for the angular grid
argument on the boundary circle. -/
theorem leaf_outer_deriv_bound_F7044 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100 + 1 / 2) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 12 := by
  sorry

/-- LEAF: finite grid value estimate on the outer circle. At each grid point
`circleMap c (101 / 100 + 1 / 2) (π * k / 1024)` with integer `k` and `|k| ≤ 1024`, the
Dirichlet L-function has norm at most `495 / 100`. This is the finite value input of the
angular grid bound for the boundary circle. -/
theorem leaf_outer_grid_bound_F7044 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 1024) :
    ‖DirichletCharacter.LFunction χ
        (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100 + 1 / 2) (π * k / 1024))‖ ≤
      495 / 100 := by
  sorry

/-- Assembly of the outer circle split. The statement after the name is the target statement
character for character. The angular grid bound with `N = 1024` combines the derivative LEAF
and the finite grid LEAF into the required outer circle estimate. -/
theorem leaf_thirteen_outer_circle_F7044_split (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100 + 1 / 2) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 5 := by
  have hne : χ ≠ 1 :=
    B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)
  have hdiff : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hne
  have hgrid := B1129S3_LnormCircle.norm_le_on_sphere_of_grid
    (DirichletCharacter.LFunction χ) hdiff
    ⟨1 / 2, 88396 / 100000⟩ (R := 101 / 100 + 1 / 2) (D := 12) (B := 495 / 100)
    (N := 1024) (by norm_num) (by norm_num)
    (fun w hw => leaf_outer_deriv_bound_F7044 χ hχ hq ρ₀ hL hd w hw)
    (fun k hk => by
      have hk' : |k| ≤ (1024 : ℤ) := by exact_mod_cast hk
      have hval := leaf_outer_grid_bound_F7044 χ hχ hq ρ₀ hL hd k hk'
      simpa using hval) z hz
  have hcorr :
      (101 / 100 + 1 / 2 : ℝ) * 12 * (Real.pi / (2 * ((1024 : ℕ) : ℝ))) ≤ 453 / 12800 := by
    have h1 : Real.pi / (2 * ((1024 : ℕ) : ℝ)) ≤ 4 / (2 * ((1024 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right Real.pi_le_four (by norm_num)
    norm_num at h1 ⊢
    nlinarith [h1]
  linarith [hgrid, hcorr]

end LeanLab.HelfgottMajor.B1129S3_LderivCauchy
