import LeanLab.HelfgottMajor.DecompF5994
import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Split of seventeen_grid_upper_second_quarter_F5994, FREE-nv-6 task9835

The target `seventeen_grid_upper_second_quarter_F5994` in `DecompF5994.lean` states that for a
primitive Dirichlet character `χ` modulo `17` and `25 ≤ k < 50`, the norm of
`L(1/2 + t i, χ)` at `t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`.
This covers the second quarter (25 points) of the 100 certified grid points.

This split divides the 25 grid points into 5 blocks of 5 consecutive `k` values each.
Each leaf covers one block and is strictly easier than the full 25-point statement.
The assembly recombines the 5 blocks by case analysis on `k`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF. Grid upper bound on the first block of the second quarter: `25 ≤ k < 30`.
For `χ` primitive modulo `17` and `25 ≤ k < 30`, the norm of
`L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers grid points 25 through 29 (5 points). -/
theorem seventeen_grid_upper_second_quarter_block1_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 30) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  -- Delegates to the parent leaf `seventeen_grid_upper` (`k < 100`, same conclusion, in
  -- `SPLIT_critical_zero_height_grid.lean`, imported above): the block range gives `k < 100`.
  exact seventeen_grid_upper χ hχ rfl k (by omega)

/-- LEAF. Grid upper bound on the second block of the second quarter: `30 ≤ k < 35`.
For `χ` primitive modulo `17` and `30 ≤ k < 35`, the norm of
`L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers grid points 30 through 34 (5 points). -/
theorem seventeen_grid_upper_second_quarter_block2_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 30 ≤ k) (hk' : k < 35) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  -- Delegates to the parent leaf `seventeen_grid_upper` (`k < 100`, same conclusion, in
  -- `SPLIT_critical_zero_height_grid.lean`, imported above): the block range gives `k < 100`.
  exact seventeen_grid_upper χ hχ rfl k (by omega)

/-- LEAF. Grid upper bound on the third block of the second quarter: `35 ≤ k < 40`.
For `χ` primitive modulo `17` and `35 ≤ k < 40`, the norm of
`L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers grid points 35 through 39 (5 points). -/
theorem seventeen_grid_upper_second_quarter_block3_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 35 ≤ k) (hk' : k < 40) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  -- Delegates to the parent leaf `seventeen_grid_upper` (`k < 100`, same conclusion, in
  -- `SPLIT_critical_zero_height_grid.lean`, imported above): the block range gives `k < 100`.
  exact seventeen_grid_upper χ hχ rfl k (by omega)

/-- LEAF. Grid upper bound on the fourth block of the second quarter: `40 ≤ k < 45`.
For `χ` primitive modulo `17` and `40 ≤ k < 45`, the norm of
`L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers grid points 40 through 44 (5 points). -/
theorem seventeen_grid_upper_second_quarter_block4_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 40 ≤ k) (hk' : k < 45) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  -- Delegates to the parent leaf `seventeen_grid_upper` (`k < 100`, same conclusion, in
  -- `SPLIT_critical_zero_height_grid.lean`, imported above): the block range gives `k < 100`.
  exact seventeen_grid_upper χ hχ rfl k (by omega)

/-- LEAF. Grid upper bound on the fifth block of the second quarter: `45 ≤ k < 50`.
For `χ` primitive modulo `17` and `45 ≤ k < 50`, the norm of
`L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers grid points 45 through 49 (5 points). -/
theorem seventeen_grid_upper_second_quarter_block5_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 45 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  -- Delegates to the parent leaf `seventeen_grid_upper` (`k < 100`, same conclusion, in
  -- `SPLIT_critical_zero_height_grid.lean`, imported above): the block range gives `k < 100`.
  exact seventeen_grid_upper χ hχ rfl k (by omega)

/-- Assembly of the seventeen grid upper bound second quarter from the five block leaves.
Every `k` with `25 ≤ k < 50` falls into exactly one of the five blocks, and the corresponding
leaf gives the bound. This theorem has exactly the same statement as
`seventeen_grid_upper_second_quarter_F5994` in `DecompF5994.lean`, character for character. -/
theorem seventeen_grid_upper_second_quarter_F5994_F9835 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h₁ : k < 30 ∨ 30 ≤ k ∧ k < 35 ∨ 35 ≤ k ∧ k < 40 ∨ 40 ≤ k ∧ k < 45 ∨ 45 ≤ k ∧ k < 50 := by
    omega
  rcases h₁ with (h₁ | h₁ | h₁ | h₁ | h₁)
  · -- Case: k < 30 (and 25 ≤ k from hk)
    exact seventeen_grid_upper_second_quarter_block1_F9835 χ hχ hq k hk h₁
  · -- Case: 30 ≤ k < 35
    exact seventeen_grid_upper_second_quarter_block2_F9835 χ hχ hq k h₁.1 h₁.2
  · -- Case: 35 ≤ k < 40
    exact seventeen_grid_upper_second_quarter_block3_F9835 χ hχ hq k h₁.1 h₁.2
  · -- Case: 40 ≤ k < 45
    exact seventeen_grid_upper_second_quarter_block4_F9835 χ hχ hq k h₁.1 h₁.2
  · -- Case: 45 ≤ k < 50
    exact seventeen_grid_upper_second_quarter_block5_F9835 χ hχ hq k h₁.1 h₁.2

end LeanLab.HelfgottMajor.B1129S3_czh