import LeanLab.HelfgottMajor.DecompF5994

/-!
# Split of the fourth quarter of the seventeen grid upper bound, FREE-nv-14 task6101

The target `seventeen_grid_upper_fourth_quarter_F5994` states that for a primitive Dirichlet
character `χ` modulo `17` and every `k` with `75 ≤ k < 100`, the norm of `L(1/2 + t i, χ)` at
`t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`.

This split divides the 25 grid points `k = 75, …, 99` into five blocks of five consecutive `k`
values. Each block is one LEAF inequality, strictly easier than the full 25-point statement.
The assembly recombines the five blocks by case analysis on `k` and is proved with no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF. Grid upper bound on grid points 75 through 79. For `χ` primitive modulo `17` and
`75 ≤ k < 80`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the first block of five of the fourth quarter, strictly easier than the full
`75 ≤ k < 100` statement. -/
theorem LEAF_fourth_quarter_75_80 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 75 ≤ k) (hk' : k < 80) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 80 through 84. For `χ` primitive modulo `17` and
`80 ≤ k < 85`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the second block of five of the fourth quarter, strictly easier than the full
`75 ≤ k < 100` statement. -/
theorem LEAF_fourth_quarter_80_85 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 80 ≤ k) (hk' : k < 85) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 85 through 89. For `χ` primitive modulo `17` and
`85 ≤ k < 90`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the third block of five of the fourth quarter, strictly easier than the full
`75 ≤ k < 100` statement. -/
theorem LEAF_fourth_quarter_85_90 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 85 ≤ k) (hk' : k < 90) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 90 through 94. For `χ` primitive modulo `17` and
`90 ≤ k < 95`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fourth block of five of the fourth quarter, strictly easier than the full
`75 ≤ k < 100` statement. -/
theorem LEAF_fourth_quarter_90_95 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 90 ≤ k) (hk' : k < 95) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 95 through 99. For `χ` primitive modulo `17` and
`95 ≤ k < 100`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fifth block of five of the fourth quarter, strictly easier than the full
`75 ≤ k < 100` statement. -/
theorem LEAF_fourth_quarter_95_100 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 95 ≤ k) (hk' : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- Assembly of the fourth-quarter seventeen grid upper bound from the five block leaves.
Every `k` with `75 ≤ k < 100` falls into exactly one of the five blocks, and the corresponding
leaf gives the bound. Proved with no sorry by case analysis on `k`. -/
theorem seventeen_grid_upper_fourth_quarter_F5994_F6101 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (k : ℕ) (hk : 75 ≤ k) (hk' : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  have h₁ : k < 100 := hk'
  by_cases h₂ : k < 80
  · exact LEAF_fourth_quarter_75_80 χ hχ hq k hk h₂
  · by_cases h₃ : k < 85
    · have h₄ : 80 ≤ k := by omega
      exact LEAF_fourth_quarter_80_85 χ hχ hq k h₄ h₃
    · by_cases h₄ : k < 90
      · have h₅ : 85 ≤ k := by omega
        exact LEAF_fourth_quarter_85_90 χ hχ hq k h₅ h₄
      · by_cases h₅ : k < 95
        · have h₆ : 90 ≤ k := by omega
          exact LEAF_fourth_quarter_90_95 χ hχ hq k h₆ h₅
        · have h₆ : 95 ≤ k := by omega
          exact LEAF_fourth_quarter_95_100 χ hχ hq k h₆ h₁

end LeanLab.HelfgottMajor.B1129S3_czh
