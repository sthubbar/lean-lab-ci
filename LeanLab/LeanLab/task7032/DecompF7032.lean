import LeanLab.HelfgottMajor.DecompF5994

/-!
# Split of the seventeen grid upper second quarter bound, FREE-nv-7 task7032

The target `seventeen_grid_upper_second_quarter_F5994` in `DecompF5994.lean` states that for a
primitive Dirichlet character `χ` modulo `17` and every `k` with `25 ≤ k < 50`, the norm of
`L(1/2 + t i, χ)` at `t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`.

This split divides the 25 grid points `k = 25, …, 49` into five blocks of five consecutive
indices. Each block is one lower-bound inequality and is strictly easier than the 25-point
statement. The assembly recombines the five blocks by case analysis on `k`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF: Grid lower bound on the five indices 25 through 29. For `χ` primitive modulo `17`
and `25 ≤ k < 30`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the first five-point block of the second quarter. -/
theorem LEAF_second_quarter_25_30 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 30) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF: Grid lower bound on the five indices 30 through 34. For `χ` primitive modulo `17`
and `30 ≤ k < 35`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the second five-point block of the second quarter. -/
theorem LEAF_second_quarter_30_35 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 30 ≤ k) (hk' : k < 35) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF: Grid lower bound on the five indices 35 through 39. For `χ` primitive modulo `17`
and `35 ≤ k < 40`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the third five-point block of the second quarter. -/
theorem LEAF_second_quarter_35_40 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 35 ≤ k) (hk' : k < 40) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF: Grid lower bound on the five indices 40 through 44. For `χ` primitive modulo `17`
and `40 ≤ k < 45`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fourth five-point block of the second quarter. -/
theorem LEAF_second_quarter_40_45 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 40 ≤ k) (hk' : k < 45) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF: Grid lower bound on the five indices 45 through 49. For `χ` primitive modulo `17`
and `45 ≤ k < 50`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fifth five-point block of the second quarter. -/
theorem LEAF_second_quarter_45_50 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 45 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- Assembly of the second-quarter seventeen grid upper bound from the five block leaves.
Every `k` with `25 ≤ k < 50` falls into exactly one of the five blocks, and the corresponding
leaf gives the bound. The proof has no sorry of its own. -/
theorem seventeen_grid_upper_second_quarter_F5994_F7032
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h₁ : k < 30
  · exact LEAF_second_quarter_25_30 χ hχ hq k hk h₁
  · by_cases h₂ : k < 35
    · have h₃ : 30 ≤ k := by omega
      exact LEAF_second_quarter_30_35 χ hχ hq k h₃ h₂
    · by_cases h₃ : k < 40
      · have h₄ : 35 ≤ k := by omega
        exact LEAF_second_quarter_35_40 χ hχ hq k h₄ h₃
      · by_cases h₄ : k < 45
        · have h₅ : 40 ≤ k := by omega
          exact LEAF_second_quarter_40_45 χ hχ hq k h₅ h₄
        · have h₅ : 45 ≤ k := by omega
          exact LEAF_second_quarter_45_50 χ hχ hq k h₅ hk'

end LeanLab.HelfgottMajor.B1129S3_czh
