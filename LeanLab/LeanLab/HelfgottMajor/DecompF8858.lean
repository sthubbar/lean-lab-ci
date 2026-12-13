import LeanLab.HelfgottMajor.DecompF5994

/-!
# Split of the first quarter of the seventeen grid upper bound, FREE-nv-12 task8858

The target `seventeen_grid_upper_first_quarter_F5994` states that for a primitive Dirichlet
character `χ` modulo `17` and every `k < 25`, the norm of `L(1/2 + t i, χ)` at
`t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`.

This split divides the 25 grid points `k = 0, …, 24` into five blocks of five consecutive `k`
values. Each block is one LEAF inequality, strictly easier than the full 25-point statement.
The assembly recombines the five blocks by case analysis on `k` and is proved with no sorry.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF. Grid upper bound on grid points 0 through 4. For `χ` primitive modulo `17` and
`k < 5`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the first block of five of the first quarter, strictly easier than the full
`k < 25` statement. -/
theorem LEAF_first_quarter_0_5 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 5) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 5 through 9. For `χ` primitive modulo `17` and
`5 ≤ k < 10`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the second block of five of the first quarter, strictly easier than the full
`k < 25` statement. -/
theorem LEAF_first_quarter_5_10 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 5 ≤ k) (hk' : k < 10) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 10 through 14. For `χ` primitive modulo `17` and
`10 ≤ k < 15`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the third block of five of the first quarter, strictly easier than the full
`k < 25` statement. -/
theorem LEAF_first_quarter_10_15 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 10 ≤ k) (hk' : k < 15) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 15 through 19. For `χ` primitive modulo `17` and
`15 ≤ k < 20`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fourth block of five of the first quarter, strictly easier than the full
`k < 25` statement. -/
theorem LEAF_first_quarter_15_20 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 15 ≤ k) (hk' : k < 20) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- LEAF. Grid upper bound on grid points 20 through 24. For `χ` primitive modulo `17` and
`20 ≤ k < 25`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This is the fifth block of five of the first quarter, strictly easier than the full
`k < 25` statement. -/
theorem LEAF_first_quarter_20_25 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 20 ≤ k) (hk' : k < 25) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  sorry

/-- Assembly of the first-quarter seventeen grid upper bound from the five block leaves.
Every `k < 25` falls into exactly one of the five blocks, and the corresponding leaf gives the
bound. Proved with no sorry by case analysis on `k`. -/
theorem seventeen_grid_upper_first_quarter_F5994_F8858 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) (k : ℕ) (hk : k < 25) : 8 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h0 : k < 5
  · exact LEAF_first_quarter_0_5 χ hχ hq k h0
  · by_cases h1 : k < 10
    · exact LEAF_first_quarter_5_10 χ hχ hq k (by omega) h1
    · by_cases h2 : k < 15
      · exact LEAF_first_quarter_10_15 χ hχ hq k (by omega) h2
      · by_cases h3 : k < 20
        · exact LEAF_first_quarter_15_20 χ hχ hq k (by omega) h3
        · exact LEAF_first_quarter_20_25 χ hχ hq k (by omega) hk

/-- The five blocks cover every small grid index. -/
example : ∀ k < 25, k < 5 ∨ 5 ≤ k ∧ k < 10 ∨ 10 ≤ k ∧ k < 15 ∨
    15 ≤ k ∧ k < 20 ∨ 20 ≤ k ∧ k < 25 := by decide

#eval decide (∀ k < 25, k < 5 ∨ 5 ≤ k ∧ k < 10 ∨ 10 ≤ k ∧ k < 15 ∨
  15 ≤ k ∧ k < 20 ∨ 20 ≤ k ∧ k < 25)

end LeanLab.HelfgottMajor.B1129S3_czh
