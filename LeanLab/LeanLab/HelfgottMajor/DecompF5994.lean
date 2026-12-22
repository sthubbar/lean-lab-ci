import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq
import LeanLab.HelfgottMajor.DecompF6103

/-!
# Split of the seventeen grid upper bound, FREE-nv-11 task5994

The target `seventeen_grid_upper` in `SPLIT_critical_zero_height_grid.lean` states that for a
primitive Dirichlet character `χ` modulo `17` and every `k < 100`, the norm of `L(1/2 + t i, χ)`
at `t = 40131/100000 + (2k+1) * 3/1000` is at least `8/1000`. This is a certified numerical
grid bound over `100` points.

The split divides the `100` grid points into four blocks of `25` consecutive `k` values. Each
leaf covers one block and is strictly easier than the full `100` point statement. The assembly
recombines the four blocks by case analysis on `k`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- Every first-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_first_quarter_in_unit (k : ℕ) (hk : k < 25) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk24 : (k : ℝ) ≤ 24 := by exact_mod_cast (show k ≤ 24 by omega)
  constructor <;> linarith

/-- Every second-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_second_quarter_in_unit (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk25 : (25 : ℝ) ≤ k := by exact_mod_cast hk
  have hk49 : (k : ℝ) ≤ 49 := by exact_mod_cast (show k ≤ 49 by omega)
  constructor <;> linarith

/-- Every third-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_third_quarter_in_unit (k : ℕ) (hk : 50 ≤ k) (hk' : k < 75) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hk74 : (k : ℝ) ≤ 74 := by exact_mod_cast (show k ≤ 74 by omega)
  constructor <;> linarith

/-- Every fourth-quarter upper grid height lies in the critical segment `[0, 1]`. -/
theorem seventeen_upper_fourth_quarter_in_unit (k : ℕ) (hk : 75 ≤ k) (hk' : k < 100) :
    0 ≤ (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ∧
      (40131 / 100000 : ℝ) + (2 * (k : ℝ) + 1) * (3 / 1000) ≤ 1 := by
  have hk75 : (75 : ℝ) ≤ k := by exact_mod_cast hk
  have hk99 : (k : ℝ) ≤ 99 := by exact_mod_cast (show k ≤ 99 by omega)
  constructor <;> linarith

/-- LEAF. Grid upper bound on the first quarter of the grid. For `χ` primitive modulo `17` and
`k < 25`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least `8/1000`.
This covers the first `25` of the `100` certified points. -/
theorem seventeen_grid_upper_first_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : k < 25) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  have hunit := seventeen_upper_first_quarter_in_unit k hk
  have hEM := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved χ
    (s := (⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩ : ℂ))
    (by norm_num [Complex.smul_re]) (by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre) 1
  clear hunit hEM
  sorry

/-- LEAF. Grid upper bound on the second quarter of the grid. For `χ` primitive modulo `17` and
`25 ≤ k < 50`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `25` through `49`. -/
theorem seventeen_grid_upper_second_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 25 ≤ k) (hk' : k < 50) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  have hunit := seventeen_upper_second_quarter_in_unit k hk hk'
  clear hunit
  sorry

/-- LEAF. Grid upper bound on the third quarter of the grid. For `χ` primitive modulo `17` and
`50 ≤ k < 75`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `50` through `74`. -/
theorem seventeen_grid_upper_third_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 50 ≤ k) (hk' : k < 75) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ :=
  _root_.LeanLab.HelfgottMajor.B1129S3_czh.seventeen_grid_upper_third_quarter_F5994_F6103 χ hχ hq k hk hk'

/-- LEAF. Grid upper bound on the fourth quarter of the grid. For `χ` primitive modulo `17` and
`75 ≤ k < 100`, the norm of `L(1/2 + (40131/100000 + (2k+1) * 3/1000) i, χ)` is at least
`8/1000`. This covers grid points `75` through `99`. -/
theorem seventeen_grid_upper_fourth_quarter_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (k : ℕ) (hk : 75 ≤ k) (hk' : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  subst hq
  have hunit := seventeen_upper_fourth_quarter_in_unit k hk hk'
  clear hunit
  sorry

/-- Assembly of the seventeen grid upper bound from the four quarter leaves. Every `k < 100`
falls into exactly one of the four quarters, and the corresponding leaf gives the bound. -/
theorem seventeen_grid_upper_F5994 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17)
    (k : ℕ) (hk : k < 100) :
    8 / 1000 ≤
      ‖DirichletCharacter.LFunction χ ⟨1 / 2, 40131 / 100000 + (2 * k + 1) * (3 / 1000)⟩‖ := by
  by_cases h0 : k < 25
  · exact seventeen_grid_upper_first_quarter_F5994 χ hχ hq k h0
  · by_cases h1 : k < 50
    · exact seventeen_grid_upper_second_quarter_F5994 χ hχ hq k (by omega) h1
    · by_cases h2 : k < 75
      · exact seventeen_grid_upper_third_quarter_F5994 χ hχ hq k (by omega) h2
      · exact seventeen_grid_upper_fourth_quarter_F5994 χ hχ hq k (by omega) hk

end LeanLab.HelfgottMajor.B1129S3_czh
