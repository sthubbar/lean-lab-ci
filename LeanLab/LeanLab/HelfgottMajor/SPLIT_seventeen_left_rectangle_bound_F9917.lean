import LeanLab.HelfgottMajor.DecompF9917

/-!
Split of `seventeen_left_rectangle_bound_F9917` of HelfgottMajor.

The argument reflects the left rectangle to the right half plane with the completed
L-function functional equation, separates the root number, handles the exceptional zero
of the gamma factor at the origin, and records the reflected numerical certificate on
the rectangle. Each step is one LEAF below, and the assembly proves the sealed statement
from them without using the target theorem. AI wrote this Lean code. Binary Goldbach is
open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- LEAF: the functional equation identity on the left rectangle, expressing `L(χ, z)`
in terms of `L(χ⁻¹, 1 - z)` together with the conductor power, the root number and the
two gamma factors. -/
theorem leaf_left_functional_equation_h7r2 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    DirichletCharacter.LFunction χ z =
      (17 : ℂ) ^ ((1 / 2 : ℂ) - z) * DirichletCharacter.rootNumber χ *
        (DirichletCharacter.LFunction χ⁻¹ (1 - z) *
          DirichletCharacter.gammaFactor χ⁻¹ (1 - z)) /
        DirichletCharacter.gammaFactor χ z := by
  sorry

/-- LEAF: the root number of a primitive Dirichlet character of conductor `17` has norm
at most one. -/
theorem leaf_rootNumber_norm_le_one_h7r2 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) :
    ‖DirichletCharacter.rootNumber χ‖ ≤ 1 := by
  sorry

/-- LEAF: the exceptional branch where the gamma factor vanishes gives a zero value of
the L-function, so the required bound on that branch is immediate. -/
theorem leaf_gammaFactor_zero_LFunction_zero_h7r2 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ)
    (hγ : DirichletCharacter.gammaFactor χ z = 0) :
    DirichletCharacter.LFunction χ z = 0 := by
  sorry

/-- LEAF: after reflection to the right half plane, the product of the conductor power
norm, the reflected L-function norm and the reflected gamma factor norm, divided by the
gamma factor norm at `z`, is at most `2` on the left rectangle. -/
theorem leaf_reflected_certificate_h7r2 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ)
    (hre0 : -1 / 2 ≤ z.re) (hre1 : z.re ≤ 1 / 2)
    (him0 : -1 ≤ z.im) (him1 : z.im ≤ 2)
    (hγ : DirichletCharacter.gammaFactor χ z ≠ 0) :
    ‖(17 : ℂ) ^ ((1 / 2 : ℂ) - z)‖ *
      ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
      ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - z)‖ /
      ‖DirichletCharacter.gammaFactor χ z‖ ≤ 2 := by
  sorry

/-- Assembly: the sealed left rectangle bound, with exactly its statement, from the four
LEAF statements above, without using the target theorem. -/
theorem seventeen_left_rectangle_bound_F9917_split (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 17) (z : ℂ) :
    -1 / 2 ≤ z.re → z.re ≤ 1 / 2 → -1 ≤ z.im → z.im ≤ 2 →
      ‖DirichletCharacter.LFunction χ z‖ ≤ 2 := by
  intro hre0 hre1 him0 him1
  by_cases hγ : DirichletCharacter.gammaFactor χ z = 0
  · rw [leaf_gammaFactor_zero_LFunction_zero_h7r2 χ hχ hq z hγ]
    rw [norm_zero]
    norm_num
  · rw [leaf_left_functional_equation_h7r2 χ hχ hq z]
    have hroot := leaf_rootNumber_norm_le_one_h7r2 χ hχ hq
    have hcert := leaf_reflected_certificate_h7r2 χ hχ hq z hre0 hre1 him0 him1 hγ
    calc
      ‖(17 : ℂ) ^ ((1 / 2 : ℂ) - z) * DirichletCharacter.rootNumber χ *
          (DirichletCharacter.LFunction χ⁻¹ (1 - z) *
            DirichletCharacter.gammaFactor χ⁻¹ (1 - z)) /
          DirichletCharacter.gammaFactor χ z‖
          = ‖(17 : ℂ) ^ ((1 / 2 : ℂ) - z)‖ * ‖DirichletCharacter.rootNumber χ‖ *
              (‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
                ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - z)‖) /
              ‖DirichletCharacter.gammaFactor χ z‖ := by
            simp only [norm_div, norm_mul]
      _ ≤ ‖(17 : ℂ) ^ ((1 / 2 : ℂ) - z)‖ * 1 *
              (‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
                ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - z)‖) /
              ‖DirichletCharacter.gammaFactor χ z‖ := by
            gcongr
      _ = ‖(17 : ℂ) ^ ((1 / 2 : ℂ) - z)‖ *
              ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ *
              ‖DirichletCharacter.gammaFactor χ⁻¹ (1 - z)‖ /
              ‖DirichletCharacter.gammaFactor χ z‖ := by
            rw [mul_one, ← mul_assoc]
      _ ≤ 2 := hcert

end LeanLab.HelfgottMajor.B1129S3_czh
