import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle

/-!
# Split of the conductor seventeen grid bound

The grid estimate `seventeen_L_grid_le` of `SPLIT_low_zero_L_norm_circle` is reduced to
separate certified bounds for the real and imaginary parts of the Dirichlet L-value at
each of the thirty-three grid points `circleMap c (101/100) (pi * k / 16)`, `|k| <= 16`,
with `c = 1/2 + 0.39131 i`. The assembly combines the two part bounds by the identity
`norm z = sqrt (re z ^ 2 + im z ^ 2)`: each part is at most `49 / 20`, and
`2 * (49 / 20) ^ 2 <= (7 / 2) ^ 2`.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- LEAF Real-part grid estimate. At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.39131 i`, the real part
of the Dirichlet L-value has absolute value at most `49 / 20`. This isolates the real
coordinate of each of the finitely many certified evaluations needed for the norm bound. -/
theorem seventeen_L_grid_re_le_F8985 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))).re| ≤ 49 / 20 := by
  sorry

/-- LEAF Imaginary-part grid estimate. At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.39131 i`, the imaginary
part of the Dirichlet L-value has absolute value at most `49 / 20`. This isolates the
imaginary coordinate of each of the finitely many certified evaluations needed for the
norm bound. -/
theorem seventeen_L_grid_im_le_F8985 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))).im| ≤ 49 / 20 := by
  sorry

/-- The conductor seventeen grid bound, assembled from its real and imaginary parts:
each part is at most `49 / 20`, and `sqrt (2 * (49 / 20) ^ 2) <= 7 / 2`. -/
theorem seventeen_L_grid_le_F8985 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0) (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) : ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  set z := DirichletCharacter.LFunction χ
    (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16)) with hz
  have hre := seventeen_L_grid_re_le_F8985 χ hχ hq ρ₀ hL hd k hk
  have him := seventeen_L_grid_im_le_F8985 χ hχ hq ρ₀ hL hd k hk
  rw [← hz] at hre him
  have hre2 : z.re ^ 2 ≤ ((49 : ℝ) / 20) ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hre
    have key : (z.re - (49 : ℝ) / 20) * (z.re + (49 : ℝ) / 20) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hhi) (by linarith)
    nlinarith [key]
  have him2 : z.im ^ 2 ≤ ((49 : ℝ) / 20) ^ 2 := by
    obtain ⟨jlo, jhi⟩ := abs_le.mp him
    have key : (z.im - (49 : ℝ) / 20) * (z.im + (49 : ℝ) / 20) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 jhi) (by linarith)
    nlinarith [key]
  have hconst : ((49 : ℝ) / 20) ^ 2 + ((49 : ℝ) / 20) ^ 2 ≤ (7 / 2 : ℝ) ^ 2 := by norm_num
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  exact ⟨by norm_num, by linarith⟩

#eval decide (2 * (49 / 20 : ℚ) ^ 2 ≤ (7 / 2 : ℚ) ^ 2)

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
