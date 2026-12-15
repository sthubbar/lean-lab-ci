import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle

/-!
# Split of the conductor thirteen grid bound

The grid estimate `thirteen_L_grid_le` of `SPLIT_low_zero_L_norm_circle` is reduced to
separate certified bounds for the real and imaginary parts of the Dirichlet L-value at
each of the thirty-three grid points `circleMap c (101/100) (pi * k / 16)`, `|k| <= 16`,
with `c = 1/2 + 0.88396 i`.  The assembly combines the two part bounds by the identity
`norm z = sqrt (re z ^ 2 + im z ^ 2)`: each part is at most `49 / 20`, and
`2 * (49 / 20) ^ 2 <= (7 / 2) ^ 2`.
AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- The grid endpoint with index sixteen lies in the left half-plane. -/
theorem thirteen_grid_left_endpoint_F7046 :
    circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * (16 : ℤ) / 16) =
      (⟨-51 / 100, 88396 / 100000⟩ : ℂ) := by
  norm_num [circleMap, Complex.exp_mul_I]
  apply Complex.ext <;> norm_num

/-- LEAF: Real-part grid estimate.  At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.88396 i`, the real part
of the Dirichlet L-value has absolute value at most `49 / 20`.  Strictly easier than the
target norm bound, since the norm is at most `sqrt 2` times this constant.  Numerically,
mpmath at 15 digits gives a maximum real-part absolute value near `1.87`.  A finite
rigorous interval evaluation of `L` at the thirty-three points certifies it. -/
theorem thirteen_L_grid_re_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))).re| ≤ 49 / 20 := by
  apply (Complex.abs_re_le_norm _).trans
  sorry

/-- LEAF: Imaginary-part grid estimate.  At every one of the thirty-three grid points
`c + (101/100) e^{i pi k / 16}` on the circle around `c = 1/2 + 0.88396 i`, the imaginary
part of the Dirichlet L-value has absolute value at most `49 / 20`.  Strictly easier than
the target norm bound, since the norm is at most `sqrt 2` times this constant.
Numerically, mpmath at 15 digits gives a maximum imaginary-part absolute value near
`0.42`.  A finite rigorous interval evaluation of `L` at the thirty-three points
certifies it. -/
theorem thirteen_L_grid_im_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) :
    |(DirichletCharacter.LFunction χ
      (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))).im| ≤ 49 / 20 := by
  apply (Complex.abs_im_le_norm _).trans
  sorry

/-- The conductor thirteen grid bound, assembled from its real and imaginary parts:
each part is at most `49 / 20`, and `sqrt (2 * (49 / 20) ^ 2) <= 7 / 2`. -/
theorem thirteen_L_grid_le_F7046 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0) (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk : |k| ≤ 16) : ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  set z := DirichletCharacter.LFunction χ
    (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16)) with hz
  have hre := thirteen_L_grid_re_le_F7046 χ hχ hq ρ₀ hL hd k hk
  have him := thirteen_L_grid_im_le_F7046 χ hχ hq ρ₀ hL hd k hk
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

end LeanLab.HelfgottMajor.B1129S3_LnormCircle

#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_grid_left_endpoint_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_re_le_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_im_le_F7046
#print axioms LeanLab.HelfgottMajor.B1129S3_LnormCircle.thirteen_L_grid_le_F7046
