import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle

/-!
# Split of `seventeen_L_grid_le` into six arc leaves, FREE-nv-15 task6107

The target `seventeen_L_grid_le` in `SPLIT_low_zero_L_norm_circle` bounds the Dirichlet
`L`-function at the `33` grid points `s_k = c + (101/100) * exp(i * pi * k / 16)` of the circle
centred at `c = 1/2 + 0.39131 i` of radius `101/100`, for a primitive character modulo `17`
whose `L`-function has a zero within `1/100` of `c`: `|L(s_k, χ)| ≤ 7/2` for `|k| ≤ 16`.

The grid real parts are `0.5 + 1.01 * cos(pi * k / 16)`, so the circle splits into three
regimes by real part, each a contiguous run of `k`:
* the right arc `|k| ≤ 5`, where `Re s_k ≥ 1.06` and the Dirichlet series converges;
* the critical strip `6 ≤ |k| ≤ 10`, where `0.11 ≤ Re s_k ≤ 0.89`;
* the left arc `11 ≤ |k| ≤ 16`, where `Re s_k < 0` and the functional equation reflects to
  real part `> 1`.

This gives six LEAF lemmas, one per contiguous block of `k`, each strictly easier than the
target because it carries the extra hypothesis that `k` lies in its block. The assembly
theorem `seventeen_L_grid_le_F6107` has exactly the statement of the target, checked by
`type_of%` and `rfl`, and is proved from the leaves by case analysis with `omega`. No leaf is
proved here: each block still needs certified evaluations of `L` at its grid points, and they
are left open for other workers. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- LEAF. Left arc of the circle, block `k ≤ -11` (with `|k| ≤ 16`): at these grid points the
real part of `s` is negative, between `-0.51` and `-0.07`. Step of the argument: reflect with
the functional equation, which takes `s` to `1 - s` with real part between `1.07` and `1.51`,
where the Dirichlet series converges absolutely, and bound the gamma factor ratio on the block. -/
theorem seventeen_L_grid_le_leaf_left_low (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : -16 ≤ k) (hk2 : k ≤ -11) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- LEAF. Left half of the critical strip, block `-10 ≤ k ≤ -6`: at these grid points
`0.11 ≤ Re s ≤ 0.89` and the imaginary part is negative, between `-0.62` and `-0.54`. Step of
the argument: a convexity (three-lines) bound for `L` between the boundary lines `Re s = 0`
and `Re s = 1`, or a direct bound of the Hurwitz zeta representation at the six points. -/
theorem seventeen_L_grid_le_leaf_strip_low (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : -10 ≤ k) (hk2 : k ≤ -6) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- LEAF. Lower right arc of the circle, block `-5 ≤ k ≤ 0`: at these grid points the real
part is at least `1.06`, so the Dirichlet series converges absolutely. Step of the argument:
bound `|L(s, χ)|` by the absolute series with a sharp tail estimate, a certified evaluation
at the six points. -/
theorem seventeen_L_grid_le_leaf_arc_low (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : -5 ≤ k) (hk2 : k ≤ 0) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- LEAF. Upper right arc of the circle, block `0 ≤ k ≤ 5`: at these grid points the real
part is at least `1.06`, so the Dirichlet series converges absolutely. Step of the argument:
bound `|L(s, χ)|` by the absolute series with a sharp tail estimate, a certified evaluation
at the six points. -/
theorem seventeen_L_grid_le_leaf_arc_high (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : 0 ≤ k) (hk2 : k ≤ 5) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- LEAF. Right half of the critical strip, block `6 ≤ k ≤ 10`: at these grid points
`0.11 ≤ Re s ≤ 0.89` and the imaginary part is positive, between `1.32` and `1.40`. Step of
the argument: a convexity (three-lines) bound for `L` between the boundary lines `Re s = 0`
and `Re s = 1`, or a direct bound of the Hurwitz zeta representation at the five points. -/
theorem seventeen_L_grid_le_leaf_strip_high (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : 6 ≤ k) (hk2 : k ≤ 10) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- LEAF. Right arc of the circle, block `11 ≤ k ≤ 16` (with `|k| ≤ 16`): at these grid points
the real part of `s` is negative, between `-0.51` and `-0.07`. Step of the argument: reflect
with the functional equation, which takes `s` to `1 - s` with real part between `1.07` and
`1.51`, where the Dirichlet series converges absolutely, and bound the gamma factor ratio on
the block. -/
theorem seventeen_L_grid_le_leaf_left_high (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ) (hk1 : 11 ≤ k) (hk2 : k ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- Assembly of `seventeen_L_grid_le` from the six arc leaves. Every integer `k` with
`|k| ≤ 16` falls in one of the six blocks, and the corresponding leaf gives the bound. -/
theorem seventeen_L_grid_le_F6107 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hk
  by_cases h1 : k ≤ -11
  · exact seventeen_L_grid_le_leaf_left_low χ hχ hq ρ₀ hL hd k (by omega) (by omega)
  by_cases h2 : k ≤ -6
  · exact seventeen_L_grid_le_leaf_strip_low χ hχ hq ρ₀ hL hd k (by omega) (by omega)
  by_cases h3 : k ≤ 0
  · exact seventeen_L_grid_le_leaf_arc_low χ hχ hq ρ₀ hL hd k (by omega) (by omega)
  by_cases h4 : k ≤ 5
  · exact seventeen_L_grid_le_leaf_arc_high χ hχ hq ρ₀ hL hd k (by omega) (by omega)
  by_cases h5 : k ≤ 10
  · exact seventeen_L_grid_le_leaf_strip_high χ hχ hq ρ₀ hL hd k (by omega) (by omega)
  · exact seventeen_L_grid_le_leaf_left_high χ hχ hq ρ₀ hL hd k (by omega) (by omega)

/-- The assembly has exactly the statement of the target `seventeen_L_grid_le`. -/
example : type_of% @seventeen_L_grid_le_F6107 = type_of% @seventeen_L_grid_le := rfl

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
