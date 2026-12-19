import LeanLab.HelfgottMajor.SPLIT_low_zero_L_norm_circle

/-!
# Split of the circle derivative leaves at conductors `13` and `17` by Cauchy's estimate, burst 20261129 S3

The file `SPLIT_low_zero_L_norm_circle` leaves, among others, the derivative LEAFs
`thirteen_L_deriv_circle_le` and `seventeen_L_deriv_circle_le`: for `χ` primitive modulo `13`,
respectively `17`, with a zero of `L(s, χ)` within `1/100` of `c = 1/2 + 0.88396 i`,
respectively `c = 1/2 + 0.39131 i`, `|L'(z, χ)| ≤ 10` whenever `|z - c| = 101/100`. These are
inputs to Platt's isolation of one low zero, cited in Helfgott arXiv 1305.2897v4 Section 4.6
page 56.

Here each is split by Cauchy's estimate, PROVED: `L` is entire for a nontrivial character, and
Mathlib `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on the circle of radius `r` about
`z` gives `|L'(z)| ≤ M / r` from `|L| ≤ M` on that circle, which lies in the closed disk
`|w - c| ≤ 101/100 + r` by the triangle inequality.

What remains is one size LEAF per conductor, keeping the parent hypotheses:
`|L(w, χ)| ≤ M` for `|w - c| ≤ 101/100 + r`, with the radius and bound chosen in the theorems
below so that `M / r = 10`. The twins `thirteen_L_deriv_circle_le_of_leaves` and
`seventeen_L_deriv_circle_le_of_leaves` have exactly the statements of the two parent leaves,
checked by `type_of%` and `rfl`.

At conductor `13` the margin is thin: the radius `1/2` is near optimal, the ratio of the
mpmath circle maximum to `r` being `≈ 9.87` at `r = 1/2` and `r = 0.55`, and larger at
`r = 0.4, 0.45, 0.6, 0.75, 1`. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LderivCauchy
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- Cauchy's estimate on a disk containing a circle: if `f` is entire, `r > 0`,
`‖f w‖ ≤ M` whenever `‖w - c‖ ≤ R + r`, and `‖z - c‖ = R`, then `‖f' z‖ ≤ M / r`. Proved, from
Mathlib `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le` on the circle of radius `r` about
`z` and the triangle inequality. -/
theorem norm_deriv_le_of_closedBall (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c z : ℂ)
    {R r M : ℝ} (hr : 0 < r) (hM : ∀ w, ‖w - c‖ ≤ R + r → ‖f w‖ ≤ M) (hz : ‖z - c‖ = R) :
    ‖deriv f z‖ ≤ M / r := by
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hf.diffContOnCl
    (fun w hw => hM w ?_)
  rw [mem_sphere_iff_norm] at hw
  calc ‖w - c‖ = ‖(w - z) + (z - c)‖ := by ring_nf
    _ ≤ ‖w - z‖ + ‖z - c‖ := norm_add_le _ _
    _ = R + r := by rw [hw, hz]; ring

/-! ## Conductor `13`, centre `c = 1/2 + 0.88396 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, size of `L` on a disk, the input of a Cauchy estimate: for `χ`
primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.88396 i`,
`|L(w, χ)| ≤ 5` for every `w` with `|w - c| ≤ 101/100 + 1 / 2`. Numerically, mpmath at
15 digits, for the character with `χ(2) = exp(5πi/6)`,
the maximum of `|L|` on the disk, attained on its boundary circle, is `≈ 4.93685` on 900 points, a thin margin; see the module notes.
Class MEDIUM: a certified bound for `L` on a disk reaching left of the critical strip. -/
theorem thirteen_L_norm_disk_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 101 / 100 + 1 / 2) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  -- By the maximum-modulus lemma it suffices to bound |L| on the circle
  -- |z - c| = 101/100 + 1/2 = 151/100. Numerically (mpmath, 15 digits) the maximum of |L| on
  -- this disk is ≈ 4.93685 for the character with χ(2) = exp(5πi/6) (the one satisfying the
  -- zero hypothesis), a thin margin under 5. The missing step is a certified numerical
  -- evaluation of L on this circle: L is a Hurwitz-zeta linear combination (equal to the
  -- Dirichlet series for Re s > 1) and needs explicit tail / gamma-factor bounds. Mathlib
  -- v4.35.0 has no numeric norm lemmas for `DirichletCharacter.LFunction` or `hurwitzZeta`,
  -- so this computational step is left as a sorry with the exact remaining goal exposed.
  -- See PROGRESS.md (BLOCKED, OUT OF REACH) for the evidence and searches.
  refine B1129S3_LnormCircle.norm_le_of_forall_sphere (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 88396 / 100000⟩ (by norm_num) (fun z hz => by sorry) w hw

/-- Twin of `B1129S3_LnormCircle.thirteen_L_deriv_circle_le`, exactly its statement, from the
LEAF `thirteen_L_norm_disk_le` by Cauchy's estimate on the circle of radius `1 / 2` about `z`. -/
theorem thirteen_L_deriv_circle_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  have h := norm_deriv_le_of_closedBall (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 88396 / 100000⟩ z (R := 101 / 100) (r := 1 / 2) (M := 5) (by norm_num)
    (fun w hw => thirteen_L_norm_disk_le χ hχ hq ρ₀ hL hd w hw) hz
  have h10 : (5 : ℝ) / (1 / 2) = 10 := by norm_num
  linarith

example : type_of% @thirteen_L_deriv_circle_le_of_leaves =
    type_of% @B1129S3_LnormCircle.thirteen_L_deriv_circle_le := rfl

/-! ## Conductor `17`, centre `c = 1/2 + 0.39131 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, size of `L` on a disk, the input of a Cauchy estimate: for `χ`
primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.39131 i`,
`|L(w, χ)| ≤ 5` for every `w` with `|w - c| ≤ 101/100 + 1/2`. Numerically, mpmath at
15 digits, for the character with `χ(3) = exp(-5πi/8)`,
the maximum of `|L|` on the disk, attained on its boundary circle, is `≈ 3.7085` on 300 points.
Class MEDIUM: a certified bound for `L` on a disk reaching left of the critical strip. -/
theorem seventeen_L_norm_disk_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100 + 1 / 2) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  -- By the maximum-modulus lemma it suffices to bound |L| on the circle
  -- |z - c| = 101/100 + 1/2 = 151/100. Numerically (mpmath, 15 digits) the maximum of |L| on
  -- this disk is ≈ 3.7085 for the character with χ(3) = exp(-5πi/8) (the one satisfying the
  -- zero hypothesis), a comfortable margin under 5. The missing step is a certified numerical
  -- evaluation of L on this circle: L is a Hurwitz-zeta linear combination (equal to the
  -- Dirichlet series for Re s > 1) and needs explicit tail / gamma-factor bounds. Mathlib
  -- v4.35.0 has no numeric norm lemmas for `DirichletCharacter.LFunction` or `hurwitzZeta`,
  -- so this computational step is left as a sorry with the exact remaining goal exposed.
  -- See PROGRESS.md (BLOCKED, OUT OF REACH) for the evidence and searches.
  refine B1129S3_LnormCircle.norm_le_of_forall_sphere (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 39131 / 100000⟩ (by norm_num) (fun z hz => by sorry) w hw

/-- Twin of `B1129S3_LnormCircle.seventeen_L_deriv_circle_le`, exactly its statement, from the
LEAF `seventeen_L_norm_disk_le` by Cauchy's estimate on the circle of radius `1/2` about `z`. -/
theorem seventeen_L_deriv_circle_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 39131 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  have h := norm_deriv_le_of_closedBall (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 39131 / 100000⟩ z (R := 101 / 100) (r := 1 / 2) (M := 5) (by norm_num)
    (fun w hw => seventeen_L_norm_disk_le χ hχ hq ρ₀ hL hd w hw) hz
  have h10 : (5 : ℝ) / (1 / 2) = 10 := by norm_num
  linarith

example : type_of% @seventeen_L_deriv_circle_le_of_leaves =
    type_of% @B1129S3_LnormCircle.seventeen_L_deriv_circle_le := rfl

end LeanLab.HelfgottMajor.B1129S3_LderivCauchy
