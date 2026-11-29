import LeanLab.HelfgottMajor.SPLIT_window_line_free_grid

/-!
# Cauchy estimate step for the derivative leaves of the window line

The leaves `line_deriv_three`, `line_deriv_four`, `line_deriv_five` of
`SPLIT_window_line_free_grid.lean` state `‖L'(1/2 + it, χ)‖ ≤ 2` for `1 ≤ t ≤ 2πe / q`,
Helfgott arXiv 1305.2897v4 section 4.6 page 56.

This file proves the Cauchy estimate step in the form needed by any such split:
`line_deriv_le_of_rect_sub_const`. If `‖L(z, χ) - A‖ ≤ M` on the closed rectangle
`1/2 - r ≤ Re z ≤ 1/2 + r`, `a - r ≤ Im z ≤ b + r`, then `‖L'(1/2 + it, χ)‖ ≤ M / r` for
`a ≤ t ≤ b`, since every circle of radius `r` about such a point lies in the rectangle, and the
derivative of `L - A` is `L'`. The case `A = 0` is the plain size bound form
`line_deriv_le_of_rect`.

The requested split with `A = 0` and one rectangle per conductor is BLOCKED: mpmath shows no
`r, M` with `M / r ≤ 2`. For `q = 3`, `t = 2πe / 3 ≈ 5.69` one has `|L(1/2 + it, χ)| ≈ 1.947`,
so `M / r ≥ 1.947 / r > 2` for `r < 0.97`, and on a grid of `r` from `1` to `5` the circle
maximum over `r` is at least `3.6` there. Similar for `q = 4, 5`. See the burst note `HelfgottMajor-S3-01-p2.md`.

No new sorry in this file. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_cauchy
open Complex Metric

variable {q : ℕ} [NeZero q]

/-- Cauchy estimate step, proved from `Complex.norm_deriv_le_of_forall_mem_sphere_norm_le`
applied to `z ↦ L(z, χ) - A`: a bound `‖L(z, χ) - A‖ ≤ M` on the closed rectangle
`[1/2 - r, 1/2 + r] × [a - r, b + r]` gives `‖L'(1/2 + it, χ)‖ ≤ M / r` for `a ≤ t ≤ b`. -/
theorem line_deriv_le_of_rect_sub_const (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1)
    {a b r M : ℝ} (A : ℂ) (hr : 0 < r)
    (hrect : ∀ z : ℂ, 1 / 2 - r ≤ z.re → z.re ≤ 1 / 2 + r → a - r ≤ z.im → z.im ≤ b + r →
      ‖DirichletCharacter.LFunction χ z - A‖ ≤ M)
    {t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ M / r := by
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  have hg : Differentiable ℂ (fun z => DirichletCharacter.LFunction χ z - A) :=
    hdiff.sub_const A
  rw [← deriv_sub_const (f := DirichletCharacter.LFunction χ) A]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hg.diffContOnCl
  intro z hz
  have hz' : ‖z - (1 / 2 + t * I)‖ = r := by
    rw [mem_sphere, dist_eq_norm] at hz
    exact hz
  have hre := Complex.abs_re_le_norm (z - (1 / 2 + t * I))
  have him := Complex.abs_im_le_norm (z - (1 / 2 + t * I))
  rw [hz'] at hre him
  simp only [sub_re, add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, sub_im, add_im,
    mul_im] at hre him
  norm_num at hre him
  rw [abs_le] at hre him
  exact hrect z (by linarith [hre.1]) (by linarith [hre.2]) (by linarith [him.1])
    (by linarith [him.2])

/-- Plain size bound form of the Cauchy estimate step, the case `A = 0` of
`line_deriv_le_of_rect_sub_const`: `‖L(z, χ)‖ ≤ M` on `[1/2 - r, 1/2 + r] × [a - r, b + r]`
gives `‖L'(1/2 + it, χ)‖ ≤ M / r` for `a ≤ t ≤ b`. -/
theorem line_deriv_le_of_rect (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1)
    {a b r M : ℝ} (hr : 0 < r)
    (hrect : ∀ z : ℂ, 1 / 2 - r ≤ z.re → z.re ≤ 1 / 2 + r → a - r ≤ z.im → z.im ≤ b + r →
      ‖DirichletCharacter.LFunction χ z‖ ≤ M)
    {t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ M / r :=
  line_deriv_le_of_rect_sub_const χ hχ1 0 hr (fun z h1 h2 h3 h4 => by
    rw [sub_zero]; exact hrect z h1 h2 h3 h4) ha hb

/-- The plain Cauchy bound is never below the value: for `r > 0`, a bound `‖L(z, χ)‖ ≤ M` on the
rectangle forces `‖L(1/2 + it, χ)‖ ≤ M`, so `M / r ≤ 2` needs `‖L(1/2 + it, χ)‖ ≤ 2 r`. This is
the first half of the obstruction recorded in the notes. Proved. -/
theorem value_le_of_rect (χ : DirichletCharacter ℂ q) {a b r M : ℝ} (hr : 0 < r)
    (hrect : ∀ z : ℂ, 1 / 2 - r ≤ z.re → z.re ≤ 1 / 2 + r → a - r ≤ z.im → z.im ≤ b + r →
      ‖DirichletCharacter.LFunction χ z‖ ≤ M)
    {t : ℝ} (ha : a ≤ t) (hb : t ≤ b) :
    ‖DirichletCharacter.LFunction χ (1 / 2 + t * I)‖ ≤ M := by
  apply hrect <;> simp <;> linarith

end LeanLab.HelfgottMajor.B1129S3_cauchy
