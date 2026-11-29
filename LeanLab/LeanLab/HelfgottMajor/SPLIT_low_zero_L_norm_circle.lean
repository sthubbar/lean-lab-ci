import LeanLab.HelfgottMajor.SPLIT_low_zero_deriv_bounds_thirteen_seventeen

/-!
# Split of the disk size leaves at conductors `13` and `17` by maximum modulus, burst 20261129 S3

The file `SPLIT_low_zero_deriv_bounds_thirteen_seventeen` reduces the derivative enclosures
used in Platt's isolation of one low zero of `L(s, χ)` for `χ` primitive modulo `13`,
respectively `17`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56, to the size LEAFs
`thirteen_L_norm_le` and `seventeen_L_norm_le`: `|L(w, χ)| ≤ 5` on the closed disk
`|w - c| ≤ 101/100`, at `c = 1/2 + 0.88396 i`, respectively `c = 1/2 + 0.39131 i`.

Here each is split by the maximum modulus principle, PROVED: `L` is entire for a nontrivial
character, and Mathlib `Complex.norm_le_of_forall_mem_frontier_norm_le` on the bounded open
ball `ball c (101/100)`, with `frontier_ball` and `closure_ball`, reduces the closed disk to its
boundary circle `|w - c| = 101/100`.

The circle bound is then split by grid plus Lipschitz along the angle, PROVED: writing
`w = c + R e^{iθ}` with `θ = arg (w - c)` and `k = round (θ N / π)`, the grid angle `π k / N`
with `|k| ≤ N` is within `π / (2N)` of `θ`, and the mean value inequality for
`t ↦ f (c + R e^{it})`, whose derivative has norm `R |f'(c + R e^{it})|`, gives
`|f(w)| ≤ B + R D π / (2N)` from `|f'| ≤ D` on the circle and `|f| ≤ B` at the grid points.
With `R = 101/100`, `N = 16`, `D = 10`, `B = 7/2` and `π ≤ 4` this is `≤ 7/2 + 1.2625 ≤ 5`.

What remains is two LEAFs per conductor, keeping the parent hypotheses: the derivative bound
`|L'(z)| ≤ 10` for `|z - c| = 101/100`, and the grid bound `|L(c + (101/100) e^{iπk/16})| ≤ 7/2`
for the `33` integers `|k| ≤ 16`. Numerically, mpmath at 15 digits, for the character with the
zero, the maximum of `|L'|` on the circle is `≈ 3.7544` at conductor `13` and `≈ 2.6398` at
conductor `17`, on 200 points, and the grid maxima are `≈ 1.8801` and `≈ 1.4101`.

The twins `thirteen_L_norm_le_of_leaves` and `seventeen_L_norm_le_of_leaves` have exactly the
statements of the two parent leaves, checked by `type_of%` and `rfl`. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_LnormCircle
open Complex Metric Real

variable {q : ℕ} [NeZero q]

/-- Maximum modulus on a closed disk: if `f` is entire, `R > 0`, and `‖f w‖ ≤ M` whenever
`‖w - c‖ = R`, then `‖f w‖ ≤ M` whenever `‖w - c‖ ≤ R`. Proved, from Mathlib
`Complex.norm_le_of_forall_mem_frontier_norm_le` on `ball c R`. -/
theorem norm_le_of_forall_sphere (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : ∀ w, ‖w - c‖ = R → ‖f w‖ ≤ M) (w : ℂ) (hw : ‖w - c‖ ≤ R) :
    ‖f w‖ ≤ M := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball c R) isBounded_ball
    hf.diffContOnCl (fun z hz => ?_) ?_
  · rw [frontier_ball c hR.ne'] at hz
    exact hM z (by simpa [mem_sphere_iff_norm] using hz)
  · rw [closure_ball c hR.ne']
    simpa [mem_closedBall, dist_eq_norm] using hw

/-- Grid plus Lipschitz along the angle on a circle: if `f` is entire, `R > 0`, `N > 0`,
`‖f' z‖ ≤ D` whenever `‖z - c‖ = R`, and `‖f (c + R e^{iπk/N})‖ ≤ B` for every integer `k`
with `|k| ≤ N`, then `‖f w‖ ≤ B + R D π / (2N)` whenever `‖w - c‖ = R`. Proved, by the nearest
grid angle to `arg (w - c)` and the mean value inequality for `t ↦ f (circleMap c R t)`. -/
theorem norm_le_on_sphere_of_grid (f : ℂ → ℂ) (hf : Differentiable ℂ f) (c : ℂ) {R D B : ℝ}
    (N : ℕ) (hN : 0 < N) (hR : 0 < R)
    (hD : ∀ z, ‖z - c‖ = R → ‖deriv f z‖ ≤ D)
    (hB : ∀ k : ℤ, |k| ≤ N → ‖f (circleMap c R (π * k / N))‖ ≤ B)
    (w : ℂ) (hw : ‖w - c‖ = R) : ‖f w‖ ≤ B + R * D * (π / (2 * N)) := by
  set θ := arg (w - c) with hθ
  have hwθ : circleMap c R θ = w := by
    have h := norm_mul_exp_arg_mul_I (w - c)
    rw [hw] at h
    simp only [circleMap]
    rw [h]; ring
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set x := θ * N / π with hx
  set k := round x with hk
  have hxk : |x - k| ≤ 1 / 2 := abs_sub_round x
  have hxN : |x| ≤ N := by
    rw [hx, abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos hNr]
    rw [div_le_iff₀ pi_pos]
    have := abs_arg_le_pi (w - c)
    nlinarith
  have hkN : |k| ≤ (N : ℤ) := by
    have h1 : |(k : ℝ)| < (N : ℝ) + 1 := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) x
      rw [abs_sub_comm] at hxk
      linarith
    have h2 : |(k : ℝ)| = ((|k| : ℤ) : ℝ) := by push_cast; rfl
    rw [h2] at h1
    have h3 : (|k| : ℤ) < (N : ℤ) + 1 := by exact_mod_cast h1
    omega
  have hdist : |θ - π * k / N| ≤ π / (2 * N) := by
    have : θ - π * k / N = (π / N) * (x - k) := by
      rw [hx]; field_simp
    rw [this, abs_mul, abs_of_pos (div_pos pi_pos hNr)]
    calc π / N * |x - k| ≤ π / N * (1 / 2) :=
          mul_le_mul_of_nonneg_left hxk (div_pos pi_pos hNr).le
      _ = π / (2 * N) := by field_simp
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (circleMap c R 0) (by
    have := circleMap_mem_sphere c hR.le 0
    simpa [mem_sphere_iff_norm] using this))
  have hmvt : ‖f (circleMap c R θ) - f (circleMap c R (π * k / N))‖ ≤
      R * D * ‖θ - π * k / N‖ := by
    have hder : ∀ t : ℝ, HasDerivAt (fun t => f (circleMap c R t))
        (deriv f (circleMap c R t) * (circleMap 0 R t * I)) t := fun t =>
      (hf (circleMap c R t)).hasDerivAt.comp t (hasDerivAt_circleMap c R t)
    refine (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hder t).differentiableAt) (fun t _ => ?_) (Set.mem_univ _) (Set.mem_univ _)
    rw [(hder t).deriv, norm_mul, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hR, mul_comm R D]
    exact mul_le_mul_of_nonneg_right (hD _ (by
      have := circleMap_mem_sphere c hR.le t
      simpa [mem_sphere_iff_norm] using this)) hR.le
  rw [hwθ] at hmvt
  have hg := hB k hkN
  calc ‖f w‖ = ‖(f w - f (circleMap c R (π * k / N))) + f (circleMap c R (π * k / N))‖ := by
        ring_nf
    _ ≤ ‖f w - f (circleMap c R (π * k / N))‖ + ‖f (circleMap c R (π * k / N))‖ :=
        norm_add_le _ _
    _ ≤ R * D * ‖θ - π * k / N‖ + B := add_le_add hmvt hg
    _ ≤ R * D * (π / (2 * N)) + B := by
        have := mul_le_mul_of_nonneg_left
          (show ‖θ - π * k / N‖ ≤ π / (2 * N) by rw [Real.norm_eq_abs]; exact hdist)
          (mul_nonneg hR.le hD0)
        linarith
    _ = B + R * D * (π / (2 * N)) := by ring

/-! ## Conductor `13`, centre `c = 1/2 + 0.88396 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, derivative of `L` on a circle, the Lipschitz input of a grid
bound: for `χ` primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.88396 i`, `|L'(z, χ)| ≤ 10` for every `z` with `|z - c| = 101/100`. Numerically, mpmath at
15 digits, for the character with `χ(2) = exp(5πi/6)`, the one with a zero in the small disk, the
maximum of `|L'|` on that circle is `≈ 3.7544` on 200 points. Class MEDIUM: a certified bound
for `L'` on a circle, for instance by a Cauchy estimate on a larger circle. -/
theorem thirteen_L_deriv_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `13`, values of `L` at `33` grid points of a circle: for `χ`
primitive modulo `13` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.88396 i`,
`|L(c + (101/100) e^{iπk/16}, χ)| ≤ 7/2` for every integer `k` with `|k| ≤ 16`. Numerically,
mpmath at 15 digits, for the character with `χ(2) = exp(5πi/6)` the maximum over the grid is
`≈ 1.8801`. Class EASY: `33` certified evaluations of `L`. -/
theorem thirteen_L_grid_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 88396 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- Circle bound at conductor `13`: `|L(w, χ)| ≤ 5` for every `w` with `|w - c| = 101/100`.
Proved from the LEAFs `thirteen_L_deriv_circle_le` and `thirteen_L_grid_le` by
`norm_le_on_sphere_of_grid` with `N = 16`. Numerically the maximum of `|L|` on the circle is
`≈ 1.8895` on 400 points. -/
theorem thirteen_L_norm_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  have h := norm_le_on_sphere_of_grid (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 88396 / 100000⟩ (R := 101 / 100) (D := 10) (B := 7 / 2) 16 (by norm_num) (by norm_num)
    (fun z hz => thirteen_L_deriv_circle_le χ hχ hq ρ₀ hL hd z hz)
    (fun k hk => by
      have := thirteen_L_grid_le χ hχ hq ρ₀ hL hd k (by exact_mod_cast hk)
      simpa using this) w hw
  have hpi := Real.pi_le_four
  have : (101 / 100 : ℝ) * 10 * (π / (2 * ((16 : ℕ) : ℝ))) ≤ 3 / 2 := by
    push_cast
    nlinarith [Real.pi_pos]
  linarith

/-- Twin of `B1129S3_derivBounds.thirteen_L_norm_le`, exactly its statement, from the LEAFs
`thirteen_L_deriv_circle_le` and `thirteen_L_grid_le` and the maximum modulus principle. -/
theorem thirteen_L_norm_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 88396 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 :=
  norm_le_of_forall_sphere _ (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _
    (by norm_num) (fun z hz => thirteen_L_norm_circle_le χ hχ hq ρ₀ hL hd z hz) w hw

example : type_of% @thirteen_L_norm_le_of_leaves =
    type_of% @B1129S3_derivBounds.thirteen_L_norm_le := rfl

/-! ## Conductor `17`, centre `c = 1/2 + 0.39131 i` -/

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, derivative of `L` on a circle, the Lipschitz input of a grid
bound: for `χ` primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of
`c = 1/2 + 0.39131 i`, `|L'(z, χ)| ≤ 10` for every `z` with `|z - c| = 101/100`. Numerically, mpmath at
15 digits, for the character with `χ(3) = exp(-5πi/8)`, the one with a zero in the small disk, the
maximum of `|L'|` on that circle is `≈ 2.6398` on 200 points. Class MEDIUM: a certified bound
for `L'` on a circle, for instance by a Cauchy estimate on a larger circle. -/
theorem seventeen_L_deriv_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 39131 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by
  sorry

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
isolation step for conductor `17`, values of `L` at `33` grid points of a circle: for `χ`
primitive modulo `17` such that `L(s, χ)` has a zero within `1/100` of `c = 1/2 + 0.39131 i`,
`|L(c + (101/100) e^{iπk/16}, χ)| ≤ 7/2` for every integer `k` with `|k| ≤ 16`. Numerically,
mpmath at 15 digits, for the character with `χ(3) = exp(-5πi/8)` the maximum over the grid is
`≈ 1.4101`. Class EASY: `33` certified evaluations of `L`. -/
theorem seventeen_L_grid_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (k : ℤ)
    (hk : |k| ≤ 16) :
    ‖DirichletCharacter.LFunction χ (circleMap ⟨1 / 2, 39131 / 100000⟩ (101 / 100) (π * k / 16))‖ ≤ 7 / 2 := by
  sorry

/-- Circle bound at conductor `17`: `|L(w, χ)| ≤ 5` for every `w` with `|w - c| = 101/100`.
Proved from the LEAFs `seventeen_L_deriv_circle_le` and `seventeen_L_grid_le` by
`norm_le_on_sphere_of_grid` with `N = 16`. Numerically the maximum of `|L|` on the circle is
`≈ 1.4116` on 400 points. -/
theorem seventeen_L_norm_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ = 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by
  have h := norm_le_on_sphere_of_grid (DirichletCharacter.LFunction χ)
    (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num)))
    ⟨1 / 2, 39131 / 100000⟩ (R := 101 / 100) (D := 10) (B := 7 / 2) 16 (by norm_num) (by norm_num)
    (fun z hz => seventeen_L_deriv_circle_le χ hχ hq ρ₀ hL hd z hz)
    (fun k hk => by
      have := seventeen_L_grid_le χ hχ hq ρ₀ hL hd k (by exact_mod_cast hk)
      simpa using this) w hw
  have hpi := Real.pi_le_four
  have : (101 / 100 : ℝ) * 10 * (π / (2 * ((16 : ℕ) : ℝ))) ≤ 3 / 2 := by
    push_cast
    nlinarith [Real.pi_pos]
  linarith

/-- Twin of `B1129S3_derivBounds.seventeen_L_norm_le`, exactly its statement, from the LEAFs
`seventeen_L_deriv_circle_le` and `seventeen_L_grid_le` and the maximum modulus principle. -/
theorem seventeen_L_norm_le_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 :=
  norm_le_of_forall_sphere _ (DirichletCharacter.differentiable_LFunction
      (B1129S3_derivBounds.ne_one_of_isPrimitive hχ (by rw [hq]; norm_num))) _
    (by norm_num) (fun z hz => seventeen_L_norm_circle_le χ hχ hq ρ₀ hL hd z hz) w hw

example : type_of% @seventeen_L_norm_le_of_leaves =
    type_of% @B1129S3_derivBounds.seventeen_L_norm_le := rfl

end LeanLab.HelfgottMajor.B1129S3_LnormCircle
