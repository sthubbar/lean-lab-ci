import LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty

/-!
# Grid plus Lipschitz split of the three critical segment leaves

The leaves `window_line_free_three`, `window_line_free_four`, `window_line_free_five` of
`SPLIT_card6_one6_window_empty.lean` state that `L(1/2 + it, χ) ≠ 0` for `1 < t ≤ 2πe / q`, for a
primitive `χ` modulo `q ∈ {3, 4, 5}`. Helfgott arXiv 1305.2897v4 section 4.6 page 56 reduces the
window to this segment by Platt's verification.

The standard numerical reduction used here is grid plus Lipschitz: if `g(t) = L(1/2 + it, χ)` has
`‖g'(t)‖ ≤ K` on `[1, T]` and `‖g(1 + kh)‖ ≥ m` at every grid point `1 + kh ≤ T`, with `K h < m`,
then the mean value inequality on `[1 + kh, T]` gives `‖g(t)‖ ≥ m - K h > 0`. This step,
`ne_zero_of_grid_lipschitz`, is proved. The constants are `h = 1/5`, `K = 2`, `m = 1/2`, so
`K h = 2/5 < 1/2`, for all three conductors.

Per conductor two leaves remain: a grid value bound and a derivative bound on the segment
`1 ≤ t ≤ 2πe / q`. Numerics with mpmath at 30 digits, see the burst note `HelfgottMajor-S3-01.md`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_grid
open Complex Set

variable {q : ℕ} [NeZero q]

/-- Grid plus Lipschitz, the standard numerical reduction: a function on `[a, b]` with derivative
of norm at most `K`, and of norm at least `m` at every grid point `a + kh ≤ b`, with `K h < m`,
has no zero on `[a, b]`. Proved from the mean value inequality
`norm_image_sub_le_of_norm_deriv_le_segment'` on `[a + kh, b]`, `k = ⌊(t - a) / h⌋`. -/
theorem ne_zero_of_grid_lipschitz {g g' : ℝ → ℂ} {a b K m h : ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hK : ∀ x ∈ Icc a b, ‖g' x‖ ≤ K)
    (hh : 0 < h) (hKh : K * h < m)
    (hgrid : ∀ k : ℕ, a + k * h ≤ b → m ≤ ‖g (a + k * h)‖) :
    ∀ t ∈ Icc a b, g t ≠ 0 := by
  intro t ht
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK t ht)
  have h0 : 0 ≤ (t - a) / h := div_nonneg (by linarith [ht.1]) hh.le
  have hfl : ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) ≤ (t - a) / h := Nat.floor_le h0
  have hlt : (t - a) / h < ((⌊(t - a) / h⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  set k : ℕ := ⌊(t - a) / h⌋₊ with hk
  have hc1 : a + k * h ≤ t := by
    have := (le_div_iff₀ hh).mp hfl
    linarith
  have hc2 : t - (a + k * h) < h := by
    have := (div_lt_iff₀ hh).mp hlt
    nlinarith
  have hab : a + k * h ≤ b := hc1.trans ht.2
  have ha : a ≤ a + k * h := by
    have : 0 ≤ (k : ℝ) * h := by positivity
    linarith
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
    (a := a + k * h) (b := b) (C := K)
    (fun x hx => (hg x ⟨ha.trans hx.1, hx.2⟩).hasDerivWithinAt)
    (fun x hx => hK x ⟨ha.trans hx.1, hx.2.le⟩) t ⟨hc1, ht.2⟩
  have hgk := hgrid k hab
  intro hz
  rw [hz, zero_sub, norm_neg] at hmvt
  have : K * (t - (a + k * h)) ≤ K * h := mul_le_mul_of_nonneg_left hc2.le hK0
  linarith

/-- A primitive character of conductor `q ≠ 1` is not the trivial character, since the trivial
character has conductor `1`. Proved, no input. -/
theorem ne_one_of_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  apply hq
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

/-- The line form of the grid plus Lipschitz reduction for `L(1/2 + it, χ)`, `χ ≠ 1`: the
derivative of `t ↦ L(1/2 + it, χ)` is `i L'(1/2 + it, χ)`, of norm `‖L'(1/2 + it, χ)‖`. Proved
from `ne_zero_of_grid_lipschitz`. -/
theorem line_ne_zero_of_grid (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) {T K m h : ℝ}
    (hh : 0 < h) (hKh : K * h < m)
    (hK : ∀ t : ℝ, 1 ≤ t → t ≤ T →
      ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ K)
    (hgrid : ∀ k : ℕ, 1 + k * h ≤ T →
      m ≤ ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * h : ℝ) : ℂ) * I)‖)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ T) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 := by
  have hdiff := DirichletCharacter.differentiable_LFunction hχ1
  have hderiv : ∀ x ∈ Icc (1 : ℝ) T,
      HasDerivAt (fun y : ℝ => DirichletCharacter.LFunction χ (1 / 2 + y * I))
        (deriv (DirichletCharacter.LFunction χ) (1 / 2 + x * I) * I) x := by
    intro x _
    have hin : HasDerivAt (fun y : ℝ => (1 / 2 : ℂ) + (y : ℂ) * I) I x := by
      have h1 := ((hasDerivAt_id x).ofReal_comp.mul_const I).const_add (1 / 2 : ℂ)
      simpa using h1
    exact (hdiff _).hasDerivAt.comp x hin
  have hK' : ∀ x ∈ Icc (1 : ℝ) T,
      ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + x * I) * I‖ ≤ K := by
    intro x hx
    rw [norm_mul, Complex.norm_I, mul_one]
    exact hK x hx.1 hx.2
  exact ne_zero_of_grid_lipschitz (g := fun y : ℝ => DirichletCharacter.LFunction χ (1 / 2 + y * I))
    hderiv hK' hh hKh hgrid t ⟨ht1, ht⟩

/-- LEAF: grid value step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `3`: at the grid points
`t = 1 + k/5 ≤ 2πe / 3`, `k = 0, ..., 23`, the primitive character modulo `3` has
`|L(1/2 + it, χ)| ≥ 1/2`. Numerically the minimum over the grid is about `0.5995`.
Class MEDIUM: 24 certified evaluations of one `L`-function. -/
theorem line_grid_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  have hq' : q = 3 := hq
  sorry

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `3`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 3` and the primitive character modulo `3`. Numerically the maximum is about
`1.005`. Class MEDIUM: a Cauchy estimate or a partial summation bound on a segment. -/
theorem line_deriv_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  sorry

/-- LEAF: grid value step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `4`: at the grid points
`t = 1 + k/5 ≤ 2πe / 4`, `k = 0, ..., 16`, the primitive character modulo `4` has
`|L(1/2 + it, χ)| ≥ 1/2`. Numerically the minimum over the grid is about `0.8146`.
Class MEDIUM: 17 certified evaluations of one `L`-function. -/
theorem line_grid_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  sorry

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `4`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 4` and the primitive character modulo `4`. Numerically the maximum is about
`0.804`. Class MEDIUM: a Cauchy estimate or a partial summation bound on a segment. -/
theorem line_deriv_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  sorry

/-- LEAF: grid value step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `5`: at the grid points
`t = 1 + k/5 ≤ 2πe / 5`, `k = 0, ..., 12`, each of the three primitive characters modulo `5` has
`|L(1/2 + it, χ)| ≥ 1/2`. Numerically the minimum over the grid is about `1.038`, `0.553` and
`0.643` for `χ(2) = i, -1, -i`. Class MEDIUM: 39 certified evaluations of three
`L`-functions. -/
theorem line_grid_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  sorry

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `5`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 5` and each of the three primitive characters modulo `5`. Numerically the
maximum is about `1.028`, `1.178` and `0.719` for `χ(2) = i, -1, -i`. Class MEDIUM: a Cauchy
estimate or a partial summation bound on a segment. -/
theorem line_deriv_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  sorry

/-- Twin of the leaf `window_line_free_three`, same statement, proved from the leaves
`line_grid_three` and `line_deriv_three` by grid plus Lipschitz with `h = 1/5`, `K = 2`,
`m = 1/2`. -/
theorem window_line_free_three_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid χ (ne_one_of_isPrimitive χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_three χ hχ hq h1 h2) (line_grid_three χ hχ hq) ht1.le ht

/-- Twin of the leaf `window_line_free_four`, same statement, proved from the leaves
`line_grid_four` and `line_deriv_four` by grid plus Lipschitz with `h = 1/5`, `K = 2`,
`m = 1/2`. -/
theorem window_line_free_four_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid χ (ne_one_of_isPrimitive χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_four χ hχ hq h1 h2) (line_grid_four χ hχ hq) ht1.le ht

/-- Twin of the leaf `window_line_free_five`, same statement, proved from the leaves
`line_grid_five` and `line_deriv_five` by grid plus Lipschitz with `h = 1/5`, `K = 2`,
`m = 1/2`. -/
theorem window_line_free_five_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid χ (ne_one_of_isPrimitive χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_five χ hχ hq h1 h2) (line_grid_five χ hχ hq) ht1.le ht

example : type_of% @window_line_free_three_of_leaves =
    type_of% @LeanLab.HelfgottMajor.ZeroCount1623.window_line_free_three := rfl
example : type_of% @window_line_free_four_of_leaves =
    type_of% @LeanLab.HelfgottMajor.ZeroCount1623.window_line_free_four := rfl
example : type_of% @window_line_free_five_of_leaves =
    type_of% @LeanLab.HelfgottMajor.ZeroCount1623.window_line_free_five := rfl

end LeanLab.HelfgottMajor.B1129S3_grid
