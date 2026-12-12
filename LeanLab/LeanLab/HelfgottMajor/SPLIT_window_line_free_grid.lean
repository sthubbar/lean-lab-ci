import LeanLab.HelfgottMajor.SPLIT_SPLIT_window_line_free_grid_813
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

Lean proves the grid value bounds at all 80 row and index pairs. The derivative bounds use
finite rational checks of the 81 period derivative. The new split module proves the initial
samples and the last sample of each row. Its numbered batches contain the remaining checks.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_grid
open Complex Set LeanLab.HelfgottMajor.Window813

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
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `3`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 3` and the primitive character modulo `3`. Numerically the maximum is about
`1.005`. Class MEDIUM: a Cauchy estimate or a partial summation bound on a segment. -/
theorem line_deriv_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply deriv_of_row_samples χ (ne_one_of_isPrimitive χ hχ (by decide)) (by decide) ht1 ht
  intro j hj k hk i
  let d := 200*k+i.val
  let m := 1000+d
  let u : ℚ := (m : ℚ)/1000
  have hu : 1 ≤ u := by dsimp [u,m]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) d]
  have hdmax : d ≤ 4800 := by dsimp [d]; omega
  have hu6 : u ≤ 6 := by
    dsimp [u,m]; push_cast
    linarith [show (d : ℚ) ≤ 4800 by exact_mod_cast hdmax]
  have hcast : ((1+(k : ℝ)/5+(i.val : ℝ)/1000 : ℝ) : ℂ) = (u : ℂ) := by
    dsimp [u,m,d]; push_cast; ring
  rw [hcast]
  have exclude {r : Fin 5} {start len : ℕ}
      (block : ∀ b : Fin len, fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [rowMod] at hj
  · apply sample_of_rational 0 u hu hu6
    rw [← fastSample_square_eq 0 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (edge_samples 0).1 b) bad
    have hend : d ≠ 4800 := by
      intro h
      apply bad
      change fastSampleSquare 0 (1000+d) ≤ _
      rw [h]
      have hh := (edge_samples (⟨0,by decide⟩ : Fin 5)).2
      rw [show rowLastIndex (⟨0,by decide⟩ : Fin 5) = 4800 by decide +kernel] at hh
      exact hh
    have h1 := exclude samples_three_quadratic_5_804 bad
    have h2 := exclude samples_three_quadratic_805_1604 bad
    have h3 := exclude samples_three_quadratic_1605_2404 bad
    have h4 := exclude samples_three_quadratic_2405_3204 bad
    have h5 := exclude samples_three_quadratic_3205_4004 bad
    have h6 := exclude samples_three_quadratic_4005_4799 bad
    omega

/-- LEAF: grid value step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `4`: at the grid points
`t = 1 + k/5 ≤ 2πe / 4`, `k = 0, ..., 16`, the primitive character modulo `4` has
`|L(1/2 + it, χ)| ≥ 1/2`. Numerically the minimum over the grid is about `0.8146`.
Class MEDIUM: 17 certified evaluations of one `L`-function. -/
theorem line_grid_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `4`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 4` and the primitive character modulo `4`. Numerically the maximum is about
`0.804`. Class MEDIUM: a Cauchy estimate or a partial summation bound on a segment. -/
theorem line_deriv_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply deriv_of_row_samples χ (ne_one_of_isPrimitive χ hχ (by decide)) (by decide) ht1 ht
  intro j hj k hk i
  let d := 200*k+i.val
  let m := 1000+d
  let u : ℚ := (m : ℚ)/1000
  have hu : 1 ≤ u := by dsimp [u,m]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) d]
  have hdmax : d ≤ 3400 := by dsimp [d]; omega
  have hu6 : u ≤ 6 := by
    dsimp [u,m]; push_cast
    linarith [show (d : ℚ) ≤ 3400 by exact_mod_cast hdmax]
  have hcast : ((1+(k : ℝ)/5+(i.val : ℝ)/1000 : ℝ) : ℂ) = (u : ℂ) := by
    dsimp [u,m,d]; push_cast; ring
  rw [hcast]
  have exclude {r : Fin 5} {start len : ℕ}
      (block : ∀ b : Fin len, fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [rowMod] at hj
  · apply sample_of_rational 1 u hu hu6
    rw [← fastSample_square_eq 1 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (edge_samples 1).1 b) bad
    have hend : d ≠ 3400 := by
      intro h
      apply bad
      change fastSampleSquare 1 (1000+d) ≤ _
      rw [h]
      have hh := (edge_samples (⟨1,by decide⟩ : Fin 5)).2
      rw [show rowLastIndex (⟨1,by decide⟩ : Fin 5) = 3400 by decide +kernel] at hh
      exact hh
    have h1 := exclude samples_four_quadratic_5_604 bad
    have h2 := exclude samples_four_quadratic_605_1204 bad
    have h3 := exclude samples_four_quadratic_1205_1804 bad
    have h4 := exclude samples_four_quadratic_1805_2404 bad
    have h5 := exclude samples_four_quadratic_2405_3004 bad
    have h6 := exclude samples_four_quadratic_3005_3399 bad
    omega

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
  intro k hk
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

/-- LEAF: derivative step of the grid plus Lipschitz reduction for the window line of
Helfgott arXiv 1305.2897v4 section 4.6 page 56, conductor `5`: `|L'(1/2 + it, χ)| ≤ 2` for
`1 ≤ t ≤ 2πe / 5` and each of the three primitive characters modulo `5`. Numerically the
maximum is about `1.028`, `1.178` and `0.719` for `χ(2) = i, -1, -i`. Class MEDIUM: a Cauchy
estimate or a partial summation bound on a segment. -/
theorem line_deriv_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply deriv_of_row_samples χ (ne_one_of_isPrimitive χ hχ (by decide)) (by decide) ht1 ht
  intro j hj k hk i
  let d := 200*k+i.val
  let m := 1000+d
  let u : ℚ := (m : ℚ)/1000
  have hu : 1 ≤ u := by dsimp [u,m]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) d]
  have hdmax : d ≤ 2600 := by dsimp [d]; omega
  have hu6 : u ≤ 6 := by
    dsimp [u,m]; push_cast
    linarith [show (d : ℚ) ≤ 2600 by exact_mod_cast hdmax]
  have hcast : ((1+(k : ℝ)/5+(i.val : ℝ)/1000 : ℝ) : ℂ) = (u : ℂ) := by
    dsimp [u,m,d]; push_cast; ring
  rw [hcast]
  have exclude {r : Fin 5} {start len : ℕ}
      (block : ∀ b : Fin len, fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [rowMod] at hj
  · apply sample_of_rational 2 u hu hu6
    rw [← fastSample_square_eq 2 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (edge_samples 2).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change fastSampleSquare 2 (1000+d) ≤ _
      rw [h]
      have hh := (edge_samples (⟨2,by decide⟩ : Fin 5)).2
      rw [show rowLastIndex (⟨2,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude samples_five_quadratic_5_404 bad
    have h2 := exclude samples_five_quadratic_405_804 bad
    have h3 := exclude samples_five_quadratic_805_1204 bad
    have h4 := exclude samples_five_quadratic_1205_1604 bad
    have h5 := exclude samples_five_quadratic_1605_2004 bad
    have h6 := exclude samples_five_quadratic_2005_2404 bad
    have h7 := exclude samples_five_quadratic_2405_2599 bad
    omega
  · apply sample_of_rational 3 u hu hu6
    rw [← fastSample_square_eq 3 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (edge_samples 3).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change fastSampleSquare 3 (1000+d) ≤ _
      rw [h]
      have hh := (edge_samples (⟨3,by decide⟩ : Fin 5)).2
      rw [show rowLastIndex (⟨3,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude samples_five_quartic_pos_5_404 bad
    have h2 := exclude samples_five_quartic_pos_405_804 bad
    have h3 := exclude samples_five_quartic_pos_805_1204 bad
    have h4 := exclude samples_five_quartic_pos_1205_1604 bad
    have h5 := exclude samples_five_quartic_pos_1605_2004 bad
    have h6 := exclude samples_five_quartic_pos_2005_2404 bad
    have h7 := exclude samples_five_quartic_pos_2405_2599 bad
    omega
  · apply sample_of_rational 4 u hu hu6
    rw [← fastSample_square_eq 4 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (edge_samples 4).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change fastSampleSquare 4 (1000+d) ≤ _
      rw [h]
      have hh := (edge_samples (⟨4,by decide⟩ : Fin 5)).2
      rw [show rowLastIndex (⟨4,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude samples_five_quartic_neg_5_404 bad
    have h2 := exclude samples_five_quartic_neg_405_804 bad
    have h3 := exclude samples_five_quartic_neg_805_1204 bad
    have h4 := exclude samples_five_quartic_neg_1205_1604 bad
    have h5 := exclude samples_five_quartic_neg_1605_2004 bad
    have h6 := exclude samples_five_quartic_neg_2005_2404 bad
    have h7 := exclude samples_five_quartic_neg_2405_2599 bad
    omega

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
