import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.HelfgottMajor.SPLIT_SPLIT_window_line_free_grid_813

/-!
# Split of the six window leaves of the conductor block `3` to `5`

The leaves `card6_window_empty_three`, `card6_window_empty_four`, `card6_window_empty_five` of
`SPLIT_book_count_band_above_one_mult_le_card_level_le_six.lean` and their twins
`one6_window_empty_three`, `one6_window_empty_four`, `one6_window_empty_five` of
`SPLIT_book_count_band_above_one_mult_le_one_level_le_six.lean` share one statement: for a
primitive `χ` modulo `q ∈ {3, 4, 5}` no strip zero of `L(·, χ)` has imaginary part in
`(1, 2πe / q]`.

Helfgott arXiv 1305.2897v4, section 4.6 page 56, cites D. Platt's thesis: for every primitive
character of conductor `q ≤ 10^5`, all non-trivial zeros of `L(s, χ)` with imaginary part at most
`10^8 / q` lie on the critical line. Since `2πe / q < 10^8 / q`, this puts every zero of the
window on the line `Re s = 1/2`, so the rectangle reduces to a segment:

* LEAF `window_platt_grh_verification`: Platt's GRH verification as quoted on page 56.
* LEAF `window_line_free_three`, `window_line_free_four`, `window_line_free_five`: `L(1/2 + it, χ)`
  has no zero for `1 < t ≤ 2πe / q`. Numerically, burst S2 with mpmath on a grid of 120 points,
  the minimum of `|L(1/2 + it, χ)|` on that segment is about `0.60` for `q = 3`, `0.81` for
  `q = 4`, and `0.55`, `0.63`, `1.04` for the three primitive characters modulo `5`.

Each of the six window leaves is then proved from these leaves, the `_of_leaves` twins below.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-! ### Private helpers for the three critical-segment leaves

The grid plus Lipschitz reduction and its rational checks are imported from
`LeanLab.HelfgottMajor.SPLIT_SPLIT_window_line_free_grid_813`. The helpers below
are the local copies needed by the three leaves of this file. -/

private theorem ne_zero_of_grid_lipschitz_z4r9 {g g' : ℝ → ℂ} {a b K m h : ℝ}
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

private theorem ne_one_of_isPrimitive_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  apply hq
  rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

private theorem line_ne_zero_of_grid_z4r9 (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) {T K m h : ℝ}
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
  exact ne_zero_of_grid_lipschitz_z4r9 (g := fun y : ℝ => DirichletCharacter.LFunction χ (1 / 2 + y * I))
    hderiv hK' hh hKh hgrid t ⟨ht1, ht⟩

private theorem line_grid_three_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

private theorem line_deriv_three_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply LeanLab.HelfgottMajor.Window813.deriv_of_row_samples χ (ne_one_of_isPrimitive_z4r9 χ hχ (by decide)) (by decide) ht1 ht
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
      (block : ∀ b : Fin len, LeanLab.HelfgottMajor.Window813.fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬LeanLab.HelfgottMajor.Window813.fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [LeanLab.HelfgottMajor.Window813.rowMod] at hj
  · apply LeanLab.HelfgottMajor.Window813.sample_of_rational 0 u hu hu6
    rw [← LeanLab.HelfgottMajor.Window813.fastSample_square_eq 0 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (LeanLab.HelfgottMajor.Window813.edge_samples 0).1 b) bad
    have hend : d ≠ 4800 := by
      intro h
      apply bad
      change LeanLab.HelfgottMajor.Window813.fastSampleSquare 0 (1000+d) ≤ _
      rw [h]
      have hh := (LeanLab.HelfgottMajor.Window813.edge_samples (⟨0,by decide⟩ : Fin 5)).2
      rw [show LeanLab.HelfgottMajor.Window813.rowLastIndex (⟨0,by decide⟩ : Fin 5) = 4800 by decide +kernel] at hh
      exact hh
    have h1 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_5_804 bad
    have h2 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_805_1604 bad
    have h3 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_1605_2404 bad
    have h4 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_2405_3204 bad
    have h5 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_3205_4004 bad
    have h6 := exclude LeanLab.HelfgottMajor.Window813.samples_three_quadratic_4005_4799 bad
    omega

private theorem line_grid_four_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

private theorem line_deriv_four_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply LeanLab.HelfgottMajor.Window813.deriv_of_row_samples χ (ne_one_of_isPrimitive_z4r9 χ hχ (by decide)) (by decide) ht1 ht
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
      (block : ∀ b : Fin len, LeanLab.HelfgottMajor.Window813.fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬LeanLab.HelfgottMajor.Window813.fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [LeanLab.HelfgottMajor.Window813.rowMod] at hj
  · apply LeanLab.HelfgottMajor.Window813.sample_of_rational 1 u hu hu6
    rw [← LeanLab.HelfgottMajor.Window813.fastSample_square_eq 1 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (LeanLab.HelfgottMajor.Window813.edge_samples 1).1 b) bad
    have hend : d ≠ 3400 := by
      intro h
      apply bad
      change LeanLab.HelfgottMajor.Window813.fastSampleSquare 1 (1000+d) ≤ _
      rw [h]
      have hh := (LeanLab.HelfgottMajor.Window813.edge_samples (⟨1,by decide⟩ : Fin 5)).2
      rw [show LeanLab.HelfgottMajor.Window813.rowLastIndex (⟨1,by decide⟩ : Fin 5) = 3400 by decide +kernel] at hh
      exact hh
    have h1 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_5_604 bad
    have h2 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_605_1204 bad
    have h3 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_1205_1804 bad
    have h4 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_1805_2404 bad
    have h5 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_2405_3004 bad
    have h6 := exclude LeanLab.HelfgottMajor.Window813.samples_four_quadratic_3005_3399 bad
    omega

private theorem line_grid_five_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ k : ℕ, 1 + k * (1 / 5 : ℝ) ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      (1 / 2 : ℝ) ≤
        ‖DirichletCharacter.LFunction χ (1 / 2 + ((1 + k * (1 / 5 : ℝ) : ℝ) : ℂ) * I)‖ := by
  intro k hk
  exact LeanLab.HelfgottMajor.Window813.certified_grid χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega))
    (by omega) k ((LeanLab.HelfgottMajor.Window813.grid_index_iff (NeZero.pos q) k).mp hk)

private theorem line_deriv_five_z4r9 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by
  subst q
  apply LeanLab.HelfgottMajor.Window813.deriv_of_row_samples χ (ne_one_of_isPrimitive_z4r9 χ hχ (by decide)) (by decide) ht1 ht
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
      (block : ∀ b : Fin len, LeanLab.HelfgottMajor.Window813.fastSampleSquare r (1000+(start+b.val)) ≤ (69/50)^2)
      (bad : ¬LeanLab.HelfgottMajor.Window813.fastSampleSquare r m ≤ (69/50)^2) : d < start ∨ start+len ≤ d := by
    by_contra! hx
    have h := block ⟨d-start,by omega⟩
    apply bad
    simpa only [show start+(d-start) = d by omega] using h
  fin_cases j <;> norm_num [LeanLab.HelfgottMajor.Window813.rowMod] at hj
  · apply LeanLab.HelfgottMajor.Window813.sample_of_rational 2 u hu hu6
    rw [← LeanLab.HelfgottMajor.Window813.fastSample_square_eq 2 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (LeanLab.HelfgottMajor.Window813.edge_samples 2).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change LeanLab.HelfgottMajor.Window813.fastSampleSquare 2 (1000+d) ≤ _
      rw [h]
      have hh := (LeanLab.HelfgottMajor.Window813.edge_samples (⟨2,by decide⟩ : Fin 5)).2
      rw [show LeanLab.HelfgottMajor.Window813.rowLastIndex (⟨2,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_5_404 bad
    have h2 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_405_804 bad
    have h3 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_805_1204 bad
    have h4 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_1205_1604 bad
    have h5 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_1605_2004 bad
    have h6 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_2005_2404 bad
    have h7 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quadratic_2405_2599 bad
    omega
  · apply LeanLab.HelfgottMajor.Window813.sample_of_rational 3 u hu hu6
    rw [← LeanLab.HelfgottMajor.Window813.fastSample_square_eq 3 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (LeanLab.HelfgottMajor.Window813.edge_samples 3).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change LeanLab.HelfgottMajor.Window813.fastSampleSquare 3 (1000+d) ≤ _
      rw [h]
      have hh := (LeanLab.HelfgottMajor.Window813.edge_samples (⟨3,by decide⟩ : Fin 5)).2
      rw [show LeanLab.HelfgottMajor.Window813.rowLastIndex (⟨3,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_5_404 bad
    have h2 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_405_804 bad
    have h3 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_805_1204 bad
    have h4 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_1205_1604 bad
    have h5 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_1605_2004 bad
    have h6 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_2005_2404 bad
    have h7 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_pos_2405_2599 bad
    omega
  · apply LeanLab.HelfgottMajor.Window813.sample_of_rational 4 u hu hu6
    rw [← LeanLab.HelfgottMajor.Window813.fastSample_square_eq 4 m]
    by_contra bad
    have h0 := exclude (start := 0) (len := 5) (fun b => by simpa using (LeanLab.HelfgottMajor.Window813.edge_samples 4).1 b) bad
    have hend : d ≠ 2600 := by
      intro h
      apply bad
      change LeanLab.HelfgottMajor.Window813.fastSampleSquare 4 (1000+d) ≤ _
      rw [h]
      have hh := (LeanLab.HelfgottMajor.Window813.edge_samples (⟨4,by decide⟩ : Fin 5)).2
      rw [show LeanLab.HelfgottMajor.Window813.rowLastIndex (⟨4,by decide⟩ : Fin 5) = 2600 by decide +kernel] at hh
      exact hh
    have h1 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_5_404 bad
    have h2 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_405_804 bad
    have h3 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_805_1204 bad
    have h4 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_1205_1604 bad
    have h5 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_1605_2004 bad
    have h6 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_2005_2404 bad
    have h7 := exclude LeanLab.HelfgottMajor.Window813.samples_five_quartic_neg_2405_2599 bad
    omega


/-- LEAF: Helfgott arXiv 1305.2897v4 section 4.6 page 56, D. Platt's GRH verification
[Pla11]: for every primitive character `χ` of conductor `q ≤ 10^5`, every non-trivial zero of
`L(s, χ)` with imaginary part at most `10^8 / q` in absolute value has real part exactly `1/2`.
Class HARD: a cited rigorous interval arithmetic computation. WAITING COPY of Platt's thesis,
the statement is read from Helfgott page 56. -/
theorem window_platt_grh_verification (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≤ 10 ^ 5) {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hT : |ρ.im| ≤ 10 ^ 8 / (q : ℝ)) : ρ.re = 1 / 2 := by
  sorry

/-- LEAF: the critical segment for the primitive character modulo `3`, the line step of the
window `(1, 2πe / 3]` after Platt's verification, Helfgott section 4.6: `L(1/2 + it, χ) ≠ 0` for
`1 < t ≤ 2πe / 3`. Numerically `|L(1/2 + it, χ₋₃)| ≥ 0.59` there and the first zero is near
`8.04`. Class HARD: a certified evaluation of one `L`-function on a segment. -/
theorem window_line_free_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3)
    {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid_z4r9 χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_three_z4r9 χ hχ hq h1 h2) (line_grid_three_z4r9 χ hχ hq) ht1.le ht

/-- LEAF: the critical segment for the primitive character modulo `4`, the line step of the
window `(1, 2πe / 4]` after Platt's verification, Helfgott section 4.6: `L(1/2 + it, χ) ≠ 0` for
`1 < t ≤ 2πe / 4`. Numerically `|L(1/2 + it, χ₋₄)| ≥ 0.81` there and the first zero is near
`6.02`. Class HARD: a certified evaluation of one `L`-function on a segment. -/
theorem window_line_free_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4)
    {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid_z4r9 χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_four_z4r9 χ hχ hq h1 h2) (line_grid_four_z4r9 χ hχ hq) ht1.le ht

/-- LEAF: the critical segment for the three primitive characters modulo `5`, the line step of
the window `(1, 2πe / 5]` after Platt's verification, Helfgott section 4.6:
`L(1/2 + it, χ) ≠ 0` for `1 < t ≤ 2πe / 5`. Numerically the minimum of `|L(1/2 + it, χ)|` there
is about `0.55`, `0.63` and `1.04` for the three characters. Class HARD: a certified evaluation
of three `L`-functions on a segment. -/
theorem window_line_free_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5)
    {t : ℝ} (ht1 : 1 < t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0 :=
  line_ne_zero_of_grid_z4r9 χ (ne_one_of_isPrimitive_z4r9 χ hχ (by omega)) (K := 2) (m := 1 / 2)
    (h := 1 / 5) (by norm_num) (by norm_num)
    (fun _ h1 h2 => line_deriv_five_z4r9 χ hχ hq h1 h2) (line_grid_five_z4r9 χ hχ hq) ht1.le ht

/-- The window height `2πe / q` lies below Platt's height `10^8 / q`. Proved, no input. -/
theorem window_height_le_platt (hq : 0 < q) :
    2 * Real.pi * Real.exp 1 / (q : ℝ) ≤ 10 ^ 8 / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.pi < 4 := Real.pi_lt_four
  apply div_le_div_of_nonneg_right _ hqpos.le
  nlinarith [Real.pi_pos, Real.exp_pos 1]

/-- The common reduction: if Platt's verification puts every window zero on the critical line and
the critical segment `(1, 2πe / q]` carries no zero, the window is empty. Proved from the leaf
`window_platt_grh_verification` and a line hypothesis. -/
theorem window_empty_of_line_free (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≤ 10 ^ 5)
    (hline : ∀ t : ℝ, 1 < t → t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) →
      DirichletCharacter.LFunction χ (1 / 2 + t * I) ≠ 0) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ρ hρ
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, stripZeros, Set.mem_setOf_eq] at hρ
  obtain ⟨⟨hz, h0, h1, hT⟩, -, him⟩ := hρ
  have hre : ρ.re = 1 / 2 :=
    window_platt_grh_verification χ hχ hq hz h0 h1
      (hT.trans (window_height_le_platt (Nat.pos_of_ne_zero (NeZero.ne q))))
  have habs : |ρ.im| = ρ.im := abs_of_pos (by linarith)
  have hρeq : ρ = 1 / 2 + (ρ.im : ℂ) * I := by
    apply Complex.ext <;> simp [hre]
  apply hline ρ.im him (habs ▸ hT)
  rw [← hρeq]
  exact hz

/-- Twin of the leaf `card6_window_empty_three`, same statement, proved from the leaves. -/
theorem card6_window_empty_three_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  window_empty_of_line_free χ hχ (by omega)
    (fun _ ht1 ht => window_line_free_three χ hχ hq ht1 ht)

/-- Twin of the leaf `card6_window_empty_four`, same statement, proved from the leaves. -/
theorem card6_window_empty_four_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  window_empty_of_line_free χ hχ (by omega)
    (fun _ ht1 ht => window_line_free_four χ hχ hq ht1 ht)

/-- Twin of the leaf `card6_window_empty_five`, same statement, proved from the leaves. -/
theorem card6_window_empty_five_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  window_empty_of_line_free χ hχ (by omega)
    (fun _ ht1 ht => window_line_free_five χ hχ hq ht1 ht)

/-- Twin of the leaf `one6_window_empty_three`, same statement, proved from the leaves. -/
theorem one6_window_empty_three_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  card6_window_empty_three_of_leaves χ hχ hq

/-- Twin of the leaf `one6_window_empty_four`, same statement, proved from the leaves. -/
theorem one6_window_empty_four_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  card6_window_empty_four_of_leaves χ hχ hq

/-- Twin of the leaf `one6_window_empty_five`, same statement, proved from the leaves. -/
theorem one6_window_empty_five_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    (stripZeros_finite χ (2 * Real.pi * Real.exp 1 / (q : ℝ))).toFinset.filter
      (fun ρ => 0 ≤ ρ.im ∧ 1 < ρ.im) = ∅ :=
  card6_window_empty_five_of_leaves χ hχ hq

end LeanLab.HelfgottMajor.ZeroCount1623
