import LeanLab.KumchevLiu2007.P10Explicit916

/-!
Leaf split for `leaf_fixed_height_centered_prefix`. The statement is split by
the endpoint range: one leaf handles the initial range from `T` to `2 * T`
and the other handles the tail from `2 * T` onward. Both leaves carry a
uniform constant and a center for their own range. The assembly chooses the
center of the first leaf and absorbs the difference of the two centers at
the common endpoint `2 * T` into the constant, using monotonicity and
nonnegativity of the error envelope.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open LeanLab.PerelliPintz1992.Section6 (zeroTruncation mem_zeroTruncation)
open scoped Classical

/-- Monotonicity helper for the error envelope: for `q ≥ 1`, `T ≥ 2` and
`2 ≤ x ≤ x'`, the envelope at `x` is at most the envelope at `x'`. -/
private lemma split_envelope_mono_916 {q T x x' : ℝ}
    (hq : 1 ≤ q) (hT : 2 ≤ T) (hx : 2 ≤ x) (hxx' : x ≤ x') :
    x / T * Real.log (q * x * T) ^ 2 + Real.log (q * x) ≤
      x' / T * Real.log (q * x' * T) ^ 2 + Real.log (q * x') := by
  have hq0 : 0 < q := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hx'0 : 0 < x' := lt_of_lt_of_le hx0 hxx'
  have hqx0 : 0 < q * x := mul_pos hq0 hx0
  have hqx'0 : 0 < q * x' := mul_pos hq0 hx'0
  have hqxT0 : 0 < q * x * T := mul_pos hqx0 hT0
  have hqx'T0 : 0 < q * x' * T := mul_pos hqx'0 hT0
  have hqx2 : (2 : ℝ) ≤ q * x := by
    have h := mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q)
    simpa using h
  have hqxT4 : (4 : ℝ) ≤ q * x * T := by
    have h := mul_le_mul hqx2 hT (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q * x)
    have hshape : q * x * T = (q * x) * T := by ring
    rw [hshape]
    nlinarith [h]
  have hmul_le : q * x * T ≤ q * x' * T := by
    have h1 : q * x ≤ q * x' := mul_le_mul_of_nonneg_left hxx' hq0.le
    exact mul_le_mul_of_nonneg_right h1 hT0.le
  have hlog_le : Real.log (q * x * T) ≤ Real.log (q * x' * T) :=
    Real.log_le_log hqxT0 hmul_le
  have hlog_nonneg : 0 ≤ Real.log (q * x * T) := Real.log_nonneg (by linarith)
  have hlog2_le : Real.log (q * x * T) ^ 2 ≤ Real.log (q * x' * T) ^ 2 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 2
  have hdiv_le : x / T ≤ x' / T := div_le_div_of_nonneg_right hxx' hT0.le
  have hterm_le :
      x / T * Real.log (q * x * T) ^ 2 ≤ x' / T * Real.log (q * x' * T) ^ 2 :=
    mul_le_mul hdiv_le hlog2_le (sq_nonneg _) (div_nonneg hx'0.le hT0.le)
  have hqx_le : q * x ≤ q * x' := mul_le_mul_of_nonneg_left hxx' hq0.le
  have hlogq_le : Real.log (q * x) ≤ Real.log (q * x') :=
    Real.log_le_log hqx0 hqx_le
  exact add_le_add hterm_le hlogq_le

/-- Nonnegativity helper for the error envelope on the range `x ≥ 2`,
`T ≥ 2`, `q ≥ 1`. -/
private lemma split_envelope_nonneg_916 {q T x : ℝ}
    (hq : 1 ≤ q) (hT : 2 ≤ T) (hx : 2 ≤ x) :
    0 ≤ x / T * Real.log (q * x * T) ^ 2 + Real.log (q * x) := by
  have hq0 : 0 < q := by linarith
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hqx2 : (2 : ℝ) ≤ q * x := by
    have h := mul_le_mul hq hx (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ q)
    simpa using h
  have hqx0 : 0 < q * x := by linarith
  have hlogqx : 0 ≤ Real.log (q * x) := Real.log_nonneg (by linarith)
  have hdiv : 0 ≤ x / T := div_nonneg hx0.le hT0.le
  have hsq : 0 ≤ Real.log (q * x * T) ^ 2 := sq_nonneg _
  exact add_nonneg (mul_nonneg hdiv hsq) hlogqx


private theorem centered_prefix_from_difference_r4p9c :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, hdiff⟩ := leaf_P10_explicit_formula_difference
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨Z0, hZ0, hbd⟩ := hdiff q χ hχ T hT
  have hZeq : Z = Z0 := by
    apply Finset.ext
    intro ρ
    rw [hZ ρ, hZ0 ρ]
  let b : ℂ := (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
    (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))
  refine ⟨b, ?_⟩
  intro x hx hTx
  rw [hZeq]
  have hfloor : ⌊T⌋₊ ≤ ⌊x⌋₊ := Nat.floor_le_floor hTx
  have hsumdiff :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) -
        (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) =
      ∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m := by
    rw [← Finset.sum_Ioc_consecutive (coeff χ) (Nat.zero_le ⌊T⌋₊) hfloor]
    ring
  have hzerodiff :
      (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
        (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ)) =
      ∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hgoal :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b =
      (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)) := by
    dsimp only [b]
    calc
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
          ((∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m) +
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) =
        ((∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) -
          (∑ m ∈ Finset.Ioc 0 ⌊T⌋₊, coeff χ m)) +
          ((∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) -
            (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * ((T : ℂ) ^ ρ / ρ))) := by ring
      _ = (∑ m ∈ Finset.Ioc ⌊T⌋₊ ⌊x⌋₊, coeff χ m) +
          (∑ ρ ∈ Z0, (mult χ ρ : ℂ) * (((x : ℂ) ^ ρ - (T : ℂ) ^ ρ) / ρ)) := by
            rw [hsumdiff, hzerodiff]
  rw [hgoal]
  exact hbd T x hT hTx le_rfl

/-- LEAF. The lower range step: for endpoints satisfying `T ≤ x ≤ 2 * T`
there is a uniform constant and a complex center, depending on the character,
height and zero set but not on the endpoint, bounding the centered prefix
and zero sum by the stated envelope. -/
theorem leaf_fixed_height_low_range :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x → x ≤ 2 * T →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, h⟩ := centered_prefix_from_difference_r4p9c
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨b, hb⟩ := h q χ hχ T hT Z hZ
  exact ⟨b, fun x hx hTx _ => hb x hx hTx⟩

/-- LEAF. The upper range step: for endpoints satisfying `2 * T ≤ x` there
is a uniform constant and a complex center, depending on the character,
height and zero set but not on the endpoint, bounding the centered prefix
and zero sum by the stated envelope. -/
theorem leaf_fixed_height_high_range :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x → 2 * T ≤ x →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D, hD, h⟩ := centered_prefix_from_difference_r4p9c
  refine ⟨D, hD, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨b, hb⟩ := h q χ hχ T hT Z hZ
  exact ⟨b, fun x hx hTx _ => hb x hx hTx⟩

/-- Assembly of the centered fixed-height prefix estimate from the lower and
upper range leaves. Take the center from the lower range leaf; on the upper
range, compare the two centers at the shared endpoint `2 * T` and absorb the
difference into the constant using monotonicity of the envelope. -/
theorem leaf_fixed_height_centered_prefix_split :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∃ b : ℂ,
        ∀ x : ℝ, 2 ≤ x → T ≤ x →
          ‖(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, coeff χ m) +
            (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) - b‖ ≤
          D * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) := by
  obtain ⟨D1, hD1, hlow⟩ := leaf_fixed_height_low_range
  obtain ⟨D2, hD2, hhigh⟩ := leaf_fixed_height_high_range
  refine ⟨D1 + 2 * D2, by linarith, ?_⟩
  intro q _ χ hχ T hT Z hZ
  obtain ⟨b1, hb1⟩ := hlow q χ hχ T hT Z hZ
  obtain ⟨b2, hb2⟩ := hhigh q χ hχ T hT Z hZ
  refine ⟨b1, ?_⟩
  intro x hx hTx
  let F : ℝ → ℂ := fun u =>
    (∑ m ∈ Finset.Ioc 0 ⌊u⌋₊, coeff χ m) +
      (∑ ρ ∈ Z, (mult χ ρ : ℂ) * ((u : ℂ) ^ ρ / ρ))
  change ‖F x - b1‖ ≤ (D1 + 2 * D2) *
    (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x))
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hEnn :
      0 ≤ x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x) :=
    split_envelope_nonneg_916 hq hT hx
  by_cases hxlow : x ≤ 2 * T
  · have h := hb1 x hx hTx hxlow
    calc
      ‖F x - b1‖ ≤ D1 * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 +
          Real.log ((q : ℝ) * x)) := h
      _ ≤ (D1 + 2 * D2) * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 +
          Real.log ((q : ℝ) * x)) := by
        apply mul_le_mul_of_nonneg_right _ hEnn
        linarith
  · have hxhigh : 2 * T ≤ x := by linarith
    let E2 : ℝ := (2 * T) / T * Real.log ((q : ℝ) * (2 * T) * T) ^ 2 +
      Real.log ((q : ℝ) * (2 * T))
    have hE2nn : 0 ≤ E2 := by
      dsimp only [E2]
      exact split_envelope_nonneg_916 hq hT (by linarith)
    have hb1_at : ‖F (2 * T) - b1‖ ≤ D1 * E2 := by
      dsimp only [E2]
      exact hb1 (2 * T) (by linarith) (by linarith) le_rfl
    have hb2_at : ‖F (2 * T) - b2‖ ≤ D2 * E2 := by
      dsimp only [E2]
      exact hb2 (2 * T) (by linarith) (by linarith) le_rfl
    have hdelta : ‖b2 - b1‖ ≤ (D1 + D2) * E2 := by
      have hrewrite : b2 - b1 = -(F (2 * T) - b2) + (F (2 * T) - b1) := by ring
      rw [hrewrite]
      calc
        ‖-(F (2 * T) - b2) + (F (2 * T) - b1)‖ ≤
            ‖-(F (2 * T) - b2)‖ + ‖F (2 * T) - b1‖ := norm_add_le _ _
        _ = ‖F (2 * T) - b2‖ + ‖F (2 * T) - b1‖ := by rw [norm_neg]
        _ ≤ D2 * E2 + D1 * E2 := add_le_add hb2_at hb1_at
        _ = (D1 + D2) * E2 := by ring
    have hE2le : E2 ≤ x / T * Real.log ((q : ℝ) * x * T) ^ 2 +
        Real.log ((q : ℝ) * x) := by
      dsimp only [E2]
      exact split_envelope_mono_916 hq hT (by linarith) hxhigh
    have hDsum : 0 ≤ D1 + D2 := by linarith
    have h := hb2 x hx hTx hxhigh
    calc
      ‖F x - b1‖ ≤ ‖F x - b2‖ + ‖b2 - b1‖ := by
        have hsplit : F x - b1 = (F x - b2) + (b2 - b1) := by ring
        rw [hsplit]
        exact norm_add_le _ _
      _ ≤ D2 * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) +
          (D1 + D2) * E2 := add_le_add h hdelta
      _ ≤ D2 * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) +
          (D1 + D2) * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 +
            Real.log ((q : ℝ) * x)) := by
        have hmul : (D1 + D2) * E2 ≤ (D1 + D2) *
            (x / T * Real.log ((q : ℝ) * x * T) ^ 2 + Real.log ((q : ℝ) * x)) :=
          mul_le_mul_of_nonneg_left hE2le hDsum
        linarith
      _ = (D1 + 2 * D2) * (x / T * Real.log ((q : ℝ) * x * T) ^ 2 +
          Real.log ((q : ℝ) * x)) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
