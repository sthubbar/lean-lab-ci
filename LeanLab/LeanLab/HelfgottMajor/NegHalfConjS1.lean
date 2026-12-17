import LeanLab.HelfgottMajor.Feed1122Pairing1604

/-!
Route burst S1 burst-20261127, unit S1-23. Split of the open leaf
`Feed1122Pairing1604.leaf_negative_half_envelope_le`. No existing file is edited.

Source: P0014 Helfgott, Major arcs for Goldbach's problem, proof of Lemma 4.5 on pages 40
and 41, displays 4.33 to 4.35, where the zeros below the real axis are handled.

The parent compares the envelope sum over the strip zeros of `L(·, χ)` below `-T` with
3.226 times the envelope sum over those above `T`. This file proves two of its three parts:

1. Conjugation, proved. The zeros of `L(·, χ)` with negative ordinate are the conjugates of
   the zeros of `L(·, χ⁻¹)` with positive ordinate, with the same multiplicity, by
   `ZeroCount1623.LFunction_inv_conj` and `ZeroCount1623.mult_inv_conj`, and the envelope is
   even in the ordinate. So the negative half sum of `χ` equals the positive half sum of
   `χ⁻¹`, `neg_half_eq_inv_pos_half`, with no summability needed.
2. Real characters, proved. For `χ⁻¹ = χ` the two positive half sums agree and the bound is
   `x ≤ 3.226 x` for a sum of nonnegative terms, `inv_pos_half_le_of_real`.
3. Complex characters, the one LEAF `inv_pos_half_le_of_complex`: the positive half sum of
   `χ⁻¹` is at most 3.226 times that of `χ`.

The assembly `leaf_negative_half_envelope_le_S1` has the parent statement character for
character. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.NegHalfConjS1
open Real LeanLab.HelfgottMajor.SplitGaussian123
open scoped ComplexConjugate

/-- The Gaussian branch of the envelope is even in the ordinate. -/
lemma gauss_branch_neg (δ y : ℝ) :
    (if δ = 0 then 0 else Real.exp (-0.1065 * (-y / (π * |δ|)) ^ 2)) =
      (if δ = 0 then 0 else Real.exp (-0.1065 * (y / (π * |δ|)) ^ 2)) := by
  rw [neg_div, neg_sq]

/-- Conjugation step of P0014 page 41, proved. The envelope sum over the strip zeros of
`L(·, χ)` with ordinate below `-T` equals the envelope sum over the strip zeros of
`L(·, χ⁻¹)` with ordinate above `T`, through `ρ ↦ conj ρ`. -/
theorem neg_half_eq_inv_pos_half (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) =
      ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2)) := by
  have hne1 : ∀ {z : ℂ}, 0 < z.re → z.re < 1 → z ≠ 1 := by
    intro z _ h1 h; rw [h] at h1; simp at h1
  let e : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} ≃
      {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|} :=
    { toFun := fun y => ⟨conj y.1, by
          have h := ZeroCount1623.LFunction_inv_conj χ⁻¹ (hne1 y.2.2.1 y.2.2.2.1)
          rw [inv_inv] at h
          rw [h, y.2.1, map_zero], by simpa using y.2.2.1, by simpa using y.2.2.2.1,
          by simpa using y.2.2.2.2.1, by
            rw [Complex.conj_im, abs_neg, abs_of_pos y.2.2.2.2.1]; exact y.2.2.2.2.2⟩
      invFun := fun x => ⟨conj x.1, by
          rw [ZeroCount1623.LFunction_inv_conj χ (hne1 x.2.2.1 x.2.2.2.1), x.2.1, map_zero],
          by simpa using x.2.2.1, by simpa using x.2.2.2.1,
          by simpa using x.2.2.2.2.1, by
            rw [Complex.conj_im, ← abs_of_neg x.2.2.2.2.1]; exact x.2.2.2.2.2⟩
      left_inv := fun y => by simp
      right_inv := fun x => by simp }
  rw [← e.tsum_eq]
  refine tsum_congr fun y => ?_
  have hy : 0 < y.1.im := y.2.2.2.2.1
  have hm : (ZeroCount1623.mult χ (conj y.1) : ℝ) = (ZeroCount1623.mult χ⁻¹ y.1 : ℝ) := by
    have h := ZeroCount1623.mult_inv_conj χ⁻¹ (hne1 y.2.2.1 y.2.2.2.1)
    rw [inv_inv] at h
    rw [h]
  show (ZeroCount1623.mult χ (conj y.1) : ℝ) *
      (Real.exp (-0.1598 * |(conj y.1).im|) +
        if δ = 0 then 0 else Real.exp (-0.1065 * ((conj y.1).im / (π * |δ|)) ^ 2)) = _
  rw [hm, Complex.conj_im, abs_neg, abs_of_pos hy, gauss_branch_neg]

/-- Real characters, proved. When the two positive half sums are over the same character the
bound with factor 3.226 holds because the sum is a sum of nonnegative terms. Stated for any
`χ'` equal to `χ`, so that it applies to `χ⁻¹` for a real character. -/
theorem inv_pos_half_le_of_real (q : ℕ) [NeZero q] (χ χ' : DirichletCharacter ℂ q)
    (hr : χ' = χ) (δ T : ℝ) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ' ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ' ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  subst hr
  have h0 : 0 ≤ (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ' ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ' ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
    refine tsum_nonneg fun ρ => mul_nonneg (Nat.cast_nonneg _) ?_
    refine add_nonneg (Real.exp_pos _).le ?_
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le
  linarith

/-- LEAF: P0014 Lemma 4.5 page 41, displays 4.33 to 4.35, the zeros below the axis for a
complex character, after `neg_half_eq_inv_pos_half`. HARD. For `χ⁻¹ ≠ χ` the envelope sum
over the strip zeros of `L(·, χ⁻¹)` above `T` is at most 3.226 times that of `L(·, χ)`.
Not a printed display: the printed pairing of `ρ` with `1 - ρ` holds only for a real
character. The explicit count of ZeroCount1623 gives it only for `q T` above about
`e ^ 34`; see notes/burst-20261127/HelfgottMajor-S1-23.md. -/
theorem inv_pos_half_le_of_complex (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ⁻¹ ≠ χ) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  sorry

/-- Assembly. The statement of `Feed1122Pairing1604.leaf_negative_half_envelope_le`
character for character, from the conjugation step, the real case and the complex leaf. -/
theorem leaf_negative_half_envelope_le_S1 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < 0 ∧ T < |ρ.im|},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          (Real.exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  rw [neg_half_eq_inv_pos_half q χ δ T]
  by_cases hr : χ⁻¹ = χ
  · exact inv_pos_half_le_of_real q χ χ⁻¹ hr δ T
  · exact inv_pos_half_le_of_complex q χ hr δ T hT

/-- The negative envelope belongs to the positive ordinates of the inverse character.
This gives the signed tail comparison for P0014 page 41, display 4.33. -/
theorem mass_le_character_and_inverse_envelopes (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have h := Feed1122Pairing1604.mass_le_split_envelopes q χ δ T hT
  rw [neg_half_eq_inv_pos_half q χ δ T] at h
  exact h

/-- For a real character, the two signed envelopes agree and the factor two suffices. -/
theorem mass_le_twice_positive_envelope_of_inv_eq (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hreal : χ⁻¹ = χ) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}, mellinMassTerm χ δ ρ.val) ≤
      2 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  have h := mass_le_character_and_inverse_envelopes q χ δ T hT
  rw [hreal] at h
  linarith only [h]

end LeanLab.HelfgottMajor.NegHalfConjS1

#print axioms LeanLab.HelfgottMajor.NegHalfConjS1.neg_half_eq_inv_pos_half
#print axioms LeanLab.HelfgottMajor.NegHalfConjS1.inv_pos_half_le_of_real
#print axioms LeanLab.HelfgottMajor.NegHalfConjS1.leaf_negative_half_envelope_le_S1
