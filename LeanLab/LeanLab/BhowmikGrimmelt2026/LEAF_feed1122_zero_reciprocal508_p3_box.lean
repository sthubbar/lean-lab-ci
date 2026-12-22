/-
Split of `leaf_zeta_quarter_box508` of `LEAF_feed1122_zero_reciprocal508_p2_box` into one
cited leaf, the second order Euler Maclaurin bound for zeta, and a proved arithmetic step.

Source: P0029 page 11 display 3.7, the zeta part of the low zero gap, which rests on the
classical fact that zeta has no zero of small height, Titchmarsh chapter 15. The route used
here is the Euler Maclaurin formula of Titchmarsh section 2.1, carried one step further by
integrating the sawtooth `{x} - 1/2` once: for `Re s > 0`, `s ≠ 1`,
`ζ(s) = 1/(s-1) + 1/2 - s (s+1) ∫_1^∞ P(x) x^{-s-2} dx` with `P` the periodic primitive of
`{x} - 1/2`, so `|P| ≤ 1/8`. That gives the bound of the leaf below; on the quarter box the
main term `1/(s-1) + 1/2 = (s+1)/(2(s-1))` has modulus at least about `0.67` while the error is
at most about `0.27`, which is the proved part.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.LEAF_feed1122_zero_reciprocal508_p2_box

namespace LeanLab.BhowmikGrimmelt2026

open Complex MeasureTheory Set

/-- LEAF: Titchmarsh section 2.1, the Euler Maclaurin formula for zeta with one more
integration by parts, as used for the low zero gap of P0029 page 11 display 3.7: for
`Re s > 0` and `s ≠ 1`, `|ζ(s) - 1/(s-1) - 1/2| ≤ |s| |s+1| / (8 (Re s + 1))`, from
`ζ(s) = 1/(s-1) + 1/2 - s (s+1) ∫_1^∞ P(x) x^{-s-2} dx` with `|P| ≤ 1/8`. Checked numerically
with mpmath at sample points. Class MEDIUM. -/
theorem leaf_zeta_euler_maclaurin2_508 :
    ∀ s : ℂ, 0 < s.re → s ≠ 1 →
      ‖riemannZeta s - (1 / (s - 1) + 1 / 2)‖ ≤ ‖s‖ * ‖s + 1‖ / (8 * (s.re + 1)) := by
  intro s hs h1
  let U := Set.Ioi (1 : ℝ)
  let f : ℝ → ℝ := fun x => (Int.fract x) ^ 2 - Int.fract x
  let p : ℝ → ℂ := fun x => (x : ℂ) ^ (-s - 2)
  have habs (x : ℝ) : |f x| ≤ 1 / 4 := by
    dsimp [f]
    have hx₀ := Int.fract_nonneg x
    have hx₁ := Int.fract_lt_one x
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Int.fract x - 1 / 2)]
  have hp_re : (-s - 2).re < -1 := by simp; linarith
  have hp_int : IntegrableOn p U := integrableOn_Ioi_cpow_of_lt hp_re one_pos
  have hf_meas : Measurable f := (measurable_fract.pow_const 2).sub measurable_fract
  have hfp_int : IntegrableOn (fun x => (f x : ℂ) * p x) U :=
    LeanLab.HelfgottMajor.Feed1122ZetaLowBox.integrableOn_weight_cpow hf_meas habs hp_re
  have hs1 : s + 1 ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp at h
    linarith
  have hp_val : ∫ x in U, p x = 1 / (s + 1) := by
    dsimp only [U, p]
    rw [integral_Ioi_cpow_of_lt hp_re one_pos, ofReal_one, one_cpow]
    have hsign : -s - 2 + 1 = -(s + 1) := by ring
    rw [hsign, neg_div_neg_eq]
  have hEM := LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_eq_EM2 hs h1
  have hsplit :
      (∫ u in U, (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) * p u) =
        (∫ u in U, (f u : ℂ) * p u) + (1 / 6 : ℂ) * (∫ u in U, p u) := by
    rw [← integral_const_mul, ← integral_add hfp_int (hp_int.const_mul _)]
    apply integral_congr_ae
    filter_upwards with x
    simp only [f, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat]
    ring
  change riemannZeta s = (s + 2) * (s + 3) / (12 * (s - 1)) -
    s * (s + 1) / 2 *
      (∫ u in U, (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) * p u) at hEM
  rw [hsplit, hp_val] at hEM
  have hrem : riemannZeta s - (1 / (s - 1) + 1 / 2) =
      -(s * (s + 1) / 2) * (∫ u in U, (f u : ℂ) * p u) := by
    rw [hEM]
    field_simp [sub_ne_zero.mpr h1, hs1]
    ring
  have htail : ‖∫ x in U, (f x : ℂ) * p x‖ ≤ 1 / (4 * (s.re + 1)) := by
    have hdom : IntegrableOn (fun x : ℝ => (1 / 4 : ℝ) * x ^ (-s.re - 2)) U :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have hdom_val : (∫ x in U, (1 / 4 : ℝ) * x ^ (-s.re - 2)) =
        1 / (4 * (s.re + 1)) := by
      dsimp only [U]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos,
        Real.one_rpow, show (-s.re - 2 + 1 : ℝ) = -(s.re + 1) by ring]
      field_simp
    rw [← hdom_val]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono_ae hfp_int.norm hdom
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Ioi)] with x hx
    have hx₀ : 0 < x := lt_trans zero_lt_one hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖p x‖ = x ^ (-s.re - 2) by
        simp [p, Complex.norm_cpow_eq_rpow_re_of_pos hx₀]]
    exact mul_le_mul_of_nonneg_right (habs x) (by positivity)
  rw [hrem, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_ofNat]
  calc
    ‖s‖ * ‖s + 1‖ / 2 * ‖∫ u in U, (f u : ℂ) * p u‖ ≤
        ‖s‖ * ‖s + 1‖ / 2 * (1 / (4 * (s.re + 1))) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by
      field_simp [show s.re + 1 ≠ 0 by linarith]
      ring

/-- The quarter box bound follows from the second order Euler Maclaurin remainder. -/
theorem leaf_zeta_quarter_box508_split :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ 1 → riemannZeta s ≠ 0 := by
  intro s h0 h1 h2 h3 hz
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hE := leaf_zeta_euler_maclaurin2_508 s (by linarith) hs1
  rw [hz, zero_sub, norm_neg] at hE
  have hmain : 1 / (s - 1) + 1 / 2 = (s + 1) / (2 * (s - 1)) := by
    field_simp; ring
  rw [hmain, norm_div, norm_mul] at hE
  have hn2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [hn2] at hE
  have hp1 : 0 < ‖s + 1‖ := by
    rw [norm_pos_iff]; intro h
    have := congrArg Complex.re h; simp at this; linarith
  have hm1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr hsub
  have hden : 0 < 8 * (s.re + 1) := by linarith
  -- from the bound: 4 (re s + 1) ≤ ‖s‖ ‖s - 1‖
  have key : 4 * (s.re + 1) ≤ ‖s‖ * ‖s - 1‖ := by
    rw [div_le_div_iff₀ (by positivity) hden] at hE
    nlinarith [norm_nonneg s]
  have hsq : ‖s‖ ^ 2 ≤ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
  have hsq' : ‖s - 1‖ ^ 2 ≤ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hprod : (‖s‖ * ‖s - 1‖) ^ 2 ≤ 4 := by
    rw [mul_pow]; nlinarith [sq_nonneg ‖s‖, sq_nonneg ‖s - 1‖]
  nlinarith [norm_nonneg s, norm_nonneg (s - 1)]

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_zeta_quarter_box508_split
