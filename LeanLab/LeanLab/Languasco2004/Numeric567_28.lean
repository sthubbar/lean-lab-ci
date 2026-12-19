/-
Jia 1996 pages 275 to 277, numerical term 28 in Lemma 25.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Numeric567_28Bounds
import LeanLab.Languasco2004.Numeric567_28Certificate
namespace LeanLab.Languasco2004.Numeric567_28
open Real Set intervalIntegral Numeric548 Polynomial567 PolynomialCertificate567 Polynomial
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The three factor minorant at `k = 1`, written out. -/
private theorem minorant_one_eq (ct cu cv t u : ℝ) :
    minorant 1 ct cu cv t u =
      invPoly5 t ct * invPoly7 u cu * invPoly5 (1 - t - u) cv *
        (1 + 2 * ((1 - t - 3 * u) * invPoly5 (1 - t - u) cv +
          ((1 - t - 3 * u) * invPoly5 (1 - t - u) cv) ^ 3 / 3 +
          ((1 - t - 3 * u) * invPoly5 (1 - t - u) cv) ^ 5 / 5 +
          ((1 - t - 3 * u) * invPoly5 (1 - t - u) cv) ^ 7 / 7)) := by
  norm_num [minorant]

/-- The two term truncation of the six term reciprocal polynomial is a lower bound. -/
private theorem invPoly5_linear_le (x c : ℝ) (hc : 0 < c) (h1 : -(1 / 4 : ℝ) ≤ 1 - x / c)
    (h2 : 1 - x / c ≤ 1 / 4) : (1 + (1 - x / c)) / c ≤ invPoly5 x c := by
  have hA : 0 ≤ 1 + (1 - x / c) := by linarith
  have hB : 0 ≤ 1 + (1 - x / c) ^ 2 := by positivity
  have hnn : 0 ≤ (1 - x / c) ^ 2 * ((1 + (1 - x / c)) * (1 + (1 - x / c) ^ 2)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hA hB)
  have hdiff : invPoly5 x c - (1 + (1 - x / c)) / c =
      (1 - x / c) ^ 2 * ((1 + (1 - x / c)) * (1 + (1 - x / c) ^ 2)) / c := by
    unfold invPoly5
    field_simp
    ring
  have h0 : 0 ≤ invPoly5 x c - (1 + (1 - x / c)) / c := by
    rw [hdiff]
    exact div_nonneg hnn hc.le
  linarith

/-- The two term truncation of the eight term reciprocal polynomial is a lower bound. -/
private theorem invPoly7_linear_le (x c : ℝ) (hc : 0 < c) (h1 : -(1 / 4 : ℝ) ≤ 1 - x / c)
    (h2 : 1 - x / c ≤ 1 / 4) : (1 + (1 - x / c)) / c ≤ invPoly7 x c := by
  have hA : 0 ≤ 1 + (1 - x / c) := by linarith
  have hB : 0 ≤ 1 + (1 - x / c) ^ 2 + (1 - x / c) ^ 4 := by positivity
  have hnn : 0 ≤ (1 - x / c) ^ 2 * ((1 + (1 - x / c)) * (1 + (1 - x / c) ^ 2 + (1 - x / c) ^ 4)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hA hB)
  have hdiff : invPoly7 x c - (1 + (1 - x / c)) / c =
      (1 - x / c) ^ 2 * ((1 + (1 - x / c)) * (1 + (1 - x / c) ^ 2 + (1 - x / c) ^ 4)) / c := by
    unfold invPoly7
    field_simp
    ring
  have h0 : 0 ≤ invPoly7 x c - (1 + (1 - x / c)) / c := by
    rw [hdiff]
    exact div_nonneg hnn hc.le
  linarith


/-- Term 28: the replacement polynomial is below the minorant, on the atoms. -/
private theorem h_le_aux (pt pu pv w pt1 pu1 pv1 : ℝ)
    (hpt0 : 0 ≤ pt) (hpu0 : 0 ≤ pu) (hpv0 : 0 ≤ pv) (hw0 : 0 ≤ w)
    (hpt1 : pt1 ≤ pt) (hpu1 : pu1 ≤ pu) (hpv1 : pv1 ≤ pv)
    (hpt10 : 0 ≤ pt1) (hpu10 : 0 ≤ pu1) (hpv10 : 0 ≤ pv1) :
    pt * pu * pv + 2 * w * (pt * pu * pv ^ 2) + (2 / 3) * w ^ 3 * (pt1 * pu1 * pv1 ^ 4) +
        (2 / 5) * w ^ 5 * (pt1 * pu1 * pv1 ^ 6)
      ≤ pt * pu * pv * (1 + 2 * (w * pv + (w * pv) ^ 3 / 3 + (w * pv) ^ 5 / 5 + (w * pv) ^ 7 / 7)) := by
  have hX : pt1 * pu1 * pv1 ^ 4 ≤ pt * pu * pv ^ 4 := by
    have hs1 : pt1 * pu1 ≤ pt * pu := mul_le_mul hpt1 hpu1 hpu10 hpt0
    have hs2 : pv1 ^ 4 ≤ pv ^ 4 := pow_le_pow_left₀ hpv10 hpv1 4
    exact mul_le_mul hs1 hs2 (by positivity) (by positivity)
  have hY : pt1 * pu1 * pv1 ^ 6 ≤ pt * pu * pv ^ 6 := by
    have hs1 : pt1 * pu1 ≤ pt * pu := mul_le_mul hpt1 hpu1 hpu10 hpt0
    have hs2 : pv1 ^ 6 ≤ pv ^ 6 := pow_le_pow_left₀ hpv10 hpv1 6
    exact mul_le_mul hs1 hs2 (by positivity) (by positivity)
  have hkey : pt * pu * pv * (1 + 2 * (w * pv + (w * pv) ^ 3 / 3 + (w * pv) ^ 5 / 5 + (w * pv) ^ 7 / 7))
      - (pt * pu * pv + 2 * w * (pt * pu * pv ^ 2) + (2 / 3) * w ^ 3 * (pt1 * pu1 * pv1 ^ 4)
        + (2 / 5) * w ^ 5 * (pt1 * pu1 * pv1 ^ 6))
      = (2 / 3) * w ^ 3 * (pt * pu * pv ^ 4 - pt1 * pu1 * pv1 ^ 4)
        + (2 / 5) * w ^ 5 * (pt * pu * pv ^ 6 - pt1 * pu1 * pv1 ^ 6)
        + (2 / 7) * (pt * pu * pv) * (w * pv) ^ 7 := by
    ring
  have h1 : 0 ≤ (2 / 3) * w ^ 3 * (pt * pu * pv ^ 4 - pt1 * pu1 * pv1 ^ 4) := by
    have : 0 ≤ (2 / 3 : ℝ) * w ^ 3 := by positivity
    exact mul_nonneg this (by linarith)
  have h2 : 0 ≤ (2 / 5) * w ^ 5 * (pt * pu * pv ^ 6 - pt1 * pu1 * pv1 ^ 6) := by
    have : 0 ≤ (2 / 5 : ℝ) * w ^ 5 := by positivity
    exact mul_nonneg this (by linarith)
  have h3 : 0 ≤ (2 / 7) * (pt * pu * pv) * (w * pv) ^ 7 := by positivity
  linarith


/-- LEAF. Pages 275 to 277, term 28: exact polynomial integration retains a strict reserve. -/
theorem polynomial_integral :
    (481 / 125000 : ℝ) + 1/100000000 ≤ ∫ t in (307 / 630 : ℝ)..(329 / 669), ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t), minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u := by
  have hle := replacement_le
  have hcert := polynomial_integral_certificate

  -- (3) monotonicity
  have hmono : (∫ t in (307 / 630 : ℝ)..(329 / 669),
      ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t), (fun t u =>
      invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * invPoly5 (1 - t - u) (16813 / 45360)
    + 2 * (1 - t - 3 * u) * (invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * (invPoly5 (1 - t - u) (16813 / 45360)) ^ 2)
    + (2 / 3) * (1 - t - 3 * u) ^ 3 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 4))
    + (2 / 5) * (1 - t - 3 * u) ^ 5 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 6))) t u)
      ≤ ∫ t in (307 / 630 : ℝ)..(329 / 669),
        ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t),
          minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u := by
    refine strip_integral_mono (fun t u => minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u)
      (fun t u =>
      invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * invPoly5 (1 - t - u) (16813 / 45360)
    + 2 * (1 - t - 3 * u) * (invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * (invPoly5 (1 - t - u) (16813 / 45360)) ^ 2)
    + (2 / 3) * (1 - t - 3 * u) ^ 3 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 4))
    + (2 / 5) * (1 - t - 3 * u) ^ 5 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 6))) (307 / 630) (329 / 669) (85 / 669) (442 / 2835)
      (fun t => (1 / 4) + (-1 / 4) * t) (fun t => (89 / 27) + (-58 / 9) * t)
      (by norm_num) (by norm_num) ?_ ?_ (by fun_prop) (by fun_prop) ?_ hle
    · simp only [minorant_one_eq]
      unfold invPoly5 invPoly7
      norm_num only
      fun_prop
    · unfold invPoly5 invPoly7
      norm_num only
      fun_prop
    · intro t ht
      refine ⟨?_, ?_, ?_⟩ <;> linarith [ht.1, ht.2]
  calc (481 / 125000 : ℝ) + 1/100000000
      ≤ (∫ t in (307 / 630 : ℝ)..(329 / 669),
          ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t), (fun t u =>
      invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * invPoly5 (1 - t - u) (16813 / 45360)
    + 2 * (1 - t - 3 * u) * (invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * (invPoly5 (1 - t - u) (16813 / 45360)) ^ 2)
    + (2 / 3) * (1 - t - 3 * u) ^ 3 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 4))
    + (2 / 5) * (1 - t - 3 * u) ^ 5 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 6))) t u) := by
        rw [hcert]
        simp only [evalQ, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X, Polynomial.eval₂_pow, Polynomial.eval₂_natCast]
        norm_num
    _ ≤ ∫ t in (307 / 630 : ℝ)..(329 / 669),
          ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t),
            minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u := hmono

/-- Pages 275 to 277, term 28: the full source integral exceeds its printed coefficient.
The reserve is one hundred millionth. No exceptional prime estimate is used. -/
theorem source_integral_lower :
    (481 / 125000 : ℝ) + 1/100000000 ≤ ∫ t in (307 / 630 : ℝ)..(329 / 669), ∫ u in ((1 / 4) + (-1 / 4) * t)..((89 / 27) + (-58 / 9) * t), kernel 1 t u := by
  let R := Icc (307 / 630 : ℝ) (329 / 669) ×ˢ Icc (85 / 669 : ℝ) (442 / 2835)
  have ht (z : ℝ × ℝ) (hz : z ∈ R) : 0 < z.1 := by linarith [hz.1.1]
  have hu (z : ℝ × ℝ) (hz : z ∈ R) : 0 < z.2 := by linarith [hz.2.1]
  have hv (z : ℝ × ℝ) (hz : z ∈ R) : 0 < 1-z.1-z.2 := by
    linarith [hz.1.2, hz.2.2]
  have hF : ContinuousOn (Function.uncurry (kernel 1)) R := by
    norm_num only [kernel, Function.uncurry]
    have harg : ContinuousOn (fun z : ℝ × ℝ => (1-z.1)/z.2-2) R :=
      ((continuousOn_const.sub continuousOn_fst).div continuousOn_snd
        (fun z hz => (hu z hz).ne')).sub continuousOn_const
    have hargpos (z : ℝ × ℝ) (hz : z ∈ R) : 0 < (1-z.1)/z.2-2 := by
      apply sub_pos.mpr
      apply (lt_div_iff₀ (hu z hz)).mpr
      linarith [hz.1.2, hz.2.2]
    exact (continuousOn_const.add (harg.log (fun z hz => (hargpos z hz).ne'))).div
      (by fun_prop) (fun z hz => (mul_pos (mul_pos (ht z hz) (hu z hz)) (hv z hz)).ne')
  have hP : Continuous (Function.uncurry (fun t u => minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u)) := by
    unfold minorant invPoly5 invPoly7
    norm_num only
    simp only [ite_true, ite_false]
    fun_prop
  have hm := strip_integral_mono (kernel 1) (fun t u => minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u)
    (307 / 630) (329 / 669) (85 / 669) (442 / 2835)
    (fun t => (1 / 4) + (-1 / 4) * t) (fun t => (89 / 27) + (-58 / 9) * t) (by norm_num) (by norm_num) hF hP
    (by fun_prop) (by fun_prop)
    (by intro t ht; refine ⟨?_, ?_, ?_⟩ <;> linarith [ht.1, ht.2])
    (by
      intro t ht u hu
      apply minorant_log_le
      all_goals try norm_num
      all_goals linarith [ht.1, ht.2, hu.1, hu.2])
  exact polynomial_integral.trans hm

#print axioms polynomial_integral
#print axioms source_integral_lower
end
end LeanLab.Languasco2004.Numeric567_28
