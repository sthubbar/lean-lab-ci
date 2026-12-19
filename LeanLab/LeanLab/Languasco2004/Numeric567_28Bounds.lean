/-
Jia 1996 pages 275 to 277, numerical term 28 in Lemma 25.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Polynomial567
import LeanLab.Languasco2004.PolynomialCertificate567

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


/-- The replacement bound from polynomial_integral, isolated to keep elaboration bounded. -/
theorem replacement_le : ∀ t ∈ Icc (307 / 630 : ℝ) (329 / 669),
      ∀ u ∈ Icc ((1 / 4) + (-1 / 4) * t) ((89 / 27) + (-58 / 9) * t),
      (fun t u =>
      invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * invPoly5 (1 - t - u) (16813 / 45360)
    + 2 * (1 - t - 3 * u) * (invPoly5 t (137551 / 280980) * invPoly7 u (178891 / 1264410) * (invPoly5 (1 - t - u) (16813 / 45360)) ^ 2)
    + (2 / 3) * (1 - t - 3 * u) ^ 3 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 4))
    + (2 / 5) * (1 - t - 3 * u) ^ 5 * (((1 + (1 - t / (137551 / 280980))) / (137551 / 280980)) * ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410)) * (((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360)) ^ 6))) t u ≤ minorant 1 (137551 / 280980) (178891 / 1264410) (16813 / 45360) t u := by
    intro t ht u hu
    simp only [minorant_one_eq]
    have ht1 : (307 / 630 : ℝ) ≤ t := ht.1
    have ht2 : t ≤ 329 / 669 := ht.2
    have hu1 : (1 / 4 : ℝ) + (-1 / 4) * t ≤ u := hu.1
    have hu2 : u ≤ (89 / 27 : ℝ) + (-58 / 9) * t := hu.2
    have hzt1 : -(1 / 4 : ℝ) ≤ 1 - t / (137551 / 280980) := by
      have h : t / (137551 / 280980) ≤ 5 / 4 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 137551 / 280980)]
        linarith
      linarith
    have hzt2 : 1 - t / (137551 / 280980) ≤ 1 / 4 := by
      have h : (3 / 4 : ℝ) ≤ t / (137551 / 280980) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 137551 / 280980)]
        linarith
      linarith
    have hzu1 : -(1 / 4 : ℝ) ≤ 1 - u / (178891 / 1264410) := by
      have h : u / (178891 / 1264410) ≤ 5 / 4 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 178891 / 1264410)]
        linarith
      linarith
    have hzu2 : 1 - u / (178891 / 1264410) ≤ 1 / 4 := by
      have h : (3 / 4 : ℝ) ≤ u / (178891 / 1264410) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 178891 / 1264410)]
        linarith
      linarith
    have hzv1 : -(1 / 4 : ℝ) ≤ 1 - (1 - t - u) / (16813 / 45360) := by
      have h : (1 - t - u) / (16813 / 45360) ≤ 5 / 4 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16813 / 45360)]
        linarith
      linarith
    have hzv2 : 1 - (1 - t - u) / (16813 / 45360) ≤ 1 / 4 := by
      have h : (3 / 4 : ℝ) ≤ (1 - t - u) / (16813 / 45360) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16813 / 45360)]
        linarith
      linarith
    exact h_le_aux (invPoly5 t (137551 / 280980)) (invPoly7 u (178891 / 1264410))
      (invPoly5 (1 - t - u) (16813 / 45360)) (1 - t - 3 * u)
      ((1 + (1 - t / (137551 / 280980))) / (137551 / 280980))
      ((1 + (1 - u / (178891 / 1264410))) / (178891 / 1264410))
      ((1 + (1 - (1 - t - u) / (16813 / 45360))) / (16813 / 45360))
      (by exact (invPoly5_centered t _ (by linarith) (by norm_num) (by linarith)).1)
      (by exact (invPoly7_centered u _ (by linarith) (by norm_num) (by linarith)).1)
      (by exact (invPoly5_centered (1 - t - u) _ (by linarith) (by norm_num) (by linarith)).1)
      (by linarith)
      (by exact invPoly5_linear_le t _ (by norm_num) hzt1 hzt2)
      (by exact invPoly7_linear_le u _ (by norm_num) hzu1 hzu2)
      (by exact invPoly5_linear_le (1 - t - u) _ (by norm_num) hzv1 hzv2)
      (by exact div_nonneg (by linarith) (by norm_num))
      (by exact div_nonneg (by linarith) (by norm_num))
      (by exact div_nonneg (by linarith) (by norm_num))
#print axioms replacement_le
end
end LeanLab.Languasco2004.Numeric567_28
