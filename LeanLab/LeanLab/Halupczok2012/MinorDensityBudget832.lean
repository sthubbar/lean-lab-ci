import LeanLab.Halupczok2012.Split398aMinor

/-!
The critical height and logarithmic saving in Perelli Pintz 1993
page 48 displays 25 and 26.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

/-- The density expression at a higher ordinate is bounded by its value
at the critical ordinate times a decreasing power of their ratio. -/
theorem pp1993_density_ordinate_budget {q U K ε σ : ℝ} (hq : 0 < q) (hK : 0 < K)
    (hKU : K ≤ U) (hε : 0 < ε) (hε' : ε < 1 / 3) (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 1) :
    (q * U) ^ ((12 / 5 + ε / 10) * (1 - σ)) / U ^ 2 ≤
      ((q * K) ^ ((12 / 5 + ε / 10) * (1 - σ)) / K ^ 2) *
        (U / K) ^ (-(1 / 2 : ℝ)) := by
  let e := (12 / 5 + ε / 10) * (1 - σ)
  have he : e ≤ 3 / 2 := by
    have hh : 0 ≤ 1 - σ := by linarith
    dsimp [e]
    nlinarith [mul_le_mul_of_nonneg_right (show 12 / 5 + ε / 10 ≤ 3 by linarith) hh]
  have hU : 0 < U := hK.trans_le hKU
  have hbase : 1 ≤ U / K := (one_le_div₀ hK).mpr hKU
  have hpow := Real.rpow_le_rpow_of_exponent_le hbase (show e - 2 ≤ -(1 / 2 : ℝ) by linarith)
  change (q * U) ^ e / U ^ 2 ≤ (q * K) ^ e / K ^ 2 * (U / K) ^ (-(1 / 2 : ℝ))
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hpow (by positivity))
  rw [Real.rpow_sub (by positivity), Real.rpow_two, Real.div_rpow hU.le hK.le,
    Real.mul_rpow hq.le hU.le, Real.mul_rpow hq.le hK.le]
  field_simp

set_option maxHeartbeats 800000 in
/-- The exponent calculation of display 26 works with the laboratory
rectangle by taking a smaller positive density slack. -/
theorem pp1993_density_log_budget {N Y ε A σ : ℝ}
    (hN : Real.exp 1 ≤ N) (hY : N ^ (7 / 12 + ε) ≤ Y)
    (hε : 0 < ε) (hε' : ε < 1 / 3) (hA : 0 < A)
    (hσ : 1 / 2 ≤ σ) (hσ' : σ ≤ 1 - rectWidth ε A N) :
    Real.log N ^ 20 *
      (Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ ((12 / 5 + ε / 10) * (1 - σ))) ≤
      4 * Y * Real.log N ^ (-(2 * A + 3)) := by
  have hN0 : 0 < N := (Real.exp_pos _).trans_le hN
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hN
  let L := Real.log N
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hN0).mpr hN
  have hL : 0 < L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1 (by linarith)).trans hY
  have hY0 : 0 < Y := by linarith
  let B := Bs ε A
  have hB : 0 < B := by dsimp [B, Bs]; positivity
  have hBW : B * Real.log L / L ≤ 1 - σ := by
    change σ ≤ 1 - B * Real.log L / L at hσ'
    linarith
  have hσ₁ : σ ≤ 1 := by linarith [div_nonneg (mul_nonneg hB.le hlogL) hL.le]
  let e := (12 / 5 + ε / 10) * (1 - σ)
  let b := 5 / 6 - ε / 2
  have he₀ : 0 ≤ e := by dsimp [e]; positivity
  have he₂ : e ≤ 2 := by
    dsimp [e]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 12 / 5 + ε / 10 ≤ 3)
      (by linarith : 0 ≤ 1 - σ)]
  have hb : b * (12 / 5 + ε / 10) ≤ 2 - ε := by dsimp [b]; nlinarith [sq_nonneg ε]
  have he : 2 * σ - 1 + b * e ≤ 1 - ε * (1 - σ) := by
    have hh := mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ 1 - σ)
    dsimp [e]
    nlinarith
  have hQ : Y / Qs Y ε = 2 * Y ^ b := by
    unfold Qs Hs
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le, div_div_eq_mul_div,
      show (1 / 3 + ε) * (1 / 2 : ℝ) = 1 / 3 / 2 + ε / 2 by ring]
    rw [show Y * 2 = 2 * Y by ring, mul_div_assoc]
    congr 1
    calc
      _ = Y ^ (1 : ℝ) / Y ^ (1 / 3 / 2 + ε / 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_sub hY0]; congr 1; dsimp [b]; ring
  have hYlog : (7 / 12 : ℝ) * L ≤ Real.log Y := by
    have ht := Real.log_le_log (Real.rpow_pos_of_pos hN0 _)
      ((Real.rpow_le_rpow_of_exponent_le hN1 (show (7 / 12 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hY)
    rwa [Real.log_rpow hN0] at ht
  have hsave : (2 * A + 23) * Real.log L ≤ ε * (1 - σ) * Real.log Y := by
    have hbmul : ε * B = 3 * (2 * A + 25) := by dsimp [B, Bs]; field_simp
    have hwide := (div_le_iff₀ hL).mp hBW
    have hh := mul_le_mul_of_nonneg_left hYlog (mul_nonneg hε.le (by linarith : 0 ≤ 1 - σ))
    have hh' := mul_le_mul_of_nonneg_left hwide hε.le
    rw [← mul_assoc, hbmul] at hh'
    nlinarith [mul_nonneg hA.le hlogL]
  have hf : Y ^ (-(ε * (1 - σ))) ≤ L ^ (-(2 * A + 23)) := by
    rw [Real.rpow_def_of_pos hY0, Real.rpow_def_of_pos hL]
    apply Real.exp_le_exp.mpr
    linarith
  have htwo : (2 : ℝ) ^ e ≤ 4 := by
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he₂
    norm_num [Real.rpow_two] at ht ⊢
    exact ht
  change L ^ 20 * (Y ^ (2 * σ - 1) * (Y / Qs Y ε) ^ e) ≤ 4 * Y * L ^ (-(2 * A + 3))
  rw [hQ, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hY0.le,
    mul_left_comm (Y ^ _) _ _, ← Real.rpow_add hY0]
  calc
    _ ≤ L ^ 20 * (4 * Y ^ (1 - ε * (1 - σ))) := by gcongr
    _ ≤ L ^ 20 * (4 * (Y * L ^ (-(2 * A + 23)))) := by
      rw [sub_eq_add_neg, Real.rpow_add hY0, Real.rpow_one]
      gcongr
    _ = _ := by
      calc
        _ = 4 * Y * (L ^ (20 : ℝ) * L ^ (-(2 * A + 23))) := by
          rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        _ = _ := by rw [← Real.rpow_add hL]; congr 2; ring

end LeanLab.Halupczok2012.Split398aMinor
