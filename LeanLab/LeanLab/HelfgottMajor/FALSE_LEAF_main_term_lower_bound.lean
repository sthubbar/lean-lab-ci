import LeanLab.HelfgottMajor.DecompF8919

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

private theorem cpow_eq_rpow_mul_exp_f8q3x {x : ℝ} (hx : 0 < x) (w : ℂ) :
    (x : ℂ) ^ w =
      ((x ^ w.re : ℝ) : ℂ) * Complex.exp (((w.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le]
  have hw : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have harg : ((Real.log x : ℂ) * w) =
      ((Real.log x * w.re : ℝ) : ℂ) + (((w.im * Real.log x : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [hw]
    push_cast
    ring
  rw [harg, Complex.exp_add]
  rw [← Complex.ofReal_exp (Real.log x * w.re)]
  rw [← Real.rpow_def_of_pos hx]

private theorem real_rpow_neg_half_le_three_f8q3x {y : ℝ} (hy1 : (1 : ℝ) / 7 ≤ y) :
    y ^ (-(1 / 2 : ℝ)) ≤ 3 := by
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy1
  have hsq : (1 / 3 : ℝ) ≤ Real.sqrt y := by
    rw [Real.le_sqrt (by norm_num) hypos.le]
    nlinarith
  have hsxpos : 0 < Real.sqrt y := lt_of_lt_of_le (by norm_num) hsq
  calc
    y ^ (-(1 / 2 : ℝ)) = (Real.sqrt y)⁻¹ := by
      rw [Real.rpow_neg hypos.le (1 / 2), ← Real.sqrt_eq_rpow]
    _ = 1 / Real.sqrt y := by ring
    _ ≤ 3 := by
      rw [div_le_iff₀ hsxpos]
      nlinarith

private theorem real_rpow_half_le_two_f8q3x {y : ℝ} (_hypos : 0 < y) (hy4 : y ≤ 4) :
    y ^ (1 / 2 : ℝ) ≤ 2 := by
  rw [← Real.sqrt_eq_rpow]
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith

private theorem cpow_diff_bound_f8q3x {y : ℝ} (hy1 : (1 : ℝ) / 7 ≤ y) (hy4 : y ≤ 4)
    {w : ℂ} (hw : w.re = -(1 / 2) ∨ w.re = 1 / 2) (hwi : |w.im| ≤ 1 / 1000000) :
    ‖(y : ℂ) ^ w - ((y ^ w.re : ℝ) : ℂ)‖ ≤ 4 / 100000 := by
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy1
  have hlog_ub : Real.log y ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos hypos
    linarith
  have hyinv_le : y⁻¹ ≤ 7 := by
    have : (1 : ℝ) ≤ 7 * y := by linarith
    have h := (div_le_iff₀ hypos).mpr (by linarith : (1 : ℝ) ≤ 7 * y)
    simpa [one_div] using h
  have hlog_lb : -6 ≤ Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos hypos
    linarith
  have hlog_abs : |Real.log y| ≤ 6 := by
    rw [abs_le]
    constructor <;> linarith
  have hθabs : |w.im * Real.log y| ≤ 6 / 1000000 := by
    rw [abs_mul]
    calc |w.im| * |Real.log y| ≤ (1 / 1000000) * 6 := by
          exact mul_le_mul hwi hlog_abs (abs_nonneg _) (by norm_num)
      _ = 6 / 1000000 := by norm_num
  have hnormθ : ‖((w.im * Real.log y : ℝ) : ℂ) * Complex.I‖ = |w.im * Real.log y| := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnormθ_le : ‖((w.im * Real.log y : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [hnormθ]
    linarith
  have hexp : ‖Complex.exp (((w.im * Real.log y : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      12 / 1000000 := by
    have h := Complex.norm_exp_sub_one_le hnormθ_le
    rw [hnormθ] at h
    linarith
  rw [cpow_eq_rpow_mul_exp_f8q3x hypos w]
  have hfac : ((y ^ w.re : ℝ) : ℂ) * Complex.exp (((w.im * Real.log y : ℝ) : ℂ) * Complex.I) -
      ((y ^ w.re : ℝ) : ℂ) =
      ((y ^ w.re : ℝ) : ℂ) * (Complex.exp (((w.im * Real.log y : ℝ) : ℂ) * Complex.I) - 1) := by
    ring
  rw [hfac, Complex.norm_mul]
  have hnormbase : ‖((y ^ w.re : ℝ) : ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < y ^ w.re := Real.rpow_pos_of_pos hypos _
    rw [abs_of_pos hpos]
    rcases hw with hw | hw
    · rw [hw]
      exact real_rpow_neg_half_le_three_f8q3x hy1
    · rw [hw]
      have h2 := real_rpow_half_le_two_f8q3x hypos hy4
      linarith
  have hmul := mul_le_mul hnormbase hexp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
  linarith

private theorem log_abs_le_six_f8q3x {y : ℝ} (hy1 : (1 : ℝ) / 7 ≤ y) (hy4 : y ≤ 4) :
    |Real.log y| ≤ 6 := by
  have hypos : 0 < y := lt_of_lt_of_le (by norm_num) hy1
  have hlog_ub : Real.log y ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos hypos
    linarith
  have hyinv_le : y⁻¹ ≤ 7 := by
    have h := (div_le_iff₀ hypos).mpr (by linarith : (1 : ℝ) ≤ 7 * y)
    simpa [one_div] using h
  have hlog_lb : -6 ≤ Real.log y := by
    have h := Real.one_sub_inv_le_log_of_pos hypos
    linarith
  rw [abs_le]
  constructor <;> linarith

private theorem exp_I_sub_one_bound_f8q3x {θ : ℝ} (hθ : |θ| ≤ 6 / 1000000) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 12 / 1000000 := by
  have hn : ‖((θ : ℂ) * Complex.I)‖ = |θ| := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hle1 : ‖((θ : ℂ) * Complex.I)‖ ≤ 1 := by
    rw [hn]
    linarith
  have h := Complex.norm_exp_sub_one_le hle1
  rw [hn] at h
  linarith

private theorem term2_error_f8q3x {b : ℝ} (hb1 : (1 : ℝ) / 7 ≤ b) (hb4 : b ≤ 4)
    (s : ℂ) (hsre : s.re = 1 / 2) (hsi : |s.im| ≤ 1 / 1000000) :
    ‖(b : ℂ) ^ (1 - s) / (s - 1) -
      (((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((1 / 2 : ℝ) : ℂ) - 1))‖ ≤ 1 / 10000 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb1
  have hlogabs : |Real.log b| ≤ 6 := log_abs_le_six_f8q3x hb1 hb4
  let θ : ℝ := (-s.im) * Real.log b
  have hθ : |θ| ≤ 6 / 1000000 := by
    dsimp [θ]
    rw [abs_mul, abs_neg]
    calc |s.im| * |Real.log b| ≤ (1 / 1000000) * 6 :=
          mul_le_mul hsi hlogabs (abs_nonneg _) (by norm_num)
      _ = 6 / 1000000 := by norm_num
  have hz := exp_I_sub_one_bound_f8q3x hθ
  have hcp := cpow_eq_rpow_mul_exp_f8q3x hbpos (1 - s)
  have hwre : (1 - s).re = 1 / 2 := by rw [Complex.sub_re, Complex.one_re, hsre]; norm_num
  have hwim : (1 - s).im = -s.im := by simp [Complex.sub_im]
  rw [hwre, hwim] at hcp
  have hbase : (((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((1 / 2 : ℝ) : ℂ) - 1)) =
      -2 * ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hden : (((1 / 2 : ℝ) : ℂ) - 1) = (-(1 / 2) : ℂ) := by norm_num
    rw [hden]
    have hne : (-(1 / 2) : ℂ) ≠ 0 := by norm_num
    field_simp
  have hsub_ne : s - 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [Complex.sub_re, hsre] at hre
    norm_num at hre
  have hrewrite : (b : ℂ) ^ (1 - s) / (s - 1) - (-2 * ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ((Complex.exp ((θ : ℂ) * Complex.I) + 2 * (s - 1)) / (s - 1)) := by
    rw [hcp]
    change (((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / (s - 1) -
      (-2 * ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ)) = _
    field_simp [hsub_ne]
    ring
  rw [hbase, hrewrite, Complex.norm_mul]
  have hnormbase : ‖((b ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < b ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hbpos _
    rw [abs_of_pos hpos]
    exact real_rpow_half_le_two_f8q3x hbpos hb4
  have hnumer : ‖Complex.exp ((θ : ℂ) * Complex.I) + 2 * (s - 1)‖ ≤ 14 / 1000000 := by
    have hsplit : Complex.exp ((θ : ℂ) * Complex.I) + 2 * (s - 1) =
        (Complex.exp ((θ : ℂ) * Complex.I) - 1) + (2 * s - 1) := by ring
    rw [hsplit]
    have h2s : ‖2 * s - 1‖ ≤ 2 / 1000000 := by
      have heq : 2 * s - 1 = ((2 * s.im : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re,
          Complex.sub_im, hsre]
      rw [heq, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) + (2 * s - 1)‖
        ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖2 * s - 1‖ := norm_add_le _ _
      _ ≤ 12 / 1000000 + 2 / 1000000 := by linarith
      _ = 14 / 1000000 := by norm_num
  have hdenom_lb : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    have hre : (s - 1).re = -(1 / 2) := by rw [Complex.sub_re, Complex.one_re, hsre]; norm_num
    rw [hre] at h
    rw [abs_le] at h
    linarith
  have hdenpos : 0 < ‖s - 1‖ := lt_of_lt_of_le (by norm_num) hdenom_lb
  have hquot : ‖(Complex.exp ((θ : ℂ) * Complex.I) + 2 * (s - 1)) / (s - 1)‖ ≤
      28 / 1000000 := by
    rw [Complex.norm_div]
    rw [div_le_iff₀ hdenpos]
    nlinarith [hnumer, hdenom_lb]
  calc ‖((b ^ (1 / 2 : ℝ) : ℝ) : ℂ)‖ *
        ‖(Complex.exp ((θ : ℂ) * Complex.I) + 2 * (s - 1)) / (s - 1)‖
      ≤ 2 * (28 / 1000000) := by
        exact mul_le_mul hnormbase hquot (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 10000 := by norm_num

private theorem term3_error_f8q3x {b : ℝ} (hb1 : (1 : ℝ) / 7 ≤ b) (hb4 : b ≤ 4)
    (s : ℂ) (hsre : s.re = 1 / 2) (hsi : |s.im| ≤ 1 / 1000000) :
    ‖(b : ℂ) ^ (-s) / 2 - (((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) / 2‖ ≤ 1 / 50000 := by
  have hbound := cpow_diff_bound_f8q3x hb1 hb4 (w := -s)
    (Or.inl (by rw [Complex.neg_re, hsre])) (by rw [Complex.neg_im, abs_neg]; exact hsi)
  rw [show (-s).re = -(1 / 2 : ℝ) by rw [Complex.neg_re, hsre]] at hbound
  have hsub : (b : ℂ) ^ (-s) / 2 - (((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) / 2 =
      ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) / 2 := by ring
  rw [hsub, Complex.norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2]
  linarith [hbound]

private theorem term4_error_f8q3x {b : ℝ} (hb1 : (1 : ℝ) / 7 ≤ b) (hb4 : b ≤ 4)
    (s : ℂ) (hsre : s.re = 1 / 2) (hsi : |s.im| ≤ 1 / 1000000) :
    ‖s * (b : ℂ) ^ (-s - 1) / 12 -
      ((((1 / 24 : ℝ) * b⁻¹ * b ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)‖ ≤ 1 / 10000 := by
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hb1
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbpos.ne'
  have hsplit : (b : ℂ) ^ (-s - 1) = (b : ℂ) ^ (-s) * ((b⁻¹ : ℝ) : ℂ) := by
    rw [show -s - 1 = (-s) + ((-1 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.cpow_add _ _ hb0]
    congr 1
    have h := (Complex.ofReal_cpow hbpos.le (-1 : ℝ)).symm
    simpa [Real.rpow_neg_one] using h
  have hcp := cpow_diff_bound_f8q3x hb1 hb4 (w := -s)
    (Or.inl (by rw [Complex.neg_re, hsre])) (by rw [Complex.neg_im, abs_neg]; exact hsi)
  rw [show (-s).re = -(1 / 2 : ℝ) by rw [Complex.neg_re, hsre]] at hcp
  have hrewrite : s * (b : ℂ) ^ (-s - 1) / 12 -
      ((((1 / 24 : ℝ) * b⁻¹ * b ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ) =
      (((b⁻¹ : ℝ) : ℂ) / 12) *
        (s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
          (s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
    rw [hsplit]
    push_cast
    ring
  rw [hrewrite]
  have hnormfactor : ‖((b⁻¹ : ℝ) : ℂ) / 12‖ ≤ 7 / 12 := by
    rw [Complex.norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hinvpos : 0 < b⁻¹ := inv_pos.mpr hbpos
    rw [abs_of_pos hinvpos]
    have hinv_le : b⁻¹ ≤ 7 := by
      have h := (div_le_iff₀ hbpos).mpr (by linarith : (1 : ℝ) ≤ 7 * b)
      simpa [one_div] using h
    have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
    rw [h12]
    have : b⁻¹ / 12 ≤ 7 / 12 := by
      rw [div_le_div_iff_of_pos_right (by norm_num)]; exact hinv_le
    exact this
  have hnorm_s : ‖s‖ ≤ 1 := by
    have hsSq : ‖s‖ ^ 2 = s.re ^ 2 + s.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hle := abs_le.mp hsi
    have hsq_im : s.im ^ 2 ≤ (1 / 1000000) ^ 2 := by
      have h1 : 0 ≤ 1 / 1000000 - s.im := by linarith
      have h2 : 0 ≤ 1 / 1000000 + s.im := by linarith
      nlinarith [mul_nonneg h1 h2]
    have hsq : ‖s‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [hsSq, hsre, one_pow]
      nlinarith [hsq_im]
    exact (sq_le_sq₀ (norm_nonneg s) (by norm_num)).mp hsq
  have hnorm_half : ‖s - (1 / 2 : ℂ)‖ ≤ 1 / 1000000 := by
    have heq : s - (1 / 2 : ℂ) = ((s.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, hsre]
    rw [heq, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hsi
  have hnorm_B : ‖((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hpos : 0 < b ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hbpos _
    rw [abs_of_pos hpos]
    exact real_rpow_neg_half_le_three_f8q3x hb1
  have hinner : ‖s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
      (s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ 1 / 20000 := by
    calc
      ‖s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
          (s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖
          ≤ ‖s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))‖ +
              ‖(s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖s‖ * ‖(b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ +
            ‖s - (1 / 2 : ℂ)‖ * ‖((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ := by
            rw [norm_mul, norm_mul]
      _ ≤ 1 * (4 / 100000) + (1 / 1000000) * 3 := by
            have hA := mul_le_mul hnorm_s hcp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
            have hB := mul_le_mul hnorm_half hnorm_B (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 1000000)
            linarith
      _ ≤ 1 / 20000 := by norm_num
  calc
    ‖(((b⁻¹ : ℝ) : ℂ) / 12) *
        (s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
          (s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))‖
        = ‖((b⁻¹ : ℝ) : ℂ) / 12‖ *
            ‖s * ((b : ℂ) ^ (-s) - ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
              (s - (1 / 2 : ℂ)) * ((b ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_mul]
    _ ≤ (7 / 12) * (1 / 20000) := by
          exact mul_le_mul hnormfactor hinner (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 10000 := by norm_num

private theorem F_error_bound_f8q3x {x : ℝ} (hx1 : (1 : ℝ) / 7 ≤ x) (hx2 : x ≤ 6 / 7)
    (s : ℂ) (hsre : s.re = 1 / 2) (hsi : |s.im| ≤ 1 / 1000000) :
    ‖((x : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s) + ((x + 2 : ℝ) : ℂ) ^ (-s)
       + ((x + 3 : ℝ) : ℂ) ^ (1 - s) / (s - 1)
       + (((x + 3 : ℝ) : ℂ) ^ (-s)) / 2
       + s * (((x + 3 : ℝ) : ℂ) ^ (-s - 1)) / 12) -
      (((x ^ (-(1 / 2 : ℝ)) + (x + 1) ^ (-(1 / 2 : ℝ)) + (x + 2) ^ (-(1 / 2 : ℝ))
        - 2 * (x + 3) ^ (1 / 2 : ℝ) + (1 / 2) * (x + 3) ^ (-(1 / 2 : ℝ))
        + (1 / 24) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ)‖ ≤ 1 / 1000 := by
  have hb1 : (1 : ℝ) / 7 ≤ x + 3 := by linarith
  have hb4 : x + 3 ≤ 4 := by linarith
  have hxle4 : x ≤ 4 := by linarith
  have hx1le4 : x + 1 ≤ 4 := by linarith
  have hx2le4 : x + 2 ≤ 4 := by linarith
  have hx11 : (1 : ℝ) / 7 ≤ x + 1 := by linarith
  have hx12 : (1 : ℝ) / 7 ≤ x + 2 := by linarith
  have hneg_re : (-s).re = -(1 / 2) := by rw [Complex.neg_re, hsre]
  have hneg_im : |(-s).im| ≤ 1 / 1000000 := by rw [Complex.neg_im, abs_neg]; exact hsi
  have hd1raw := cpow_diff_bound_f8q3x (y := x) hx1 hxle4 (w := -s) (Or.inl hneg_re) hneg_im
  rw [hneg_re] at hd1raw
  have hd2raw := cpow_diff_bound_f8q3x (y := x + 1) hx11 hx1le4 (w := -s) (Or.inl hneg_re) hneg_im
  rw [hneg_re] at hd2raw
  have hd3raw := cpow_diff_bound_f8q3x (y := x + 2) hx12 hx2le4 (w := -s) (Or.inl hneg_re) hneg_im
  rw [hneg_re] at hd3raw
  have hd4raw := term2_error_f8q3x hb1 hb4 s hsre hsi
  have hbase2 : ((((x + 3) ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (((1 / 2 : ℝ) : ℂ) - 1)) =
      (((-2 * (x + 3) ^ (1 / 2 : ℝ) : ℝ)) : ℂ) := by
    push_cast
    have hne : ((1 / 2 : ℂ) - 1) ≠ 0 := by norm_num
    field_simp [hne]
    ring
  rw [hbase2] at hd4raw
  have hd5raw := term3_error_f8q3x hb1 hb4 s hsre hsi
  have hbase3 : ((((x + 3) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) / 2 =
      ((((1 / 2 : ℝ) * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hbase3] at hd5raw
  have hd6raw := term4_error_f8q3x hb1 hb4 s hsre hsi
  have hdecomp : ((x : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (-s) + ((x + 2 : ℝ) : ℂ) ^ (-s)
       + ((x + 3 : ℝ) : ℂ) ^ (1 - s) / (s - 1)
       + (((x + 3 : ℝ) : ℂ) ^ (-s)) / 2
       + s * (((x + 3 : ℝ) : ℂ) ^ (-s - 1)) / 12) -
      (((x ^ (-(1 / 2 : ℝ)) + (x + 1) ^ (-(1 / 2 : ℝ)) + (x + 2) ^ (-(1 / 2 : ℝ))
        - 2 * (x + 3) ^ (1 / 2 : ℝ) + (1 / 2) * (x + 3) ^ (-(1 / 2 : ℝ))
        + (1 / 24) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ) =
      (((x : ℂ) ^ (-s) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
        (((x + 1 : ℝ) : ℂ) ^ (-s) - (((x + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
        (((x + 2 : ℝ) : ℂ) ^ (-s) - (((x + 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
        (((x + 3 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
          (((-2 * (x + 3) ^ (1 / 2 : ℝ) : ℝ)) : ℂ)) +
        ((((x + 3 : ℝ) : ℂ) ^ (-s)) / 2 -
          ((((1 / 2 : ℝ) * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ)) +
        (s * (((x + 3 : ℝ) : ℂ) ^ (-s - 1)) / 12 -
          ((((1 / 24 : ℝ) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ))) := by
    push_cast
    ring
  rw [hdecomp]
  have hd1 := hd1raw
  have hd2 := hd2raw
  have hd3 := hd3raw
  have hd4 := hd4raw
  have hd5 := hd5raw
  have hd6 := hd6raw
  set d1 : ℂ := (x : ℂ) ^ (-s) - ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set d2 : ℂ := ((x + 1 : ℝ) : ℂ) ^ (-s) - (((x + 1) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set d3 : ℂ := ((x + 2 : ℝ) : ℂ) ^ (-s) - (((x + 2) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  set d4 : ℂ := ((x + 3 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
    (((-2 * (x + 3) ^ (1 / 2 : ℝ) : ℝ)) : ℂ)
  set d5 : ℂ := (((x + 3 : ℝ) : ℂ) ^ (-s)) / 2 -
    ((((1 / 2 : ℝ) * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ)
  set d6 : ℂ := s * (((x + 3 : ℝ) : ℂ) ^ (-s - 1)) / 12 -
    ((((1 / 24 : ℝ) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)) : ℝ)) : ℂ)
  have hd1' : ‖d1‖ ≤ 4 / 100000 := hd1
  have hd2' : ‖d2‖ ≤ 4 / 100000 := hd2
  have hd3' : ‖d3‖ ≤ 4 / 100000 := hd3
  have hd4' : ‖d4‖ ≤ 1 / 10000 := hd4
  have hd5' : ‖d5‖ ≤ 1 / 50000 := hd5
  have hd6' : ‖d6‖ ≤ 1 / 10000 := hd6
  change ‖d1 + d2 + d3 + d4 + d5 + d6‖ ≤ 1 / 1000
  have t12 := norm_add_le d1 d2
  have t23 := norm_add_le (d1 + d2) d3
  have t34 := norm_add_le ((d1 + d2) + d3) d4
  have t45 := norm_add_le (((d1 + d2) + d3) + d4) d5
  have t56 := norm_add_le ((((d1 + d2) + d3) + d4) + d5) d6
  linarith

private theorem sqrt_bounds_f8q3x {q l u : ℝ} (hl : 0 ≤ l) (hu0 : 0 ≤ u)
    (h1 : l ^ 2 ≤ q) (h2 : q ≤ u ^ 2) :
    l ≤ Real.sqrt q ∧ Real.sqrt q ≤ u := by
  have hq : 0 ≤ q := le_trans (sq_nonneg l) h1
  constructor
  · exact (Real.le_sqrt hl hq).mpr h1
  · exact Real.sqrt_le_iff.mpr ⟨hu0, h2⟩

private theorem inv_sqrt_bounds_f8q3x {y l u : ℝ} (hlpos : 0 < l)
    (hlo : l ≤ Real.sqrt y) (hhi : Real.sqrt y ≤ u) :
    u⁻¹ ≤ (Real.sqrt y)⁻¹ ∧ (Real.sqrt y)⁻¹ ≤ l⁻¹ := by
  have hs : 0 < Real.sqrt y := lt_of_lt_of_le hlpos hlo
  constructor
  · rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hs hhi
  · rw [inv_eq_one_div, inv_eq_one_div]
    exact one_div_le_one_div_of_le hlpos hlo

private theorem R0_expr_eq_sqrt_f8q3x {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 2 : ℝ)) + (x + 1) ^ (-(1 / 2 : ℝ)) + (x + 2) ^ (-(1 / 2 : ℝ))
      - 2 * (x + 3) ^ (1 / 2 : ℝ) + (1 / 2) * (x + 3) ^ (-(1 / 2 : ℝ))
      + (1 / 24) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ))) =
    (Real.sqrt x)⁻¹ + (Real.sqrt (x + 1))⁻¹ + (Real.sqrt (x + 2))⁻¹
      - 2 * Real.sqrt (x + 3) + (1 / 2) * (Real.sqrt (x + 3))⁻¹
      + (1 / 24) * (x + 3)⁻¹ * (Real.sqrt (x + 3))⁻¹ := by
  have hx1 : 0 ≤ x + 1 := by linarith
  have hx2 : 0 ≤ x + 2 := by linarith
  have hx3 : 0 ≤ x + 3 := by linarith
  rw [Real.rpow_neg hx (1 / 2), Real.rpow_neg hx1 (1 / 2), Real.rpow_neg hx2 (1 / 2),
    Real.rpow_neg hx3 (1 / 2)]
  rw [← Real.sqrt_eq_rpow x, ← Real.sqrt_eq_rpow (x + 1), ← Real.sqrt_eq_rpow (x + 2),
    ← Real.sqrt_eq_rpow (x + 3)]

private theorem R0_a1_bounds_f8q3x :
    (201 / 200 : ℝ) ≤
      (((1 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((1 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((1 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((1 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((1 / 7 : ℝ) + 3)⁻¹ * ((1 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)))) ∧
      (((1 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((1 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((1 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((1 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((1 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((1 / 7 : ℝ) + 3)⁻¹ * ((1 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)))) ≤ 101 / 100 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (1 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (1 / 7 : ℝ)) (l := 3779 / 10000) (u := 3780 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((1 / 7 : ℝ) + 1)) (l := 10690 / 10000) (u := 10691 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((1 / 7 : ℝ) + 2)) (l := 14638 / 10000) (u := 14639 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((1 / 7 : ℝ) + 3)) (l := 17728 / 10000) (u := 17729 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (1 / 7 : ℝ)) (l := 3779 / 10000) (u := 3780 / 10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((1 / 7 : ℝ) + 1)) (l := 10690 / 10000) (u := 10691 / 10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((1 / 7 : ℝ) + 2)) (l := 14638 / 10000) (u := 14639 / 10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((1 / 7 : ℝ) + 3)) (l := 17728 / 10000) (u := 17729 / 10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private theorem R0_a2_bounds_f8q3x :
    (7/100 : ℝ) ≤
      ((2 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((2 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((2 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((2 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((2 / 7 : ℝ) + 3)⁻¹ * ((2 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ∧
      ((2 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((2 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((2 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((2 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((2 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((2 / 7 : ℝ) + 3)⁻¹ * ((2 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ≤ 3/40 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (2 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (2 / 7 : ℝ)) (l := 5345/10000) (u := 5346/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((2 / 7 : ℝ) + 1)) (l := 11338/10000) (u := 11339/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((2 / 7 : ℝ) + 2)) (l := 15118/10000) (u := 15119/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((2 / 7 : ℝ) + 3)) (l := 18126/10000) (u := 18127/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (2 / 7 : ℝ)) (l := 5345/10000) (u := 5346/10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((2 / 7 : ℝ) + 1)) (l := 11338/10000) (u := 11339/10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((2 / 7 : ℝ) + 2)) (l := 15118/10000) (u := 15119/10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((2 / 7 : ℝ) + 3)) (l := 18126/10000) (u := 18127/10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private theorem R0_a3_bounds_f8q3x :
    (-17/40 : ℝ) ≤
      ((3 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((3 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((3 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((3 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((3 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((3 / 7 : ℝ) + 3)⁻¹ * ((3 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ∧
      ((3 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((3 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((3 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((3 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((3 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((3 / 7 : ℝ) + 3)⁻¹ * ((3 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ≤ -21/50 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (3 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (3 / 7 : ℝ)) (l := 6546/10000) (u := 6547/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((3 / 7 : ℝ) + 1)) (l := 11952/10000) (u := 11953/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((3 / 7 : ℝ) + 2)) (l := 15583/10000) (u := 15584/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((3 / 7 : ℝ) + 3)) (l := 18516/10000) (u := 18517/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (3 / 7 : ℝ)) (l := 6546/10000) (u := 6547/10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((3 / 7 : ℝ) + 1)) (l := 11952/10000) (u := 11953/10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((3 / 7 : ℝ) + 2)) (l := 15583/10000) (u := 15584/10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((3 / 7 : ℝ) + 3)) (l := 18516/10000) (u := 18517/10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private theorem R0_a4_bounds_f8q3x :
    (-77/100 : ℝ) ≤
      ((4 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((4 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((4 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((4 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((4 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((4 / 7 : ℝ) + 3)⁻¹ * ((4 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ∧
      ((4 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((4 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((4 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((4 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((4 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((4 / 7 : ℝ) + 3)⁻¹ * ((4 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ≤ -19/25 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (4 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (4 / 7 : ℝ)) (l := 7559/10000) (u := 7560/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((4 / 7 : ℝ) + 1)) (l := 12535/10000) (u := 12536/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((4 / 7 : ℝ) + 2)) (l := 16035/10000) (u := 16036/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((4 / 7 : ℝ) + 3)) (l := 18898/10000) (u := 18899/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (4 / 7 : ℝ)) (l := 7559/10000) (u := 7560/10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((4 / 7 : ℝ) + 1)) (l := 12535/10000) (u := 12536/10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((4 / 7 : ℝ) + 2)) (l := 16035/10000) (u := 16036/10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((4 / 7 : ℝ) + 3)) (l := 18898/10000) (u := 18899/10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private theorem R0_a5_bounds_f8q3x :
    (-26/25 : ℝ) ≤
      ((5 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((5 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((5 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((5 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((5 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((5 / 7 : ℝ) + 3)⁻¹ * ((5 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ∧
      ((5 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((5 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((5 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((5 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((5 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((5 / 7 : ℝ) + 3)⁻¹ * ((5 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ≤ -207/200 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (5 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (5 / 7 : ℝ)) (l := 8451/10000) (u := 8452/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((5 / 7 : ℝ) + 1)) (l := 13093/10000) (u := 13094/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((5 / 7 : ℝ) + 2)) (l := 16475/10000) (u := 16476/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((5 / 7 : ℝ) + 3)) (l := 19272/10000) (u := 19273/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (5 / 7 : ℝ)) (l := 8451/10000) (u := 8452/10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((5 / 7 : ℝ) + 1)) (l := 13093/10000) (u := 13094/10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((5 / 7 : ℝ) + 2)) (l := 16475/10000) (u := 16476/10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((5 / 7 : ℝ) + 3)) (l := 19272/10000) (u := 19273/10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private theorem R0_a6_bounds_f8q3x :
    (-253/200 : ℝ) ≤
      ((6 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((6 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((6 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((6 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((6 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((6 / 7 : ℝ) + 3)⁻¹ * ((6 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ∧
      ((6 / 7 : ℝ) ^ (-(1 / 2 : ℝ)) + ((6 / 7 : ℝ) + 1) ^ (-(1 / 2 : ℝ)) +
        ((6 / 7 : ℝ) + 2) ^ (-(1 / 2 : ℝ)) - 2 * ((6 / 7 : ℝ) + 3) ^ (1 / 2 : ℝ) +
        (1 / 2) * ((6 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ)) +
        (1 / 24) * ((6 / 7 : ℝ) + 3)⁻¹ * ((6 / 7 : ℝ) + 3) ^ (-(1 / 2 : ℝ))) ≤ -63/50 := by
  rw [R0_expr_eq_sqrt_f8q3x (x := (6 / 7 : ℝ)) (by norm_num)]
  have h0 := sqrt_bounds_f8q3x (q := (6 / 7 : ℝ)) (l := 9258/10000) (u := 9259/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := sqrt_bounds_f8q3x (q := ((6 / 7 : ℝ) + 1)) (l := 13627/10000) (u := 13628/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := sqrt_bounds_f8q3x (q := ((6 / 7 : ℝ) + 2)) (l := 16903/10000) (u := 16904/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := sqrt_bounds_f8q3x (q := ((6 / 7 : ℝ) + 3)) (l := 19639/10000) (u := 19640/10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have i0 := inv_sqrt_bounds_f8q3x (y := (6 / 7 : ℝ)) (l := 9258/10000) (u := 9259/10000)
    (by norm_num) h0.1 h0.2
  have i1 := inv_sqrt_bounds_f8q3x (y := ((6 / 7 : ℝ) + 1)) (l := 13627/10000) (u := 13628/10000)
    (by norm_num) h1.1 h1.2
  have i2 := inv_sqrt_bounds_f8q3x (y := ((6 / 7 : ℝ) + 2)) (l := 16903/10000) (u := 16904/10000)
    (by norm_num) h2.1 h2.2
  have i3 := inv_sqrt_bounds_f8q3x (y := ((6 / 7 : ℝ) + 3)) (l := 19639/10000) (u := 19640/10000)
    (by norm_num) h3.1 h3.2
  constructor <;> linarith [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, h3.1, h3.2]

private lemma zmod7_2_eq_3mul3_f8q3x : (2 : ZMod 7) = (3 : ZMod 7) * (3 : ZMod 7) := by decide
private lemma zmod7_4_eq_2mul2_f8q3x : (4 : ZMod 7) = (2 : ZMod 7) * (2 : ZMod 7) := by decide
private lemma zmod7_5_eq_3mul4_f8q3x : (5 : ZMod 7) = (3 : ZMod 7) * (4 : ZMod 7) := by decide
private lemma zmod7_6_eq_3mul2_f8q3x : (6 : ZMod 7) = (3 : ZMod 7) * (2 : ZMod 7) := by decide
private lemma zmod7_pow6_f8q3x : (3 : ZMod 7) ^ 6 = 1 := by decide
private lemma zmod7_pow1_ne_f8q3x : (3 : ZMod 7) ^ 1 ≠ 1 := by decide
private lemma zmod7_pow2_ne_f8q3x : (3 : ZMod 7) ^ 2 ≠ 1 := by decide
private lemma zmod7_pow3_ne_f8q3x : (3 : ZMod 7) ^ 3 ≠ 1 := by decide
private lemma zmod7_pow4_ne_f8q3x : (3 : ZMod 7) ^ 4 ≠ 1 := by decide
private lemma zmod7_pow5_ne_f8q3x : (3 : ZMod 7) ^ 5 ≠ 1 := by decide
private lemma zmod7_3_ne_zero_f8q3x : (3 : ZMod 7) ≠ 0 := by decide

private theorem cubic_char_data_f8q3x :
    ∃ χ : DirichletCharacter ℂ 7, χ.IsPrimitive ∧
      χ (1 : ℕ) = 1 ∧
      χ (2 : ℕ) = (⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ : ℂ) ^ 2 ∧
      χ (3 : ℕ) = (⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ : ℂ) ∧
      χ (4 : ℕ) = (⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ : ℂ) ∧
      χ (5 : ℕ) = (⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ : ℂ) ^ 2 ∧
      χ (6 : ℕ) = 1 := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  haveI : NeZero 7 := ⟨by decide⟩
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hω2 : ω ^ 2 = -ω - 1 := by
    apply Complex.ext
    · simp [ω, pow_two, Complex.mul_re, Complex.mul_im]
      nlinarith [hsq3]
    · simp [ω, pow_two, Complex.mul_re, Complex.mul_im]
      ring
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * (-ω - 1) := by rw [hω2]
      _ = -(ω ^ 2) - ω := by ring
      _ = -(-ω - 1) - ω := by rw [hω2]
      _ = 1 := by ring
  have hω_ne : ω ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [ω] at hre
  let ζ : ℂˣ := Units.mk0 ω hω_ne
  have hcard : Fintype.card (ZMod 7)ˣ = 6 := by
    rw [ZMod.card_units 7]
  have hζ : ζ ∈ rootsOfUnity (Fintype.card (ZMod 7)ˣ) ℂ := by
    rw [_root_.mem_rootsOfUnity, hcard]
    apply Units.ext
    change ω ^ 6 = (1 : ℂ)
    calc ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hω3]; norm_num
  let g : (ZMod 7)ˣ := ZMod.unitOfCoprime 3 (by norm_num)
  have hpow_ne : ∀ k : ℕ, (3 : ZMod 7) ^ k ≠ 1 → g ^ k ≠ 1 := by
    intro k hk hgk
    apply hk
    have hv := congrArg (fun u : (ZMod 7)ˣ => (u : ZMod 7)) hgk
    simpa [g, ZMod.coe_unitOfCoprime] using hv
  have hg6 : g ^ 6 = 1 := by
    apply Units.ext
    simpa [g, ZMod.coe_unitOfCoprime] using zmod7_pow6_f8q3x
  have horder : orderOf g = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    constructor
    · exact hg6
    · intro m hm6 hm0
      interval_cases m
      · exact hpow_ne 1 zmod7_pow1_ne_f8q3x
      · exact hpow_ne 2 zmod7_pow2_ne_f8q3x
      · exact hpow_ne 3 zmod7_pow3_ne_f8q3x
      · exact hpow_ne 4 zmod7_pow4_ne_f8q3x
      · exact hpow_ne 5 zmod7_pow5_ne_f8q3x
  have hcardUnits : Nat.card (ZMod 7)ˣ = 6 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units 7]
  have htop : Subgroup.zpowers g = ⊤ := by
    exact Subgroup.eq_top_of_card_eq (Subgroup.zpowers g)
      (by rw [Nat.card_zpowers, horder, hcardUnits])
  have hg : ∀ x : (ZMod 7)ˣ, x ∈ Subgroup.zpowers g := by
    intro x
    rw [htop]
    exact Subgroup.mem_top x
  let χ : DirichletCharacter ℂ 7 := MulChar.ofRootOfUnity hζ hg
  have hχ3z : χ (3 : ZMod 7) = ω := by
    change (MulChar.ofRootOfUnity hζ hg) (3 : ZMod 7) = ω
    have h := MulChar.ofRootOfUnity_spec hζ hg
    rw [show ((g : (ZMod 7)ˣ) : ZMod 7) = (3 : ZMod 7) from ZMod.coe_unitOfCoprime 3 (by norm_num)] at h
    rw [h]
    rfl
  have hχ1 : χ (1 : ℕ) = 1 := by
    change χ (1 : ZMod 7) = 1
    exact map_one χ
  have hχ2 : χ (2 : ℕ) = ω ^ 2 := by
    change χ (2 : ZMod 7) = ω ^ 2
    rw [zmod7_2_eq_3mul3_f8q3x, map_mul χ, hχ3z, ← pow_two]
  have hχ3 : χ (3 : ℕ) = ω := by
    change χ (3 : ZMod 7) = ω
    exact hχ3z
  have hχ4 : χ (4 : ℕ) = ω := by
    change χ (4 : ZMod 7) = ω
    rw [zmod7_4_eq_2mul2_f8q3x, map_mul χ]
    have h2z : χ (2 : ZMod 7) = ω ^ 2 := by
      change χ (2 : ℕ) = ω ^ 2
      exact hχ2
    rw [h2z]
    calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
      _ = ω := by rw [hω3]; ring
  have hχ5 : χ (5 : ℕ) = ω ^ 2 := by
    change χ (5 : ZMod 7) = ω ^ 2
    rw [zmod7_5_eq_3mul4_f8q3x, map_mul χ]
    have h4z : χ (4 : ZMod 7) = ω := by
      change χ (4 : ℕ) = ω
      exact hχ4
    rw [hχ3z, h4z, ← pow_two]
  have hχ6 : χ (6 : ℕ) = 1 := by
    change χ (6 : ZMod 7) = 1
    rw [zmod7_6_eq_3mul2_f8q3x, map_mul χ]
    have h2z : χ (2 : ZMod 7) = ω ^ 2 := by
      change χ (2 : ℕ) = ω ^ 2
      exact hχ2
    rw [hχ3z, h2z]
    calc ω * ω ^ 2 = ω ^ 3 := by ring
      _ = 1 := hω3
  have hne : χ ≠ 1 := by
    intro h1
    have hval : χ (3 : ZMod 7) = 1 := by
      rw [h1]
      exact MulChar.one_apply (isUnit_iff_ne_zero.mpr zmod7_3_ne_zero_f8q3x)
    rw [hχ3z] at hval
    have hre := congrArg Complex.re hval
    simp [ω] at hre
    norm_num at hre
  have hprim : χ.IsPrimitive := by
    change χ.conductor = 7
    rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp χ.conductor_dvd_level with h1 | h7
    · exact False.elim (hne ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1))
    · exact h7
  refine ⟨χ, hprim, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hχ1
  · exact hχ2
  · exact hχ3
  · exact hχ4
  · exact hχ5
  · exact hχ6

private theorem seven_rpow_neg_half_bounds_f8q3x :
    (1 / 3 : ℝ) < (7 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (7 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 2 := by
  have hpos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt3 : Real.sqrt 7 < 3 := by
    rw [Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 7) (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hsq_gt2 : (2 : ℝ) < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrw : (7 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 7)⁻¹ := by
    rw [Real.rpow_neg (by norm_num) (1 / 2), ← Real.sqrt_eq_rpow]
  rw [hrw]
  constructor
  · rw [inv_eq_one_div, lt_div_iff₀ hpos]
    nlinarith
  · rw [inv_eq_one_div, div_lt_iff₀ hpos]
    nlinarith

private theorem RHS_gt_half_f8q3x {s : ℂ} (hsre : s.re = 1 / 2) :
    (1 / 2 : ℝ) <
      (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
          ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
  have h7 := seven_rpow_neg_half_bounds_f8q3x
  have hterm : ∀ a ∈ (Finset.Icc 1 6 : Finset ℕ),
      (1 / 2 : ℝ) ≤ ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) := by
    intro a ha
    have ha_mem := Finset.mem_Icc.mp ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_mem.1
    have ha6 : (a : ℝ) ≤ 6 := by exact_mod_cast ha_mem.2
    have hbpos : 0 < (3 : ℝ) + (a : ℝ) / 7 := by linarith
    have hsqrtpos : 0 < Real.sqrt ((3 : ℝ) + (a : ℝ) / 7) := Real.sqrt_pos.mpr hbpos
    have hsqrt_le : Real.sqrt ((3 : ℝ) + (a : ℝ) / 7) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith
    have hinv : (1 / 2 : ℝ) ≤ (Real.sqrt ((3 : ℝ) + (a : ℝ) / 7))⁻¹ := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le hsqrtpos hsqrt_le
    rw [hsre, Real.rpow_neg hbpos.le (1 / 2), ← Real.sqrt_eq_rpow]
    exact hinv
  have hsum : (3 : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) := by
    have hhalf : (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), (1 / 2 : ℝ)) = 3 := by
      rw [Finset.sum_const, Nat.card_Icc 1 6]
      norm_num
    calc (3 : ℝ) = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), (1 / 2 : ℝ) := hhalf.symm
      _ ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re) :=
        Finset.sum_le_sum hterm
  rw [hsre] at hsum ⊢
  have hp : (1 / 3 : ℝ) < (7 : ℝ) ^ (-(1 / 2 : ℝ)) := h7.1
  have hp_pos : 0 < (7 : ℝ) ^ (-(1 / 2 : ℝ)) := lt_trans (by norm_num) hp
  have hprod : (1 : ℝ) < (7 : ℝ) ^ (-(1 / 2 : ℝ)) *
      (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-(1 / 2 : ℝ))) := by
    have := mul_lt_mul hp hsum (by norm_num) hp_pos.le
    norm_num at this
    exact this
  linarith

theorem not_LEAF_main_term_lower_bound :
    ¬ (type_of% @LeanLab.HelfgottMajor.DecompF8919.LEAF_main_term_lower_bound) := by
  intro h
  obtain ⟨χ, hprim, hχ1, hχ2, hχ3, hχ4, hχ5, hχ6⟩ := cubic_char_data_f8q3x
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  let s : ℂ := ⟨1 / 2, 1 / 1000000⟩
  have hsre : s.re = 1 / 2 := rfl
  have hsim : |s.im| ≤ 1 / 1000000 := by norm_num [s]
  have hs0 : (1 / 2 : ℝ) ≤ s.re := by norm_num [s]
  have hs1 : s.re < 1 := by norm_num [s]
  have ht0 : 0 < s.im := by norm_num [s]
  have ht1 : s.im ≤ 1 := by norm_num [s]
  have hineq := h χ hprim s hs0 hs1 ht0 ht1
  have hχ2w : χ (2 : ℕ) = ω ^ 2 := hχ2
  have hχ3w : χ (3 : ℕ) = ω := hχ3
  have hχ4w : χ (4 : ℕ) = ω := hχ4
  have hχ5w : χ (5 : ℕ) = ω ^ 2 := hχ5
  have hχ1z : χ (1 : ZMod 7) = 1 := by simpa using hχ1
  have hχ2z : χ (2 : ZMod 7) = ω ^ 2 := by simpa using hχ2w
  have hχ3z : χ (3 : ZMod 7) = ω := by simpa using hχ3w
  have hχ4z : χ (4 : ZMod 7) = ω := by simpa using hχ4w
  have hχ5z : χ (5 : ZMod 7) = ω ^ 2 := by simpa using hχ5w
  have hχ6z : χ (6 : ZMod 7) = 1 := by simpa using hχ6
  have hω2 : ω ^ 2 = -ω - 1 := by
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    apply Complex.ext
    · simp [ω, pow_two, Complex.mul_re]
      nlinarith [hsq3]
    · simp [ω, pow_two, Complex.mul_im]
      ring
  let G : ℕ → ℂ := fun a =>
    ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
      ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
      ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
      s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)
  let S : ℂ := ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a * G a
  have hS_eq_expr : (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)) = S := by
    rfl
  have hineqS : (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 ≤
      ‖(7 : ℂ) ^ (-s) * S‖ := by
    rwa [hS_eq_expr] at hineq
  have hR0exists : ∃ F : ℝ → ℝ, ∀ x : ℝ, F x =
      x ^ (-(1 / 2 : ℝ)) + (x + 1) ^ (-(1 / 2 : ℝ)) + (x + 2) ^ (-(1 / 2 : ℝ))
        - 2 * (x + 3) ^ (1 / 2 : ℝ) + (1 / 2) * (x + 3) ^ (-(1 / 2 : ℝ))
        + (1 / 24) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)) :=
    ⟨fun x => x ^ (-(1 / 2 : ℝ)) + (x + 1) ^ (-(1 / 2 : ℝ)) + (x + 2) ^ (-(1 / 2 : ℝ))
        - 2 * (x + 3) ^ (1 / 2 : ℝ) + (1 / 2) * (x + 3) ^ (-(1 / 2 : ℝ))
        + (1 / 24) * (x + 3)⁻¹ * (x + 3) ^ (-(1 / 2 : ℝ)), fun x => rfl⟩
  obtain ⟨R0, hR0eq⟩ := hR0exists
  have hr1 : (201 / 200 : ℝ) ≤ R0 (1 / 7) ∧ R0 (1 / 7) ≤ 101 / 100 := by
    rw [hR0eq (1 / 7)]; exact R0_a1_bounds_f8q3x
  have hr2 : (7 / 100 : ℝ) ≤ R0 (2 / 7) ∧ R0 (2 / 7) ≤ 3 / 40 := by
    rw [hR0eq (2 / 7)]; exact R0_a2_bounds_f8q3x
  have hr3 : (-17 / 40 : ℝ) ≤ R0 (3 / 7) ∧ R0 (3 / 7) ≤ -21 / 50 := by
    rw [hR0eq (3 / 7)]; exact R0_a3_bounds_f8q3x
  have hr4 : (-77 / 100 : ℝ) ≤ R0 (4 / 7) ∧ R0 (4 / 7) ≤ -19 / 25 := by
    rw [hR0eq (4 / 7)]; exact R0_a4_bounds_f8q3x
  have hr5 : (-26 / 25 : ℝ) ≤ R0 (5 / 7) ∧ R0 (5 / 7) ≤ -207 / 200 := by
    rw [hR0eq (5 / 7)]; exact R0_a5_bounds_f8q3x
  have hr6 : (-253 / 200 : ℝ) ≤ R0 (6 / 7) ∧ R0 (6 / 7) ≤ -63 / 50 := by
    rw [hR0eq (6 / 7)]; exact R0_a6_bounds_f8q3x
  have hG_approx : ∀ a ∈ (Finset.Icc 1 6 : Finset ℕ),
      ‖G a - ((R0 ((a : ℝ) / 7)) : ℂ)‖ ≤ 1 / 1000 := by
    intro a ha
    have ha_mem := Finset.mem_Icc.mp ha
    have ha1 : (1 : ℝ) / 7 ≤ (a : ℝ) / 7 := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_mem.1
      linarith
    have ha6 : (a : ℝ) / 7 ≤ 6 / 7 := by
      have h6 : (a : ℝ) ≤ 6 := by exact_mod_cast ha_mem.2
      linarith
    have hF := F_error_bound_f8q3x (x := (a : ℝ) / 7) ha1 ha6 s hsre hsim
    have hGeq : G a =
        ((((a : ℝ) / 7 : ℝ) : ℂ) ^ (-s) + ((((a : ℝ) / 7) + 1 : ℝ) : ℂ) ^ (-s) +
          ((((a : ℝ) / 7) + 2 : ℝ) : ℂ) ^ (-s) +
          ((((a : ℝ) / 7) + 3 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
          (((((a : ℝ) / 7) + 3 : ℝ) : ℂ) ^ (-s)) / 2 +
          s * (((((a : ℝ) / 7) + 3 : ℝ) : ℂ) ^ (-s - 1)) / 12) := by
      dsimp [G]
      have hbase : ∀ n : ℕ, ((n : ℂ) + (a : ℂ) / 7) = ((((a : ℝ) / 7 + n : ℝ)) : ℂ) := by
        intro n
        push_cast
        ring
      simp_rw [hbase]
      have hsum3 : (∑ n ∈ Finset.range 3, ((((a : ℝ) / 7 + n : ℝ)) : ℂ) ^ (-s)) =
          ((((a : ℝ) / 7 + 0 : ℝ)) : ℂ) ^ (-s) + ((((a : ℝ) / 7 + 1 : ℝ)) : ℂ) ^ (-s) +
            ((((a : ℝ) / 7 + 2 : ℝ)) : ℂ) ^ (-s) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        norm_num
      rw [hsum3]
      have hb3 : ((3 : ℂ) + (a : ℂ) / 7) = ((((a : ℝ) / 7) + 3 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hb3]
      norm_num
    rw [hGeq]
    rw [hR0eq ((a : ℝ) / 7)]
    exact hF
  clear hR0eq
  have hχ7 : χ (7 : ℕ) = 0 := by
    haveI : Fact (1 < 7) := ⟨by norm_num⟩
    have h0 : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    rw [h0]
    exact χ.map_zero
  have hS_split : S = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * G a := by
    dsimp [S]
    rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)
      (f := fun a => χ a * G a)]
    change (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * G a) + χ (7 : ℕ) * G 7 =
      ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * G a
    rw [hχ7, zero_mul, add_zero]
  let S0 : ℂ := ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a * ((R0 ((a : ℝ) / 7)) : ℂ)
  have hS_diff : ‖S - S0‖ ≤ 6 / 1000 := by
    rw [hS_split]
    dsimp [S0]
    rw [← Finset.sum_sub_distrib]
    calc
      ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
          (χ a * G a - χ a * ((R0 ((a : ℝ) / 7)) : ℂ))‖
        ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ‖χ a * G a - χ a * ((R0 ((a : ℝ) / 7)) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), (1 / 1000 : ℝ) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← mul_sub, norm_mul]
        have hmul := mul_le_mul (χ.norm_le_one (a : ZMod 7)) (hG_approx a ha)
          (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        calc ‖χ a‖ * ‖G a - ((R0 ((a : ℝ) / 7)) : ℂ)‖ ≤ 1 * (1 / 1000) := hmul
          _ = 1 / 1000 := by ring
    _ = 6 / 1000 := by
        rw [Finset.sum_const, Nat.card_Icc 1 6]
        norm_num
  have hS0_exp : S0 =
      ((R0 (1 / 7)) : ℂ) + ω ^ 2 * ((R0 (2 / 7)) : ℂ) + ω * ((R0 (3 / 7)) : ℂ) +
        ω * ((R0 (4 / 7)) : ℂ) + ω ^ 2 * ((R0 (5 / 7)) : ℂ) + ((R0 (6 / 7)) : ℂ) := by
    dsimp [S0]
    rw [show (Finset.Icc 1 6 : Finset ℕ) = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]
    simp [hχ1z, hχ2z, hχ3z, hχ4z, hχ5z, hχ6z]
    ring
  have hS0_form : S0 =
      ((R0 (1 / 7) + R0 (6 / 7) - (R0 (2 / 7) + R0 (5 / 7)) : ℝ) : ℂ) +
        ((R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7)) : ℝ) : ℂ) * ω := by
    rw [hS0_exp, hω2]
    push_cast
    ring
  have hS0_re : S0.re = R0 (1 / 7) + R0 (6 / 7) -
      (R0 (2 / 7) + R0 (3 / 7) + R0 (4 / 7) + R0 (5 / 7)) / 2 := by
    rw [hS0_form]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ω]
    ring
  have hS0_im : S0.im = (Real.sqrt 3 / 2) *
      (R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7))) := by
    rw [hS0_form]
    simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ω]
    ring
  have hA_lo : -(13 / 50 : ℝ) ≤ R0 (1 / 7) + R0 (6 / 7) := by linarith [hr1.1, hr6.1]
  have hA_hi : R0 (1 / 7) + R0 (6 / 7) ≤ -1 / 4 := by linarith [hr1.2, hr6.2]
  have hT_lo : -(433 / 200 : ℝ) ≤ R0 (2 / 7) + R0 (3 / 7) + R0 (4 / 7) + R0 (5 / 7) := by
    linarith [hr2.1, hr3.1, hr4.1, hr5.1]
  have hT_hi : R0 (2 / 7) + R0 (3 / 7) + R0 (4 / 7) + R0 (5 / 7) ≤ -107 / 50 := by
    linarith [hr2.2, hr3.2, hr4.2, hr5.2]
  have hRe_lo : 0 < S0.re := by rw [hS0_re]; linarith [hA_lo, hT_hi]
  have hRe_hi : S0.re ≤ 21 / 25 := by rw [hS0_re]; linarith [hA_hi, hT_lo]
  have hD_lo : -(47 / 200 : ℝ) ≤
      R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7)) := by
    linarith [hr3.1, hr4.1, hr2.2, hr5.2]
  have hD_hi : R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7)) ≤ -21 / 100 := by
    linarith [hr3.2, hr4.2, hr2.1, hr5.1]
  have hsqrt3_le : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hIm_abs : |S0.im| ≤ 1 / 4 := by
    rw [hS0_im, abs_mul]
    have hpos : 0 < Real.sqrt 3 / 2 := by positivity
    rw [abs_of_pos hpos]
    have hsqrt_le1 : Real.sqrt 3 / 2 ≤ 1 := by linarith
    have hD_abs : |R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7))| ≤ 47 / 200 := by
      rw [abs_le]
      constructor <;> linarith [hD_lo, hD_hi]
    calc (Real.sqrt 3 / 2) * |R0 (3 / 7) + R0 (4 / 7) - (R0 (2 / 7) + R0 (5 / 7))|
        ≤ 1 * (47 / 200) :=
          mul_le_mul hsqrt_le1 hD_abs (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hRe_sq : S0.re ^ 2 ≤ (21 / 25) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hRe_lo) hRe_hi 2
  have hIm_sq : S0.im ^ 2 ≤ (1 / 4) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg S0.im) hIm_abs 2
    rwa [sq_abs] at h
  have hS0_sq : ‖S0‖ ^ 2 ≤ (9 / 10) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hRe_sq, hIm_sq]
  have hS0_norm : ‖S0‖ ≤ 9 / 10 :=
    (sq_le_sq₀ (norm_nonneg S0) (by norm_num)).mp hS0_sq
  have hS_norm : ‖S‖ ≤ 1 := by
    have htri : ‖S‖ ≤ ‖S0‖ + ‖S - S0‖ := by
      have h := norm_add_le S0 (S - S0)
      have heq : S0 + (S - S0) = S := by ring
      rw [heq] at h
      exact h
    linarith [hS0_norm, hS_diff, htri]
  have hn7 : ‖(7 : ℂ) ^ (-s)‖ = (7 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h : ‖((7 : ℝ) : ℂ) ^ (-s)‖ = (7 : ℝ) ^ (-s).re :=
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 7) (-s)
    rw [show ((7 : ℝ) : ℂ) = (7 : ℂ) by norm_num] at h
    rw [h, Complex.neg_re, hsre]
  have hLHS_lt : ‖(7 : ℂ) ^ (-s) * S‖ < 1 / 2 := by
    rw [norm_mul, hn7]
    have hpos7 : 0 < (7 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h7half : (7 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 / 2 := seven_rpow_neg_half_bounds_f8q3x.2
    calc (7 : ℝ) ^ (-(1 / 2 : ℝ)) * ‖S‖
        ≤ (7 : ℝ) ^ (-(1 / 2 : ℝ)) * 1 := mul_le_mul_of_nonneg_left hS_norm hpos7.le
      _ = (7 : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ < 1 / 2 := h7half
  have hRHS_gt := RHS_gt_half_f8q3x (s := s) hsre
  linarith [hineqS, hLHS_lt, hRHS_gt]


end LeanLab.HelfgottMajor.DecompF8919
