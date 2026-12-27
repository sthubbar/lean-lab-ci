import LeanLab.task6562.DecompF6562

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b
open Complex MeasureTheory Filter Set
open scoped Topology

private lemma binet_kernel_norm_m4x9f (t : ℝ) (ht : 0 < t) :
    ‖1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))‖ ≤ 1 := by
  have hc : (1 / (t : ℂ) - 1 / (1 - (Real.exp (-t) : ℂ))) =
      ((1 / t - 1 / (1 - Real.exp (-t)) : ℝ) : ℂ) := by push_cast; ring
  rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h3 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := Real.add_one_le_exp t
    have hm : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have hd : 0 < 1 - Real.exp (-t) := by linarith
  constructor
  · rw [div_sub_div _ _ ht.ne' hd.ne', le_div_iff₀ (mul_pos ht hd)]
    nlinarith
  · have hle0 : 1 / t - 1 / (1 - Real.exp (-t)) ≤ 0 := by
      rw [sub_nonpos, div_le_div_iff₀ ht hd]
      linarith
    linarith

private lemma log_le_one_of_mem_m4x9f {x : ℝ} (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 2) :
    |Real.log x| ≤ 1 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx0
  rw [abs_le]
  constructor
  · have hinv : x⁻¹ ≤ 2 := by
      simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hx0
    have h2 : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
    have hlinv : Real.log x = - Real.log x⁻¹ := by
      rw [Real.log_inv, neg_neg]
    rw [hlinv]
    linarith
  · have h := Real.log_le_sub_one_of_pos hxpos
    linarith

private lemma digamma_bound_window_m4x9f {t : ℝ} (ht : |t| ≤ 7 / 4) :
    ‖Complex.digamma ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤ 7 := by
  set z : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I with hz
  have hzre : 0 < z.re := by simp [z]
  have hlap := LeanLab.HelfgottMajor.Prep1122BinetSplit.digamma_log_laplace z hzre
  have hInt : ‖∫ s in Set.Ioi (0 : ℝ),
      (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ ≤ 2 := by
    have hbound : ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ‖(1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ ≤
          Real.exp (-(1 / 2 : ℝ) * s) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with s hs
      have hs0 : 0 < s := hs
      rw [norm_mul, Complex.norm_exp]
      have hker := binet_kernel_norm_m4x9f s hs0
      have hre : (-(s : ℂ) * z).re = -(1 / 2 : ℝ) * s := by
        simp [z]; ring
      rw [hre]
      calc ‖1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))‖ * Real.exp (-(1 / 2 : ℝ) * s)
          ≤ 1 * Real.exp (-(1 / 2 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right hker (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * s) := one_mul _
    have hgi : IntegrableOn (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * s)) (Set.Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0
    have h1 := norm_integral_le_of_norm_le hgi hbound
    calc ‖∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖
        ≤ ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * s) := h1
      _ = 2 := by
        rw [integral_exp_mul_Ioi (by norm_num : (-(1 / 2 : ℝ)) < 0) 0]
        norm_num
  have hlog : ‖Complex.log z‖ ≤ 5 := by
    have hz_ge : (1 / 2 : ℝ) ≤ ‖z‖ := by
      have h := Complex.abs_re_le_norm z
      have hre : z.re = 1 / 2 := by simp [z]
      rw [hre] at h
      simpa using h
    have hz_le : ‖z‖ ≤ 2 := by
      have hsq : ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z]
        ring
      have ht2 : t ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg t) ht 2
        simpa [sq_abs] using h
      have hnorm0 : 0 ≤ ‖z‖ := norm_nonneg _
      nlinarith [norm_nonneg z, hsq, ht2, sq_nonneg (‖z‖ - 2)]
    have hlogre : |(Complex.log z).re| ≤ 1 := by
      rw [Complex.log_re]
      exact log_le_one_of_mem_m4x9f hz_ge hz_le
    have hlogim : |(Complex.log z).im| ≤ Real.pi := by
      rw [Complex.log_im]
      exact Complex.abs_arg_le_pi z
    have hb := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    linarith [abs_nonneg (Complex.log z).re, abs_nonneg (Complex.log z).im]
  calc ‖Complex.digamma z‖ = ‖Complex.log z + ∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ := by
          rw [hlap]
    _ ≤ ‖Complex.log z‖ + ‖∫ s in Set.Ioi (0 : ℝ),
        (1 / (s : ℂ) - 1 / (1 - (Real.exp (-s) : ℂ))) * Complex.exp (-(s : ℂ) * z)‖ := norm_add_le _ _
    _ ≤ 5 + 2 := add_le_add hlog hInt
    _ ≤ 7 := by norm_num

private lemma log_W_lower_m4x9f :
    (20 : ℝ) < ‖Complex.log (-(2 * (Real.pi : ℂ) * ((1000000000000 : ℝ) : ℂ) * Complex.I))‖ := by
  let W : ℂ := -(2 * (Real.pi : ℂ) * ((1000000000000 : ℝ) : ℂ) * Complex.I)
  have hWnorm : ‖W‖ = 2 * Real.pi * 1000000000000 := by
    have hc : W = -(((2 * Real.pi * 1000000000000 : ℝ) : ℂ) * Complex.I) := by
      dsimp [W]
      push_cast
      ring
    rw [hc, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hWpos : 0 < ‖W‖ := by rw [hWnorm]; positivity
  have hexp20 : Real.exp 20 < ‖W‖ := by
    rw [hWnorm]
    have h_expnat : Real.exp 20 = Real.exp 1 ^ 20 := by
      rw [show (20 : ℝ) = (20 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have h1 : Real.exp 1 ^ 20 < (3 : ℝ) ^ 20 := by
      exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num : (20 : ℕ) ≠ 0)
    have h3pow : (3 : ℝ) ^ 20 < 6000000000000 := by norm_num
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    nlinarith [h1, h3pow, hpi]
  have hlog20 : (20 : ℝ) < Real.log ‖W‖ := (Real.lt_log_iff_exp_lt hWpos).mpr hexp20
  have hre : (Complex.log W).re = Real.log ‖W‖ := Complex.log_re W
  have hrele : |(Complex.log W).re| ≤ ‖Complex.log W‖ := Complex.abs_re_le_norm _
  rw [hre] at hrele
  exact lt_of_lt_of_le hlog20 (le_trans (le_abs_self _) hrele)

theorem not_LEAF_log_deriv_F_bound :
    ¬ (type_of% @LEAF_log_deriv_F_bound) := by
  intro h
  let δ : ℝ := 1000000000000
  let t : ℝ := -11 / 8
  let s : ℂ := (1 / 2 : ℂ) + (t : ℝ) * Complex.I
  let W : ℂ := -(2 * (Real.pi : ℂ) * (δ : ℂ) * Complex.I)
  have hδ : 100 ≤ |δ| := by dsimp [δ]; norm_num
  have hlo : -(67 / 48) ≤ t := by dsimp [t]; norm_num
  have hhi : t ≤ -(11 / 8) := by dsimp [t]; norm_num
  have hb := h δ hδ hlo hhi
  have hb' : ‖deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s‖ ≤ 10 := by
    simpa [s, δ, t] using hb
  have ht7 : |t| ≤ 7 / 4 := by
    dsimp [t]; rw [abs_le]; constructor <;> norm_num
  have hpsi : ‖Complex.digamma s‖ ≤ 7 := by
    simpa [s] using digamma_bound_window_m4x9f ht7
  have hloglb : (20 : ℝ) < ‖Complex.log W‖ := by
    simpa [W, δ] using log_W_lower_m4x9f
  have hdiff := LEAF_log_deriv_diff_bound δ hδ hlo hhi
  have hdiff' : ‖deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
      (Complex.digamma s - Complex.log W)‖ ≤ 1 / 100 := by
    simpa [s, W, δ, t] using hdiff
  have hpsi_part : ‖Complex.digamma s -
      deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s‖ ≤ 7 + 10 := by
    have h := norm_sub_le (Complex.digamma s)
      (deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s)
    linarith [h, hpsi, hb']
  have hlog_upper : ‖Complex.log W‖ ≤ (1 / 100) + (7 + 10) := by
    have heq : Complex.log W =
        (deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
          (Complex.digamma s - Complex.log W)) +
        (Complex.digamma s -
          deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s) := by
      ring
    calc ‖Complex.log W‖
        = ‖(deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
            (Complex.digamma s - Complex.log W)) +
          (Complex.digamma s -
            deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s)‖ := by
            rw [← heq]
      _ ≤ ‖deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s -
            (Complex.digamma s - Complex.log W)‖ +
          ‖Complex.digamma s -
            deriv (fun z : ℂ => gaussianMellin δ z) s / gaussianMellin δ s‖ :=
            norm_add_le _ _
      _ ≤ (1 / 100) + (7 + 10) := by
            exact add_le_add hdiff' hpsi_part
  linarith

end LeanLab.HelfgottMajor.Decomp431a
