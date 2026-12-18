import LeanLab.HelfgottMajor.Gamma503

/-!
Independent sign obstruction for the upper quarter window of P0014.
The lab window is a derived split of the zero sampling estimate on pages 38 to 40.
At modulus one, shift zero and height nine eighths, its mean integral is negative.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task10521MeanWeight
open Real LeanLab.HelfgottArcs SplitGaussian123

theorem mellin_zero_eq (s : ℂ) (hs : 0 < s.re) :
    gaussianMellin 0 s =
      ((|(2 : ℝ)|⁻¹ : ℝ) : ℂ) *
        ((((1 / 2 : ℝ) : ℂ) ^ (-(s / 2))) * Complex.Gamma (s / 2)) := by
  have hre : 0 < (s / 2).re := by simp; linarith
  have h2 := mellin_comp_mul_left (fun x : ℝ => ((exp (-x) : ℝ) : ℂ)) (s / 2)
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hG : Complex.Gamma (s / 2) =
      mellin (fun x : ℝ => ((exp (-x) : ℝ) : ℂ)) (s / 2) := by
    rw [Complex.Gamma_eq_integral hre, Complex.GammaIntegral_eq_mellin]
  calc gaussianMellin 0 s
      = mellin (fun t : ℝ => (fun u : ℝ => ((exp (-((1 / 2 : ℝ) * u)) : ℝ) : ℂ))
          (t ^ (2 : ℝ))) s := by
        unfold gaussianMellin
        congr 1
        funext t
        simp only [e, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
          Real.rpow_two]
        congr 2
        ring
    _ = (|(2 : ℝ)|⁻¹ : ℝ) • mellin
        (fun u : ℝ => ((exp (-((1 / 2 : ℝ) * u)) : ℝ) : ℂ))
          (s / ((2 : ℝ) : ℂ)) :=
      mellin_comp_rpow (fun u : ℝ => ((exp (-((1 / 2 : ℝ) * u)) : ℝ) : ℂ)) s 2
    _ = _ := by
      rw [show ((2 : ℝ) : ℂ) = 2 by norm_num, h2, ← hG, Complex.real_smul, smul_eq_mul]

theorem mellin_zero_ne (s : ℂ) (hs : 0 < s.re) : gaussianMellin 0 s ≠ 0 := by
  have hre : 0 < (s / 2).re := by simp; linarith
  rw [mellin_zero_eq s hs]
  refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hre))
  rw [Ne, Complex.cpow_eq_zero_iff]
  intro h
  norm_num at h

theorem mellin_zero_line_continuous :
    Continuous (fun t : ℝ => gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)) := by
  have hre : ∀ t : ℝ, 0 < ((1 / 2 : ℂ) + (t : ℝ) * Complex.I).re := by
    intro t; simp
  have heq : (fun t : ℝ => gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)) =
      fun t : ℝ => ((|(2 : ℝ)|⁻¹ : ℝ) : ℂ) * ((((1 / 2 : ℝ) : ℂ) ^
        (-(((1 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2))) *
          Complex.Gamma (((1 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2)) := by
    funext t; exact mellin_zero_eq _ (hre t)
  rw [heq]
  have hlin : Continuous (fun t : ℝ => ((1 / 2 : ℂ) + (t : ℝ) * Complex.I) / 2) := by
    fun_prop
  refine continuous_const.mul (Continuous.mul ?_ ?_)
  · exact Continuous.const_cpow hlin.neg (Or.inl (by norm_num))
  · rw [continuous_iff_continuousAt]
    intro t
    refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp hlin.continuousAt
    intro m hm
    have := congrArg Complex.re hm
    simp at this
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem mean_integral_neg :
    (∫ t in (1 : ℝ)..(9 / 8 : ℝ),
      ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
        log (((1 : ℕ) : ℝ) * t / (2 * π))) < 0 := by
  have hneg : 0 < ∫ t in (1 : ℝ)..(9 / 8 : ℝ),
      -(‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
        log (((1 : ℕ) : ℝ) * t / (2 * π))) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ (by norm_num)
    · refine (ContinuousOn.intervalIntegrable ?_).neg
      refine ContinuousOn.mul mellin_zero_line_continuous.norm.continuousOn ?_
      refine ContinuousOn.log (by fun_prop) ?_
      intro t ht
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have : 0 < t := by linarith [ht.1]
      positivity
    · intro t ht
      have hn : 0 < ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ :=
        norm_pos_iff.mpr (mellin_zero_ne _ (by simp))
      have hlog : log (((1 : ℕ) : ℝ) * t / (2 * π)) < 0 := by
        apply Real.log_neg
        · have : 0 < t := by linarith [ht.1]
          positivity
        · rw [Nat.cast_one, one_mul, div_lt_one (by positivity)]
          linarith [ht.2, pi_gt_three]
      nlinarith
  rw [intervalIntegral.integral_neg] at hneg
  linarith

theorem nonnegative_sum_not_le {ι : Type*} (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ¬ ((∑' i, f i) ≤ (1 / 8) * ((1 / (2 * π)) *
      (∫ t in (1 : ℝ)..(9 / 8 : ℝ),
        ‖gaussianMellin 0 ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ *
          log (((1 : ℕ) : ℝ) * t / (2 * π))))) := by
  exact not_le_of_gt (lt_of_lt_of_le
    (mul_neg_of_pos_of_neg (by norm_num)
      (mul_neg_of_pos_of_neg (by positivity) mean_integral_neg))
    (tsum_nonneg hf))

#print axioms mellin_zero_eq
#print axioms mellin_zero_ne
#print axioms mellin_zero_line_continuous
#print axioms mean_integral_neg
#print axioms nonnegative_sum_not_le

end LeanLab.HelfgottMajor.Task10521MeanWeight
