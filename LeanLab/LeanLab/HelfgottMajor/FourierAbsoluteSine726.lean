import LeanLab.HelfgottMajor.FourierCoefficients726
/-!
Absolute sine Fourier reconstruction for Pomerance page 4 Lemma 3.
Source https://math.dartmouth.edu/~carlp/pvrev.pdf, DOI 10.1515/integ.2011.039.
This supplies the Fourier identity used for P0014 page 36 display 4.20.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 400000
namespace LeanLab.HelfgottMajor.FourierAbsoluteSine726
open Real MeasureTheory
open LeanLab.HelfgottMajor.FourierCoefficients726

/-- The absolutely convergent Fourier series of absolute sine.
Pomerance page 4 Lemma 3, the displayed series before its proof. -/
theorem abs_sin_fourier (t : ℝ) :
    HasSum (fun k : ℕ => 4 / π * (cos (2 * ((k : ℝ) + 1) * t) /
      (4 * ((k : ℝ) + 1) ^ 2 - 1))) (2 / π - |sin t|) := by
  let : Fact (0 < (π : ℝ)) := ⟨Real.pi_pos⟩
  have hp : Function.Periodic (fun x : ℝ => ((|sin x| : ℝ) : ℂ)) π := by
    intro x
    dsimp only
    rw [Real.sin_add_pi, abs_neg]
  let f : C(AddCircle π, ℂ) := ⟨hp.lift, continuous_quot_lift _ (by fun_prop)⟩
  have hfx (x : ℝ) : f (x : AddCircle π) = ((|sin x| : ℝ) : ℂ) := hp.lift_coe x
  have hc (n : ℤ) : fourierCoeff f n = -2 / ((π : ℂ) * (4 * (n : ℂ) ^ 2 - 1)) := by
    rw [← sin_fourier_coefficient n, fourierCoeff_eq_intervalIntegral _ _ 0,
      fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero]
    congr 1
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    dsimp only
    rw [hfx, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    simp only [fourier_coe_apply, sub_zero]
  have hs : Summable (fourierCoeff f) := by
    have hb : Summable (fun k : ℕ => (((k : ℝ) + 1) ^ 2)⁻¹) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ)))
    have hnrm (k : ℕ) : ‖fourierCoeff f (k : ℤ)‖ =
        2 / (π * |4 * (k : ℝ) ^ 2 - 1|) := by
      rw [hc]
      have he : -2 / ((π : ℂ) * (4 * ((k : ℤ) : ℂ) ^ 2 - 1)) =
          ((-2 / (π * (4 * (k : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
        abs_of_pos Real.pi_pos]
      norm_num
    have hnat : Summable (fun k : ℕ => fourierCoeff f (k : ℤ)) := by
      apply (hb.mul_left (4 / π)).of_norm_bounded
      intro k
      rw [hnrm]
      have hd : ((k : ℝ) + 1) ^ 2 ≤ 2 * |4 * (k : ℝ) ^ 2 - 1| := by
        by_cases hk : k = 0
        · subst k; norm_num
        · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
          have hnn : 0 ≤ 4 * (k : ℝ) ^ 2 - 1 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
          rw [abs_of_nonneg hnn]
          nlinarith [sq_nonneg ((k : ℝ) - 1)]
      have hdp : 0 < |4 * (k : ℝ) ^ 2 - 1| := by
        nlinarith [show (0 : ℝ) < ((k : ℝ) + 1) ^ 2 by positivity]
      have hbound : 2 / (π * |4 * (k : ℝ) ^ 2 - 1|) ≤
          4 / (π * ((k : ℝ) + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 2 * π)]
      calc
        _ ≤ _ := hbound
        _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
    apply summable_int_iff_summable_nat_and_neg.mpr
    refine ⟨hnat, ?_⟩
    simpa only [hc, Int.cast_neg, neg_sq] using hnat
  let F : ℤ → ℂ := fun m => fourierCoeff f m * fourier m (t : AddCircle π)
  have hsum : HasSum F (f (t : AddCircle π)) := by
    simpa only [F, smul_eq_mul] using has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle π)
  have hnatparts := summable_int_iff_summable_nat_and_neg.mp hsum.summable
  have hpos : Summable (fun k : ℕ => F ((k : ℤ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hnatparts.1
  have hneg : Summable (fun k : ℕ => F (-((k : ℤ) + 1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hnatparts.2
  let A := ∑' k : ℕ, F ((k : ℤ) + 1)
  let B := ∑' k : ℕ, F (-((k : ℤ) + 1))
  have ht : HasSum F (A + F 0 + B) :=
    hpos.hasSum.of_add_one_of_neg_add_one hneg.hasSum
  have heq := ht.unique hsum
  have heqp : A + B = f (t : AddCircle π) - F 0 := by
    linear_combination heq
  have hpairs : HasSum (fun k : ℕ => F ((k : ℤ) + 1) + F (-((k : ℤ) + 1))) (A + B) :=
    hpos.hasSum.add hneg.hasSum
  rw [heqp] at hpairs
  have hr := Complex.reCLM.hasSum hpairs.neg
  have hz : F 0 = ((2 / π : ℝ) : ℂ) := by
    norm_num [F, hc]
  have hval : (-(f (t : AddCircle π) - F 0)).re = 2 / π - |sin t| := by
    rw [hfx, hz]
    simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re]
    ring
  change HasSum (fun k : ℕ => (-(F ((k : ℤ) + 1) + F (-((k : ℤ) + 1)))).re)
    (-(f (t : AddCircle π) - F 0)).re at hr
  rw [hval] at hr
  have hreal (m : ℤ) : (F m).re =
      (-2 / (π * (4 * (m : ℝ) ^ 2 - 1))) * cos (2 * (m : ℝ) * t) := by
    have he : fourierCoeff f m = ((-2 / (π * (4 * (m : ℝ) ^ 2 - 1)) : ℝ) : ℂ) := by
      rw [hc]
      push_cast
      rfl
    have hephase : 2 * (π : ℂ) * Complex.I * m * t / (π : ℂ) =
        (((2 * (m : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    dsimp only [F]
    rw [he, fourier_coe_apply, hephase]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, one_mul,
      add_zero, Real.exp_zero]
  convert hr using 1
  funext k
  simp only [Complex.neg_re, Complex.add_re, hreal, Int.cast_neg, Int.cast_add,
    Int.cast_natCast, Int.cast_one, neg_sq, neg_mul, mul_neg, cos_neg]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end LeanLab.HelfgottMajor.FourierAbsoluteSine726
