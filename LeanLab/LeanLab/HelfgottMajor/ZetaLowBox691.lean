import Mathlib

/-!
A theta kernel route to the conductor one low zero box.
Source context: Helfgott arXiv 1305.2897v4 page 56 Section 4.6 and page 38 display 4.26.
The analytic identities are Mathlib's completed zeta construction.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZetaLowBox691
open Complex Real MeasureTheory Set HurwitzZeta

/-- The theta kernel minus its constant term is nonnegative. -/
theorem evenKernel_sub_one_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ evenKernel 0 x - 1 := by
  have h := hasSum_int_evenKernel₀ 0 hx
  have hn : ∀ n : ℤ, 0 ≤ (if (n : ℝ) + 0 = 0 then 0 else
      Real.exp (-Real.pi * ((n : ℝ) + 0) ^ 2 * x)) := by
    intro n
    split_ifs <;> positivity
  simpa using h.nonneg hn

/-- The modified zeta kernel is real and nonnegative on the positive axis. -/
theorem modified_kernel_real_nonneg {x : ℝ} (hx : 0 < x) :
    ∃ r : ℝ, 0 ≤ r ∧ (hurwitzEvenFEPair 0).f_modif x = (r : ℂ) := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · have hk := evenKernel_sub_one_nonneg (one_div_pos.mpr hx)
    have heq : evenKernel 0 x - x ^ (-(1 / 2 : ℝ)) =
        (1 / x ^ (1 / 2 : ℝ)) * (evenKernel 0 (1 / x) - 1) := by
      rw [evenKernel_functional_equation 0 x, ← evenKernel_eq_cosKernel_of_zero,
        Real.rpow_neg hx.le]
      ring
    refine ⟨evenKernel 0 x - x ^ (-(1 / 2 : ℝ)), ?_, ?_⟩
    · rw [heq]
      exact mul_nonneg (by positivity) hk
    · simp [WeakFEPair.f_modif, hurwitzEvenFEPair, hx, h, not_lt.mpr h.le,
        Function.comp_def, smul_eq_mul]
  · exact ⟨0, le_rfl, by simp [WeakFEPair.f_modif]⟩
  · refine ⟨evenKernel 0 x - 1, evenKernel_sub_one_nonneg (by linarith), ?_⟩
    simp [WeakFEPair.f_modif, hurwitzEvenFEPair, h, not_lt.mpr h.le, Function.comp_def]

/-- The norm of the entire completed zeta remainder in the strip is bounded by its
 two real endpoint integrals. -/
theorem completed_remainder_bound {s : ℂ} (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖completedRiemannZeta₀ s‖ ≤ 2 * (completedRiemannZeta₀ 1).re := by
  let P := hurwitzEvenFEPair 0
  let F : ℂ → ℝ → ℂ := fun u x => (x : ℂ) ^ (u - 1) * P.f_modif x
  have hI (u : ℂ) : IntegrableOn (F u) (Ioi 0) := by
    have h := ((hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin u).1
    simpa only [MellinConvergent, WeakFEPair.toStrongFEPair, smul_eq_mul] using h
  have hreal (u : ℝ) {x : ℝ} (hx : 0 < x) :
      ‖F (u : ℂ) x‖ = (F (u : ℂ) x).re := by
    obtain ⟨r, hr, hxr⟩ := modified_kernel_real_nonneg hx
    have he : F (u : ℂ) x = ((x ^ (u - 1) * r : ℝ) : ℂ) := by
      simp only [F, P, hxr]
      rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul]
    rw [he, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hr)]
  have hend (u : ℝ) : (∫ x in Ioi (0 : ℝ), ‖F (u : ℂ) x‖) = (P.Λ₀ (u : ℂ)).re := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), (F (u : ℂ) x).re := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hreal u hx
      _ = _ := by
        simpa only [RCLike.re_eq_complex_re, WeakFEPair.Λ₀, mellin, smul_eq_mul, F]
          using (integral_re (hI (u : ℂ)))
  have hpoint {x : ℝ} (hx : 0 < x) :
      ‖F (s / 2) x‖ ≤ ‖F 0 x‖ + ‖F (1 / 2) x‖ := by
    obtain ⟨r, hr, hxr⟩ := modified_kernel_real_nonneg hx
    simp only [F, P, hxr, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp only [sub_re, zero_re, one_re, Complex.div_ofNat_re, Complex.zero_re]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hr
    by_cases hx1 : x ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge hx hx1
        (show (-1 : ℝ) ≤ s.re / 2 - 1 by linarith)
      simpa using h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx.le (1 / 2 - 1)))
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1)
        (show s.re / 2 - 1 ≤ (1 / 2 : ℝ) - 1 by linarith)
      simpa using h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hx.le (-1)))
  have hM : ‖P.Λ₀ (s / 2)‖ ≤ (P.Λ₀ 0).re + (P.Λ₀ (1 / 2)).re := by
    calc
      _ ≤ ∫ x in Ioi (0 : ℝ), ‖F (s / 2) x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ioi (0 : ℝ), (‖F 0 x‖ + ‖F (1 / 2) x‖) := by
        apply integral_mono_ae (hI (s / 2)).norm ((hI 0).norm.add (hI (1 / 2)).norm)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hpoint hx
      _ = _ := by
        rw [integral_add (hI 0).norm (hI (1 / 2)).norm]
        simpa using congrArg₂ (fun a b : ℝ => a + b) (hend 0) (hend (1 / 2))
  have hsym : P.Λ₀ 0 = P.Λ₀ (1 / 2) := by
    have h := completedRiemannZeta₀_one_sub 0
    change P.Λ₀ ((1 - 0) / 2) / 2 = P.Λ₀ (0 / 2) / 2 at h
    norm_num only [sub_zero, zero_div] at h
    linear_combination -2 * h
  rw [hsym] at hM
  change ‖P.Λ₀ (s / 2) / 2‖ ≤ 2 * (P.Λ₀ ((1 : ℂ) / 2) / 2).re
  rw [norm_div]
  norm_num only [Complex.norm_ofNat, Complex.div_ofNat_re]
  linarith

/-- The real endpoint of the modified completed zeta function is below one quarter. -/
theorem remainder_endpoint_lt_quarter : (completedRiemannZeta₀ 1).re < 1 / 4 := by
  have hlog : (7 / 3 : ℝ) < Real.log (4 * Real.pi) := by
    have h12 : Real.log (12 : ℝ) = 2 * Real.log 2 + Real.log 3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow] <;> norm_num
    have hmono : Real.log (12 : ℝ) ≤ Real.log (4 * Real.pi) :=
      Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
    rw [h12] at hmono
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  rw [completedRiemannZeta₀_one]
  have he : Complex.log (4 * (Real.pi : ℂ)) = (Real.log (4 * Real.pi) : ℂ) := by
    rw [show (4 : ℂ) * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity)]
  rw [he]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.sub_re,
    Complex.ofReal_re, Complex.one_re]
  linarith [Real.eulerMascheroniConstant_lt_two_thirds]

/-- Zeta has no zero in the open critical strip at absolute height at most one. -/
theorem zeta_low_strip_ne_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (him : |s.im| ≤ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hsne : s ≠ 0 := by intro h; simp [h] at hs0
  have hsone : s ≠ 1 := by intro h; simp [h] at hs1
  have hsub : 1 - s ≠ 0 := sub_ne_zero.mpr hsone.symm
  have hzcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hsne, div_eq_zero_iff] at hz
    exact hz.resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hs0)
  have hrem : completedRiemannZeta₀ s = 1 / s + 1 / (1 - s) := by
    have h := completedRiemannZeta_eq s
    rw [hzcomp] at h
    linear_combination -h
  have he : s * (1 - s) * completedRiemannZeta₀ s = 1 := by
    rw [hrem]
    field_simp [hsne, hsub] <;> ring
  have ht : s.im ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg s.im) him 2
    simpa only [sq_abs, one_pow] using h
  have hsq : ‖s‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1.le)]
  have hsq' : ‖1 - s‖ ^ 2 ≤ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr hs1.le)]
  have hp : ‖s‖ * ‖1 - s‖ ≤ 2 := by
    nlinarith [sq_nonneg (‖s‖ - ‖1 - s‖)]
  have hb := completed_remainder_bound hs0.le hs1.le
  have hsmall : ‖completedRiemannZeta₀ s‖ < 1 / 2 := by
    linarith [remainder_endpoint_lt_quarter]
  have hlt : ‖s‖ * ‖1 - s‖ * ‖completedRiemannZeta₀ s‖ < 1 :=
    (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_lt (by linarith)
  have hn := congrArg norm he
  simp only [norm_mul, norm_one] at hn
  linarith

end LeanLab.HelfgottMajor.ZetaLowBox691
