/-
P0093 page 157 equation 4.4 and page 158 through equation 4.7.
The absolute kernel obstruction holds uniformly across the outer radii.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp452a
import LeanLab.Linnik1951.Decomp452b
import LeanLab.Linnik1951.Repair493KernelData

namespace LeanLab.Linnik1951

open Filter MeasureTheory
open scoped Topology

/-- The positive Mellin frequencies up to `N / R` give a lower bound of order
`sqrt R` for the absolute kernel on the upper half of the outer arc. -/
theorem mellin_kernel_lower_scaled775 :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 9 ≤ N → ∀ (R α t : ℝ), 1 ≤ R →
      R ≤ N → α ∈ Set.Icc (1 / (2 * R)) (1 / R) →
      t ∈ Set.Icc 1 ((N : ℝ) / R) →
      c * Real.sqrt R ≤ ‖mellinKernel442 N α t‖ := by
  let c : ℝ := Real.pi / (3 * Real.sqrt (2 * Real.pi))
  refine ⟨c / 9 * Real.exp (-1), by dsimp [c]; positivity, ?_⟩
  intro N hN R α t hR hRN hα ht
  have hRp : 0 < R := by linarith
  have hNp : (0 : ℝ) < N := hRp.trans_le hRN
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 2 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hNp).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
  have hσlo : 1 / 2 ≤ 1 / 2 + 1 / Real.log (N : ℝ) :=
    le_add_of_nonneg_right (one_div_nonneg.mpr (by linarith))
  have hσhi : 1 / 2 + 1 / Real.log (N : ℝ) ≤ 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hlog
    linarith
  let s := mellinLine1622 N t
  let z : ℂ := ((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I
  have hsre : s.re = 1 / 2 + 1 / Real.log N := by
    simp only [s, mellinLine1622, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hsim : s.im = t := by
    simp only [s, mellinLine1622, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
  have hslo : 1 / 2 ≤ s.re := by rw [hsre]; exact hσlo
  have hshi : s.re ≤ 1 := by rw [hsre]; exact hσhi
  have hzre : z.re = 1 / (N : ℝ) := by simp [z]
  have hzim : z.im = 2 * Real.pi * α := by simp [z]
  have hre : 0 < z.re := by rw [hzre]; positivity
  have himlo : 1 / R ≤ z.im := by
    rw [hzim]
    calc
      1 / R ≤ Real.pi / R := div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hRp.le
      _ = (2 * Real.pi) * (1 / (2 * R)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hα.1 (by positivity)
  have him : 0 < z.im := (by positivity : 0 < 1 / R).trans_le himlo
  have hz : z ≠ 0 := by
    intro hz0
    simp [hz0] at hre
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm : ‖z‖ ≤ 9 / R := by
    have hzbound := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hre, abs_of_pos him, hzre, hzim] at hzbound
    have hRe := one_div_le_one_div_of_le hRp hRN
    have hIm := mul_le_mul_of_nonneg_left hα.2
      (by positivity : 0 ≤ 2 * Real.pi)
    calc
      ‖z‖ ≤ (1 + 2 * Real.pi) / R := by
        rw [add_div, div_eq_mul_one_div (2 * Real.pi)]
        linarith
      _ ≤ 9 / R := div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hRp.le
  have hpow : Real.sqrt R / 9 ≤ ‖z‖ ^ (-s.re) := by
    have h9 : (1 : ℝ) / 9 ≤ (9 : ℝ) ^ (-s.re) := by
      simpa only [Real.rpow_neg_one, one_div] using
        (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9)
          (show (-1 : ℝ) ≤ -s.re by linarith))
    have hRs : Real.sqrt R ≤ R ^ s.re := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hR hslo
    calc
      Real.sqrt R / 9 = 1 / 9 * Real.sqrt R := by ring
      _ ≤ (9 : ℝ) ^ (-s.re) * R ^ s.re :=
        mul_le_mul h9 hRs (Real.sqrt_nonneg _) (by positivity)
      _ = ((9 : ℝ) / R) ^ (-s.re) := by
        rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 9) hRp.le,
          Real.rpow_neg hRp.le, div_inv_eq_mul]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hzn hnorm (by linarith)
  have hgap : (Real.pi / 2 - z.arg) * t ≤ 1 := by
    have hangle := angular_gap_le_ratio452 z hre him
    have hang : Real.pi / 2 - z.arg ≤ R / (N : ℝ) := by
      apply hangle.trans
      rw [hzre, div_le_iff₀ him]
      calc
        1 / (N : ℝ) = (R / (N : ℝ)) * (1 / R) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left himlo (by positivity)
    calc
      (Real.pi / 2 - z.arg) * t ≤ (R / (N : ℝ)) * t :=
        mul_le_mul_of_nonneg_right hang (zero_le_one.trans ht.1)
      _ ≤ (R / (N : ℝ)) * ((N : ℝ) / R) :=
        mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 1 := by field_simp
  have hg : c * Real.exp (-(Real.pi * t / 2)) ≤ ‖Complex.Gamma s‖ := by
    simpa only [c, hsim] using gamma_lower452 s hslo hshi (by simpa only [hsim] using ht.1)
  have hexp : Real.exp (-1) ≤ Real.exp ((z.arg - Real.pi / 2) * t) :=
    Real.exp_le_exp.mpr (by linarith only [hgap])
  change c / 9 * Real.exp (-1) * Real.sqrt R ≤ ‖z ^ (-s) * Complex.Gamma s‖
  rw [norm_mul, Complex.norm_cpow_of_ne_zero hz, Complex.neg_re, Complex.neg_im, hsim,
    mul_neg, Real.exp_neg (z.arg * t), div_inv_eq_mul]
  calc
    _ = (Real.sqrt R / 9 * c) * Real.exp (-1) := by ring
    _ ≤ (Real.sqrt R / 9 * c) * Real.exp ((z.arg - Real.pi / 2) * t) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt R / 9 * Real.exp (z.arg * t)) *
        (c * Real.exp (-(Real.pi * t / 2))) := by
      rw [show (z.arg - Real.pi / 2) * t = z.arg * t + -(Real.pi * t / 2) by ring,
        Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) hg
      (by positivity) (by positivity)

/-- The squared absolute mass is at least a constant times
`(N / R - 1) ^ 2 * log N ^ 6` when the outer interval contains the upper half. -/
theorem outer_mass_square_lower_scaled775 :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 9 ≤ N → ∀ (R : ℝ), 1 ≤ R →
      8 * R ≤ N →
      c * ((N : ℝ) / R - 1) ^ 2 * Real.log N ^ 6 ≤
        ∫ α in (4 / (N : ℝ))..(1 / R),
          (∫ t : ℝ, ‖mellinKernel442 N α t‖ *
            Real.log ((N : ℝ) * (|t| + 2)) ^ 3) ^ 2 := by
  obtain ⟨c, hc, hkernel⟩ := mellin_kernel_lower_scaled775
  refine ⟨c ^ 2 / 2, by positivity, ?_⟩
  intro N hN R hR hNR
  have hRp : 0 < R := by linarith
  have hRN : R ≤ (N : ℝ) := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL := Real.log_nonneg hN1
  have hV : 1 ≤ (N : ℝ) / R := (one_le_div hRp).mpr hRN
  have ha : 4 / (N : ℝ) ≤ 1 / (2 * R) := by
    rw [div_le_div_iff₀ hNp (by positivity : 0 < 2 * R)]
    linarith
  have hab : 1 / (2 * R) ≤ 1 / R :=
    one_div_le_one_div_of_le hRp (by linarith)
  let f : ℝ → ℝ → ℝ := fun α t => ‖mellinKernel442 N α t‖ *
    Real.log ((N : ℝ) * (|t| + 2)) ^ 3
  let k : ℝ := c * Real.sqrt R * ((N : ℝ) / R - 1) * Real.log N ^ 3
  have hk : 0 ≤ k := by
    dsimp only [k]
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hV))
      (pow_nonneg hL 3)
  have hf (α t : ℝ) : 0 ≤ f α t := by
    refine mul_nonneg (norm_nonneg _) (pow_nonneg (Real.log_nonneg ?_) 3)
    exact one_le_mul_of_one_le_of_one_le hN1 (by linarith [abs_nonneg t])
  have hmass (α : ℝ) (hα : α ∈ Set.Icc (1 / (2 * R)) (1 / R)) :
      k ≤ ∫ t, f α t := by
    have hfi : Integrable (f α) :=
      outer_kernel_integrable442 N (by omega) R hR α ⟨ha.trans hα.1, hα.2⟩
    calc
      k = ∫ _t in (1 : ℝ)..((N : ℝ) / R), c * Real.sqrt R * Real.log N ^ 3 := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, k]
        ring
      _ ≤ ∫ t in (1 : ℝ)..((N : ℝ) / R), f α t := by
        refine intervalIntegral.integral_mono_on hV intervalIntegrable_const hfi.intervalIntegrable
          (fun t ht => ?_)
        have hlog : Real.log N ≤ Real.log ((N : ℝ) * (|t| + 2)) :=
          Real.log_le_log hNp (le_mul_of_one_le_right hNp.le (by linarith [abs_nonneg t]))
        exact mul_le_mul (hkernel N hN R α t hR hRN hα ht)
          (pow_le_pow_left₀ hL hlog 3) (pow_nonneg hL 3) (norm_nonneg _)
      _ ≤ ∫ t, f α t := by
        rw [intervalIntegral.integral_of_le hV]
        exact setIntegral_le_integral hfi (ae_of_all _ (hf α))
  have hb : 1 / R ≤ 1 := (div_le_one hRp).mpr hR
  have hI₁ : IntervalIntegrable (fun α => (∫ t, f α t) ^ 2) volume (4 / (N : ℝ)) 1 := by
    simpa only [div_one, f, mellinKernel442] using outer_kernel_mass_integrable442 N (by omega) 1 le_rfl
      (Real.one_le_rpow hN1 (by norm_num))
  have hI : IntervalIntegrable (fun α => (∫ t, f α t) ^ 2) volume (4 / (N : ℝ)) (1 / R) :=
    hI₁.mono_set (by
      rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le (ha.trans (hab.trans hb))]
      exact Set.Icc_subset_Icc le_rfl hb)
  change c ^ 2 / 2 * ((N : ℝ) / R - 1) ^ 2 * Real.log N ^ 6 ≤
    ∫ α in (4 / (N : ℝ))..(1 / R), (∫ t, f α t) ^ 2
  calc
    _ = ∫ _α in (1 / (2 * R))..(1 / R), k ^ 2 := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, k, mul_pow, Real.sq_sqrt hRp.le]
      field_simp
      norm_num
    _ ≤ ∫ α in (1 / (2 * R))..(1 / R), (∫ t, f α t) ^ 2 :=
      intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hI.mono_set (by
          rw [Set.uIcc_of_le hab, Set.uIcc_of_le (ha.trans hab)]
          exact Set.Icc_subset_Icc ha le_rfl))
        (fun α hα => pow_le_pow_left₀ hk (hmass α hα) 2)
    _ ≤ _ := intervalIntegral.integral_mono_interval ha hab le_rfl
      (ae_of_all _ fun α => sq_nonneg _) hI

/-- The proposed absolute mass upper bound fails for each radius up to the square root of N
once `N` is sufficiently large relative to its constant. -/
theorem outer_mass_bound_fails_uniformly775 (C : ℝ) (hC : 0 < C) :
    ∃ N0 : ℕ, ∀ (N : ℕ), N0 < N → ∀ (R : ℝ), 1 ≤ R →
      R ≤ Real.sqrt (N : ℝ) →
      C * Real.log N ^ 6 * differenceKernel376 ((N : ℝ) / R * Real.log N ^ 3) +
        C * Real.log N ^ 7 * sumKernel376 ((N : ℝ) / R * Real.log N ^ 3) + C <
        ∫ α in (4 / (N : ℝ))..(1 / R),
          (∫ t : ℝ, ‖mellinKernel442 N α t‖ *
            Real.log ((N : ℝ) * (|t| + 2)) ^ 3) ^ 2 := by
  obtain ⟨c, hc, hmass⟩ := outer_mass_square_lower_scaled775
  have heps : 0 < c / (1000 * C) := by positivity
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (4 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).def heps
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hgrowth)
  refine ⟨max 64 N1, ?_⟩
  intro N hN R hR hRroot
  have hN64 : (64 : ℝ) ≤ N := by exact_mod_cast (show 64 ≤ N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hRp : 0 < R := by linarith
  have hL : 1 ≤ Real.log N :=
    (Real.le_log_iff_exp_le hNp).mpr (Real.exp_one_lt_three.le.trans (by linarith))
  have hsqrt8 : 8 ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have hsqsqrt : (Real.sqrt (N : ℝ)) ^ 2 = N := Real.sq_sqrt hNp.le
  have h8R : 8 * R ≤ (N : ℝ) := by
    calc
      8 * R ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul hsqrt8 hRroot hRp.le (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, hsqsqrt]
  let V : ℝ := (N : ℝ) / R
  have hV8 : 8 ≤ V := (le_div_iff₀ hRp).mpr h8R
  have hVN : V ≤ (N : ℝ) := div_le_self hNp.le hR
  have hVroot : Real.sqrt (N : ℝ) ≤ V := by
    apply (le_div_iff₀ hRp).mpr
    calc
      Real.sqrt (N : ℝ) * R ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_le_mul_of_nonneg_left hRroot (Real.sqrt_nonneg _)
      _ = _ := by rw [← pow_two, hsqsqrt]
  have hg := hN1 N (by omega)
  simp only [← Real.sqrt_eq_rpow, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ Real.log (N : ℝ) ^ (4 : ℝ))] at hg
  norm_cast at hg
  have hsmall : Real.log N ^ 4 ≤ (c / (1000 * C)) * V :=
    hg.trans (mul_le_mul_of_nonneg_left hVroot heps.le)
  let T : ℝ := V * Real.log N ^ 3
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL)
  have hw : Real.log (2 * T + 1) ≤ 5 * Real.log N :=
    frequency_window_log376 N V (by linarith) (by linarith) hVN
  have hdiff : C * Real.log N ^ 6 * differenceKernel376 T ≤ 40 * C * V * Real.log N ^ 10 := by
    calc
      _ ≤ C * Real.log N ^ 6 * (8 * T * (5 * Real.log N)) :=
        mul_le_mul_of_nonneg_left
          ((difference_kernel_le376 T hT).trans
            (mul_le_mul_of_nonneg_left hw (by linarith))) (by positivity)
      _ = _ := by dsimp only [T]; ring
  have hsum : C * Real.log N ^ 7 * sumKernel376 T ≤ 16 * C * V * Real.log N ^ 10 := by
    calc
      _ ≤ C * Real.log N ^ 7 * (16 * T) :=
        mul_le_mul_of_nonneg_left (sum_kernel_le376 T hT) (by positivity)
      _ = _ := by dsimp only [T]; ring
  have hconst : C ≤ C * V * Real.log N ^ 10 := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right hC.le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hL))
  have hbig : 0 < c * V ^ 2 * Real.log N ^ 6 := by
    have hVpos : 0 < V := by linarith
    have hLpos : 0 < Real.log N := by linarith
    positivity
  change C * Real.log N ^ 6 * differenceKernel376 T +
    C * Real.log N ^ 7 * sumKernel376 T + C < _
  calc
    _ ≤ 57 * C * V * Real.log N ^ 10 := by linarith
    _ = (57 * C * V * Real.log N ^ 6) * Real.log N ^ 4 := by ring
    _ ≤ (57 * C * V * Real.log N ^ 6) * ((c / (1000 * C)) * V) :=
      mul_le_mul_of_nonneg_left hsmall (by
        have hV0 : 0 ≤ V := by linarith
        positivity)
    _ = (57 / 1000 : ℝ) * (c * V ^ 2 * Real.log N ^ 6) := by
      field_simp
    _ < (1 / 4 : ℝ) * (c * V ^ 2 * Real.log N ^ 6) :=
      mul_lt_mul_of_pos_right (by norm_num) hbig
    _ = (c * Real.log N ^ 6) * (V / 2) ^ 2 := by ring
    _ ≤ (c * Real.log N ^ 6) * (V - 1) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity)
    _ = c * ((N : ℝ) / R - 1) ^ 2 * Real.log N ^ 6 := by change _ = c * (V - 1) ^ 2 * _; ring
    _ ≤ _ := hmass N (by omega) R hR h8R

end LeanLab.Linnik1951
