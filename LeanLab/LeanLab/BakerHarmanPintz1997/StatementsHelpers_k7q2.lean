import Mathlib
import LeanLab.BHP1997.Decomp132b
import LeanLab.BHP1997.EnergyLogC165
import LeanLab.DERZ1997.Kernel136

namespace LeanLab.DERZ1997.Perron136
open Complex LeanLab.DERZ1997.Decomp1529b
open Filter Topology
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval

/-- Rescale any positive abscissa to 2 by a real change of variables.
Davenport chapter 17, page 105, the truncated Perron kernel. -/
theorem perron_rescale_k7q2 {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) :
    perronI y c T = perronI (y ^ (c / 2)) 2 (T / (c / 2)) := by
  let a : ℝ := c / 2
  let z : ℝ := y ^ a
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hy a
  have hpower (u : ℝ) :
      (y : ℂ) ^ ((c : ℂ) + ((a * u : ℝ) : ℂ) * I) =
        (z : ℂ) ^ ((2 : ℂ) + u * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne')]
    rw [← Complex.ofReal_log hy.le, ← Complex.ofReal_log hz.le]
    dsimp [z]
    rw [Real.log_rpow hy]
    push_cast
    congr 1
    dsimp [a]
    push_cast
    ring
  have hden (u : ℝ) : (c : ℂ) + ((a * u : ℝ) : ℂ) * I =
      (a : ℂ) * ((2 : ℂ) + u * I) := by
    dsimp [a]
    push_cast
    ring
  have hterm (u : ℝ) : (a : ℂ) *
      ((y : ℂ) ^ ((c : ℂ) + ((a * u : ℝ) : ℂ) * I) /
        ((c : ℂ) + ((a * u : ℝ) : ℂ) * I)) =
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I) := by
    rw [hpower, hden, ← mul_div_assoc]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ha.ne')
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := -T / a) (b := T / a) f a
  have hl : a * (-T / a) = -T := by field_simp
  have hr : a * (T / a) = T := by field_simp
  rw [hl, hr] at hs
  have heq : (∫ u : ℝ in (-T / a)..(T / a),
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I)) =
      ∫ t : ℝ in (-T)..T, f t := by
    calc
      _ = ∫ u : ℝ in (-T / a)..(T / a), (a : ℂ) * f (a * u) := by
        apply intervalIntegral.integral_congr
        intro u _
        exact (hterm u).symm
      _ = (a : ℂ) * ∫ u : ℝ in (-T / a)..(T / a), f (a * u) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [← Complex.real_smul]; exact hs
  unfold perronI
  change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) =
    (1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ in (-(T / a))..(T / a),
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I)
  rw [← neg_div, heq]

theorem perron_kernel_bound_c2_k7q2 (y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) (T : ℝ) (hT : 0 < T) :
    ‖perronI y 2 T - (if 1 < y then 1 else 0)‖ ≤ y ^ 2 / (Real.pi * T * |Real.log y|) := by
  let F : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
  let H : ℝ → ℝ → ℝ → ℂ := fun a b v => ∫ σ in a..b, F ((σ : ℂ) + v * I)
  let V : ℝ → ℂ := fun a => ∫ t in (-T)..T, F ((a : ℂ) + t * I)
  have hF : ∀ s : ℂ, s ≠ 0 → AnalyticAt ℂ F s := by
    intro s hs
    exact (LeanLab.PNTPort.ExplicitPsi1.analyticAt_xpow hy s).div analyticAt_id hs
  have hn : ∀ σ v : ℝ, |v| = T → ‖F ((σ : ℂ) + v * I)‖ ≤ y ^ σ / T := by
    intro σ v hv
    dsimp [F]
    rw [norm_div, norm_cpow_eq_rpow_re_of_pos hy]
    have hd : T ≤ ‖(σ : ℂ) + v * I‖ := by
      have hh := abs_im_le_norm ((σ : ℂ) + v * I)
      simpa [hv] using hh
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le _) hT hd
  have hnear : (F - fun s : ℂ => 1 / (s - 0)) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
    have hd := (hasDerivAt_id (0 : ℂ)).const_cpow (Or.inl (ofReal_ne_zero.mpr hy.ne'))
    have hh := hd.tendsto_slope_zero
    simp only [id_eq, zero_add, cpow_zero, mul_one, one_mul, smul_eq_mul] at hh
    have he : (F - fun s : ℂ => 1 / (s - 0)) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun s => s⁻¹ * ((y : ℂ) ^ s - 1) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp [F]
      field_simp
      ring
    exact (hh.congr' he.symm).isBigO_one ℂ
  have hrectL : ∀ a : ℝ, a < 0 → RectangleIntegral' F ⟨a, -T⟩ ⟨2, T⟩ = 1 := by
    intro a ha
    apply ResidueTheoremOnRectangleWithSimplePole' (p := 0) (A := 1)
    · simp; linarith
    · simp; linarith
    · rw [rectangle_mem_nhds_iff]
      simp only [mem_reProdIm, zero_re, zero_im, uIoo_of_le (by linarith : a ≤ 2),
        uIoo_of_le (by linarith : -T ≤ T), mem_Ioo]
      exact ⟨⟨ha, by norm_num⟩, by linarith, hT⟩
    · intro s hs
      exact (hF s hs.2).differentiableAt.differentiableWithinAt
    · exact hnear
  have hrectR : ∀ b : ℝ, 2 ≤ b → RectangleIntegral' F ⟨2, -T⟩ ⟨b, T⟩ = 0 := by
    intro b hb
    have hf : HolomorphicOn F (Rectangle (⟨2, -T⟩ : ℂ) ⟨b, T⟩) := by
      intro s hs
      apply (hF s ?_).differentiableAt.differentiableWithinAt
      intro hz
      simp only [Rectangle, mem_reProdIm, uIcc_of_le (by linarith : (2 : ℝ) ≤ b)] at hs
      have hh := hs.1.1
      rw [hz] at hh
      norm_num at hh
    simp only [RectangleIntegral', hf.vanishesOnRectangle (by rfl), smul_zero]
  have hhl : ∀ a : ℝ, a ≤ 2 → 1 < y → ∀ v : ℝ, |v| = T →
      ‖H a 2 v‖ ≤ y ^ 2 / (T * Real.log y) := by
    intro a ha hyy v hv
    have hdom : IntegrableOn (fun σ : ℝ => y ^ σ / T) (Iic 2) := by
      have hh := (integrableOn_exp_mul_Iic (Real.log_pos hyy) 2).div_const T
      simpa [IntegrableOn, Real.rpow_def_of_pos hy, mul_comm] using hh
    have hsub : Ioc a (2 : ℝ) ⊆ Iic 2 := fun _ h => h.2
    have hh := norm_integral_le_of_norm_le (hdom.mono_set hsub) (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with σ hσ
      exact hn σ v hv)
    have hh' := setIntegral_mono_set hdom (Filter.Eventually.of_forall (fun σ => by dsimp; positivity))
      (Filter.Eventually.of_forall hsub)
    have he : (∫ σ in Iic (2 : ℝ), y ^ σ / T) = y ^ 2 / (T * Real.log y) := by
      simp_rw [Real.rpow_def_of_pos hy]
      simp_rw [div_eq_mul_inv]
      rw [MeasureTheory.integral_mul_const]
      have he : (fun σ : ℝ => Real.exp (Real.log y * σ)) = (fun σ : ℝ => Real.exp (σ * Real.log y)) := by funext σ; rw [mul_comm]
      rw [integral_exp_mul_Iic (Real.log_pos hyy)]
      rw [← Real.rpow_def_of_pos hy, Real.rpow_two]
      ring
    have hh0 : ‖H a 2 v‖ ≤ ∫ σ in Ioc a 2, y ^ σ / T := by simpa [H, intervalIntegral.integral_of_le ha] using hh
    exact hh0.trans (hh'.trans_eq he)
  have hhr : ∀ b : ℝ, 2 ≤ b → y < 1 → ∀ v : ℝ, |v| = T →
      ‖H 2 b v‖ ≤ y ^ 2 / (T * -Real.log y) := by
    intro b hb hyy v hv
    have hl : Real.log y < 0 := Real.log_neg hy hyy
    have hdom : IntegrableOn (fun σ : ℝ => y ^ σ / T) (Ioi 2) := by
      have hh := (integrableOn_exp_mul_Ioi hl 2).div_const T
      simpa [IntegrableOn, Real.rpow_def_of_pos hy, mul_comm] using hh
    have hsub : Ioc (2 : ℝ) b ⊆ Ioi 2 := fun _ h => h.1
    have hh := norm_integral_le_of_norm_le (hdom.mono_set hsub) (by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with σ hσ
      exact hn σ v hv)
    have hh' := setIntegral_mono_set hdom (Filter.Eventually.of_forall (fun σ => by dsimp; positivity))
      (Filter.Eventually.of_forall hsub)
    have he : (∫ σ in Ioi (2 : ℝ), y ^ σ / T) = y ^ 2 / (T * -Real.log y) := by
      simp_rw [Real.rpow_def_of_pos hy]
      simp_rw [div_eq_mul_inv]
      rw [MeasureTheory.integral_mul_const]
      have he : (fun σ : ℝ => Real.exp (Real.log y * σ)) = (fun σ : ℝ => Real.exp (σ * Real.log y)) := by funext σ; rw [mul_comm]
      rw [integral_exp_mul_Ioi hl]
      rw [← Real.rpow_def_of_pos hy, Real.rpow_two]
      ring
    have hh0 : ‖H 2 b v‖ ≤ ∫ σ in Ioc 2 b, y ^ σ / T := by simpa [H, intervalIntegral.integral_of_le hb] using hh
    exact hh0.trans (hh'.trans_eq he)
  have hV : ∀ a : ℝ, 1 ≤ |a| → ‖V a‖ ≤ 2 * T * y ^ a := by
    intro a ha
    have hh : ∀ t ∈ Set.uIoc (-T) T, ‖F ((a : ℂ) + t * I)‖ ≤ y ^ a := by
      intro t _
      have hd : 1 ≤ ‖(a : ℂ) + t * I‖ := by
        have h := abs_re_le_norm ((a : ℂ) + t * I)
        have hre : ((a : ℂ) + t * I).re = a := by simp
        rw [hre] at h
        exact ha.trans h
      dsimp [F]
      rw [norm_div, norm_cpow_eq_rpow_re_of_pos hy]
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero]
      exact div_le_self (Real.rpow_nonneg hy.le _) hd
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hh
    have he : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
    rw [he] at h
    exact h.trans_eq (by ring)
  let c : ℂ := (2 * (Real.pi : ℂ) * I)⁻¹
  have hcI : c * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    dsimp [c]
    push_cast
    field_simp
  have hcn : ‖c‖ = 1 / (2 * Real.pi) := by
    simp [c, Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  have hpK : perronI y 2 T = c * I * V 2 := by
    rw [hcI]
    dsimp [perronI, V, F]
    rw [one_div]
    push_cast
    rfl
  let D : ℝ := y ^ 2 / (T * |Real.log y|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rcases lt_or_gt_of_ne hy1 with hyy | hyy
  · simp only [not_lt.mpr hyy.le, ↓reduceIte, sub_zero]
    have hl : Real.log y < 0 := Real.log_neg hy hyy
    have hhs : ∀ b : ℝ, 2 ≤ b → ∀ v : ℝ, |v| = T → ‖H 2 b v‖ ≤ D := by
      intro b hb v hv
      simpa [D, abs_of_neg hl] using hhr b hb hyy v hv
    have hbound : ∀ n : ℕ, ‖perronI y 2 T‖ ≤ (2 * T * y ^ ((n : ℝ) + 3) + 2 * D) / (2 * Real.pi) := by
      intro n
      let b : ℝ := n + 3
      have hb : 2 ≤ b := by dsimp [b]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectR b hb
      have hId : c * (H 2 b (-T) - H 2 b T + I * V b - I * V 2) = 0 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : perronI y 2 T = c * (H 2 b (-T) - H 2 b T + I * V b) := by
        rw [hpK]
        linear_combination -hId
      have hnorm : ‖H 2 b (-T) - H 2 b T + I * V b‖ ≤ ‖H 2 b (-T)‖ + ‖H 2 b T‖ + ‖V b‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (by simp))
      have hv := hV b (by rw [abs_of_nonneg (by linarith)]; linarith)
      have hh1 := hhs b hb (-T) (by rw [abs_neg, abs_of_pos hT])
      have hh2 := hhs b hb T (abs_of_pos hT)
      rw [he, norm_mul, hcn]
      calc
        _ ≤ (1 / (2 * Real.pi)) * (D + D + 2 * T * y ^ b) := by gcongr; linarith
        _ = _ := by dsimp [b]; ring
    have hp : Tendsto (fun n : ℕ => y ^ ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have he : ∀ n : ℕ, y ^ ((n : ℝ) + 3) = y ^ n * y ^ (3 : ℕ) := by
        intro n
        rw [Real.rpow_add hy, Real.rpow_natCast]
        norm_cast
      simp_rw [he]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hy.le hyy).mul_const (y ^ 3)
    have hh := ((hp.const_mul (2 * T)).add_const (2 * D)).div_const (2 * Real.pi)
    have hfinal : (0 + 2 * D) / (2 * Real.pi) = y ^ 2 / (Real.pi * T * |Real.log y|) := by
      dsimp [D]
      field_simp
      ring
    simp only [mul_zero] at hh
    rw [hfinal] at hh
    exact ge_of_tendsto' hh hbound
  · simp only [hyy, ↓reduceIte]
    have hl : 0 < Real.log y := Real.log_pos hyy
    have hhs : ∀ a : ℝ, a ≤ 2 → ∀ v : ℝ, |v| = T → ‖H a 2 v‖ ≤ D := by
      intro a ha v hv
      simpa [D, abs_of_pos hl] using hhl a ha hyy v hv
    have hbound : ∀ n : ℕ, ‖perronI y 2 T - 1‖ ≤ (2 * T * y ^ (-((n : ℝ) + 1)) + 2 * D) / (2 * Real.pi) := by
      intro n
      let a : ℝ := -((n : ℝ) + 1)
      have ha : a < 0 := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectL a ha
      have hId : c * (H a 2 (-T) - H a 2 T + I * V 2 - I * V a) = 1 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : perronI y 2 T - 1 = c * (I * V a - H a 2 (-T) + H a 2 T) := by
        rw [hpK]
        linear_combination hId
      have hnorm : ‖I * V a - H a 2 (-T) + H a 2 T‖ ≤ ‖V a‖ + ‖H a 2 (-T)‖ + ‖H a 2 T‖ := by
        exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by simp)) le_rfl)
      have hv := hV a (by rw [abs_of_neg ha]; dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith)
      have hh1 := hhs a (by linarith) (-T) (by rw [abs_neg, abs_of_pos hT])
      have hh2 := hhs a (by linarith) T (abs_of_pos hT)
      rw [he, norm_mul, hcn]
      calc
        _ ≤ (1 / (2 * Real.pi)) * (2 * T * y ^ a + D + D) := by gcongr; linarith
        _ = _ := by dsimp [a]; ring
    have hp : Tendsto (fun n : ℕ => y ^ (-((n : ℝ) + 1))) atTop (𝓝 0) := by
      have he : ∀ n : ℕ, y ^ (-((n : ℝ) + 1)) = (y⁻¹) ^ n * y⁻¹ := by
        intro n
        rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_natCast, Real.rpow_one,
          mul_inv, inv_pow]
      simp_rw [he]
      have hiy : y⁻¹ < 1 := (inv_lt_one₀ hy).mpr hyy
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hy.le) hiy).mul_const y⁻¹
    have hh := ((hp.const_mul (2 * T)).add_const (2 * D)).div_const (2 * Real.pi)
    have hfinal : (0 + 2 * D) / (2 * Real.pi) = y ^ 2 / (Real.pi * T * |Real.log y|) := by
      dsimp [D]
      field_simp
      ring
    simp only [mul_zero] at hh
    rw [hfinal] at hh
    exact ge_of_tendsto' hh hbound

/-- The classical Perron error bound, for every positive abscissa and height.
Davenport chapter 17, page 105. Reuses the proved lab estimate at abscissa 2. -/
theorem perron_remainder_bound_k7q2 {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronI y c T - (if 1 < y then 1 else 0)‖ ≤
      y ^ c / (Real.pi * T * |Real.log y|) := by
  have hscale : perronI y c T = perronI (y ^ (c / 2)) 2 (T / (c / 2)) :=
    perron_rescale_k7q2 (T := T) hy hc
  let a : ℝ := c / 2
  let z : ℝ := y ^ a
  have ha : 0 < a := by dsimp [a]; positivity
  have hz : 0 < z := Real.rpow_pos_of_pos hy a
  have hlog : Real.log z = a * Real.log y := Real.log_rpow hy a
  have hbranch : (1 < z) ↔ (1 < y) := by
    rw [Real.one_lt_rpow_iff_of_pos hy]
    simp [ha, ha.not_gt]
  have hz1 : z ≠ 1 := by
    intro h
    have hh := congrArg Real.log h
    rw [hlog, Real.log_one] at hh
    exact (mul_ne_zero ha.ne' (Real.log_ne_zero_of_pos_of_ne_one hy hy1)) hh
  have h := perron_kernel_bound_c2_k7q2 z hz hz1 (T / a) (div_pos hT ha)
  rw [hscale]
  have hpow : z ^ 2 = y ^ c := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    congr 1
    dsimp [a]
    ring
  simp only [hbranch, hpow, hlog, abs_mul, abs_of_pos ha] at h
  have hden : Real.pi * (T / a) * (a * |Real.log y|) = Real.pi * T * |Real.log y| := by
    field_simp
  rw [hden] at h
  exact h

/-- Both sides of the discontinuity occur in the permitted domain. -/
example :
    (‖perronI 2 1 1 - 1‖ ≤ (2 : ℝ) ^ (1 : ℝ) / (Real.pi * 1 * |Real.log 2|)) ∧
    (‖perronI (1 / 2) 1 1‖ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) /
      (Real.pi * 1 * |Real.log (1 / 2)|)) := by
  constructor
  · simpa only [show (1 : ℝ) < 2 by norm_num, ite_true] using
      perron_remainder_bound_k7q2 (y := 2) (c := 1) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simpa only [show ¬(1 : ℝ) < 1 / 2 by norm_num, ite_false, sub_zero] using
      perron_remainder_bound_k7q2 (y := 1 / 2) (c := 1) (T := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Davenport chapter 17, page 105: the y greater than one leaf
on the region where T log y is at least one. -/
theorem perron_gt_one_large_k7q2 {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hlarge : 1 ≤ T * Real.log y) :
    ‖perronI y c T - 1‖ ≤ y ^ c * min 1 (1 / (T * Real.log y)) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < T * Real.log y := mul_pos hT hlog
  have h := perron_remainder_bound_k7q2 (c := c) (T := T) hy0 (ne_of_gt hy) hc hT
  simp only [hy, ite_true, abs_of_pos hlog] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * Real.log y) = (y ^ c / (T * Real.log y)) / Real.pi := by ring
    _ ≤ y ^ c / (T * Real.log y) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring
/-- Davenport chapter 17, page 105: the y less than one leaf
on the region where T times the absolute log of y is at least one. -/
theorem perron_lt_one_large_k7q2 {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) (hT : 0 < T)
    (hlarge : 1 ≤ T * |Real.log y|) :
    ‖perronI y c T‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy0 (ne_of_lt hy))
  have hd : 0 < T * |Real.log y| := mul_pos hT hlog
  have h := perron_remainder_bound_k7q2 (c := c) (T := T) hy0 (ne_of_lt hy) hc hT
  simp only [not_lt_of_ge hy.le, ite_false, sub_zero] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * |Real.log y|) = (y ^ c / (T * |Real.log y|)) / Real.pi := by ring
    _ ≤ y ^ c / (T * |Real.log y|) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring
/-- The large-height majorant alone exceeds the uniform target at a small height.
This is a limitation of that bound, not a counterexample to the Perron leaves. -/
theorem tail_majorant_exceeds_uniform_k7q2 : (2 : ℝ) ^ (1 : ℝ) <
    (2 : ℝ) ^ (1 : ℝ) / (Real.pi * (1 / 100) * |Real.log 2|) := by
  rw [Real.rpow_one]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog1 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  rw [abs_of_pos hlog, lt_div_iff₀ (by positivity)]
  have hprod : Real.pi * Real.log 2 < 4 :=
    (mul_lt_mul_of_pos_left hlog1 Real.pi_pos).trans (by simpa using Real.pi_lt_four)
  nlinarith

/-- The symmetric Perron integral has norm at most y to the power c when
T times the absolute log of y is at most one. Davenport chapter 17, page 105. -/
theorem perron_norm_small_k7q2 {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * |Real.log y| ≤ 1) : ‖perronI y c T‖ ≤ y ^ c := by
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  let A : ℝ → ℝ := fun t => (c * Real.cos (t * Real.log y) + t * Real.sin (t * Real.log y)) / (c ^ 2 + t ^ 2)
  let B : ℝ → ℝ := fun t => (c * Real.sin (t * Real.log y) - t * Real.cos (t * Real.log y)) / (c ^ 2 + t ^ 2)
  have hyp : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  have hden (t : ℝ) : 0 < c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpow (t : ℝ) : (y : ℂ) ^ ((c : ℂ) + t * I) =
      ((y ^ c : ℝ) : ℂ) * ((Real.cos (t * Real.log y) : ℂ) + (Real.sin (t * Real.log y) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]
    have he : ((Real.log y : ℝ) : ℂ) * ((c : ℂ) + t * I) =
        ((Real.log y * c : ℝ) : ℂ) + ((t * Real.log y : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.rpow_def_of_pos hy]
  have hre (t : ℝ) : (f t).re = y ^ c * A t := by
    dsimp [f, A]
    rw [hpow]
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have him (t : ℝ) : (f t).im = y ^ c * B t := by
    dsimp [f, B]
    rw [hpow]
    simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have hodd (t : ℝ) : (f (-t)).im = -(f t).im := by
    rw [him, him]
    dsimp [B]
    simp only [neg_mul, Real.sin_neg, Real.cos_neg, neg_sq]
    ring
  have hi0 : (∫ t : ℝ in (-T)..T, (f t).im) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => (f t).im)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hn (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous f := by
    dsimp [f]
    apply Continuous.div ?_ (by fun_prop) hn
    simp_rw [hpow]
    fun_prop
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) (-T) T
  have hJI : (∫ t in (-T)..T, f t).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, (f t).im := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = 0 := hi0
  have hpoint (t : ℝ) : |(f t).re| ≤ y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|) := by
    rw [hre, abs_mul, abs_of_pos hyp]
    apply mul_le_mul_of_nonneg_left _ hyp.le
    dsimp [A]
    rw [abs_div, abs_of_pos (hden t), div_le_iff₀ (hden t)]
    have hcos : |c * Real.cos (t * Real.log y)| ≤ c := by
      rw [abs_mul, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hc.le).trans_eq (mul_one c)
    have hsin : |t * Real.sin (t * Real.log y)| ≤ t ^ 2 * |Real.log y| := by
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := t * Real.log y)) (abs_nonneg t)
      rw [abs_mul] at h
      nlinarith [sq_abs t]
    have htri := abs_add_le (c * Real.cos (t * Real.log y)) (t * Real.sin (t * Real.log y))
    have hcancel : c / (c ^ 2 + t ^ 2) * (c ^ 2 + t ^ 2) = c := div_mul_cancel₀ _ (hden t).ne'
    nlinarith [mul_nonneg (sq_nonneg c) (abs_nonneg (Real.log y))]
  have hquot : Continuous (fun t : ℝ => c / (c ^ 2 + t ^ 2)) :=
    continuous_const.div (by fun_prop) (fun t => (hden t).ne')
  have hg : Continuous (fun t : ℝ => y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|)) :=
    continuous_const.mul (hquot.add continuous_const)
  have hbound : |∫ t in (-T)..T, (f t).re| ≤
      ∫ t in (-T)..T, y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|) := by
    calc
      _ ≤ ∫ t in (-T)..T, |(f t).re| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := fun t => (f t).re) (by linarith : -T ≤ T)
      _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
        ((Complex.continuous_re.comp hcont).abs.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
        (fun t _ => hpoint t)
  have heval : (∫ t in (-T)..T, y ^ c * (c / (c ^ 2 + t ^ 2) + |Real.log y|)) =
      y ^ c * (2 * Real.arctan (T / c) + 2 * T * |Real.log y|) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hquot.intervalIntegrable _ _) intervalIntegrable_const,
      integral_div_sq_add_sq]
    simp only [neg_div, Real.arctan_neg, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heval] at hbound
  have hR : |∫ t in (-T)..T, (f t).re| ≤ y ^ c * (Real.pi + 2) := by
    refine hbound.trans (mul_le_mul_of_nonneg_left ?_ hyp.le)
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  have hJ : (∫ t in (-T)..T, f t) = ((∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    · simpa only [Complex.ofReal_im] using hJI
  have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  unfold perronI
  change ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, f t‖ ≤ _
  rw [hJ, hfac, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < (1 / (2 * Real.pi) : ℝ) by positivity)]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact hR.trans (mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hyp.le)


/-- The y greater than one small-height error bound.
Davenport chapter 17, page 105. The kernel is real and nonnegative in this region. -/
theorem perron_gt_one_small_k7q2 {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * Real.log y ≤ 1) : ‖perronI y c T - 1‖ ≤ y ^ c := by
  have hy0 : 0 < y := by linarith
  let f : ℝ → ℂ := fun t => (y : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
  let A : ℝ → ℝ := fun t => (c * Real.cos (t * Real.log y) + t * Real.sin (t * Real.log y)) / (c ^ 2 + t ^ 2)
  let B : ℝ → ℝ := fun t => (c * Real.sin (t * Real.log y) - t * Real.cos (t * Real.log y)) / (c ^ 2 + t ^ 2)
  have hyp : 0 < y ^ c := Real.rpow_pos_of_pos hy0 c
  have hden (t : ℝ) : 0 < c ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
  have hpow (t : ℝ) : (y : ℂ) ^ ((c : ℂ) + t * I) =
      ((y ^ c : ℝ) : ℂ) * ((Real.cos (t * Real.log y) : ℂ) + (Real.sin (t * Real.log y) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy0.ne'), ← Complex.ofReal_log hy0.le]
    have he : ((Real.log y : ℝ) : ℂ) * ((c : ℂ) + t * I) =
        ((Real.log y * c : ℝ) : ℂ) + ((t * Real.log y : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.rpow_def_of_pos hy0]
  have hre (t : ℝ) : (f t).re = y ^ c * A t := by
    dsimp [f, A]
    rw [hpow]
    simp only [Complex.div_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have him (t : ℝ) : (f t).im = y ^ c * B t := by
    dsimp [f, B]
    rw [hpow]
    simp only [Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
      sub_zero, zero_sub, pow_two]
    ring
  have hodd (t : ℝ) : (f (-t)).im = -(f t).im := by
    rw [him, him]
    dsimp [B]
    simp only [neg_mul, Real.sin_neg, Real.cos_neg, neg_sq]
    ring
  have hi0 : (∫ t : ℝ in (-T)..T, (f t).im) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => (f t).im)
    simp only [hodd, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hn (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous f := by
    dsimp [f]
    apply Continuous.div ?_ (by fun_prop) hn
    simp_rw [hpow]
    fun_prop
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) (-T) T
  have hJI : (∫ t in (-T)..T, f t).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, (f t).im := (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = 0 := hi0
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hnonneg : 0 ≤ ∫ t in (-T)..T, (f t).re := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro t ht
    have hat : |t| ≤ T := abs_le.mpr ht
    have hphase : |t * Real.log y| ≤ 1 := by
      rw [abs_mul, abs_of_pos hlog]
      exact (mul_le_mul_of_nonneg_right hat hlog.le).trans hsmall
    have hcos : 0 ≤ Real.cos (t * Real.log y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hphase).1, Real.pi_gt_three],
        by linarith [(abs_le.mp hphase).2, Real.pi_gt_three]⟩
    have hsin : 0 ≤ t * Real.sin (t * Real.log y) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · exact mul_nonneg ht0 (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg ht0 hlog.le) (by linarith [(abs_le.mp hphase).2, Real.pi_gt_three]))
      · exact mul_nonneg_of_nonpos_of_nonpos ht0.le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (mul_nonpos_of_nonpos_of_nonneg ht0.le hlog.le)
            (by linarith [(abs_le.mp hphase).1, Real.pi_gt_three]))
    rw [hre]
    apply mul_nonneg hyp.le
    dsimp [A]
    exact div_nonneg (add_nonneg (mul_nonneg hc.le hcos) hsin) (hden t).le
  have hJ : (∫ t in (-T)..T, f t) = ((∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (Complex.reCLM.intervalIntegral_comp_comm hint).symm
    · simpa only [Complex.ofReal_im] using hJI
  have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  have hval : perronI y c T = (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    unfold perronI
    change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) = _
    rw [hJ, hfac, Complex.ofReal_mul]
  let R : ℝ := (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) hnonneg
  have hnorm := perron_norm_small_k7q2 hy0 hc hT (by simpa only [abs_of_pos hlog] using hsmall)
  have hR : R ≤ y ^ c := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at hnorm
    exact hnorm
  have hy1 : 1 ≤ y ^ c := Real.one_le_rpow hy.le hc.le
  have hdiff : perronI y c T - 1 = ((R - 1 : ℝ) : ℂ) := by
    rw [hval]
    dsimp [R]
    push_cast
    rfl
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- The positive coefficients for termwise integration are summable for c greater than one.
Davenport chapter 17, page 105. Mathlib supplies absolute convergence of the von Mangoldt series. -/
theorem perron_coeff_summable_k7q2 {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n * (x / n) ^ c) := by
  have hf := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc)
  rw [LSeriesSummable, ← summable_norm_iff] at hf
  have hg := hf.mul_left (x ^ c)
  convert hg using 1
  funext n
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp only [Nat.ne_of_gt hn, ite_false, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.ofReal_re, Real.div_rpow hx.le (Nat.cast_nonneg n)]
    ring

end LeanLab.DERZ1997.Perron136

namespace LeanLab.BakerHarmanPintz1997
open Real Filter Topology ArithmeticFunction

attribute [local instance] Classical.propDecidable

theorem linear_le_geometric_k7q2 (a : ℝ) (ha : 1 < a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k : ℕ, (k : ℝ) + 1 ≤ C * a ^ k := by
  let C : ℝ := max 1 ((a - 1)⁻¹)
  have hC : 1 ≤ C := le_max_left _ _
  have hCd : 1 ≤ C * (a - 1) := by
    have hh := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((a - 1)⁻¹))
      (show 0 ≤ a - 1 by linarith)
    rw [inv_mul_cancel₀ (show a - 1 ≠ 0 by linarith)] at hh
    exact hh
  refine ⟨C, hC, fun k => ?_⟩
  have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ a by linarith) k
  have hk := mul_le_mul_of_nonneg_left hCd (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  calc
    (k : ℝ) + 1 ≤ C + (k : ℝ) * (C * (a - 1)) := by linarith
    _ = C * (1 + (k : ℝ) * (a - 1)) := by ring
    _ ≤ C * a ^ k := mul_le_mul_of_nonneg_left hb (by linarith)

theorem divisors_card_le_rpow_k7q2 (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K * (n : ℝ) ^ ε := by
  obtain ⟨C, hC, hCk⟩ := linear_le_geometric_k7q2 ((2 : ℝ) ^ ε)
    (Real.one_lt_rpow (by norm_num) hε)
  obtain ⟨P, hP⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  refine ⟨C ^ (P + 1), by positivity, fun n hn => ?_⟩
  let S := n.primeFactors
  let B := S.filter (fun p => p ≤ P)
  have hpoint : ∀ p ∈ S, (n.factorization p : ℝ) + 1 ≤
      (if p ≤ P then C else 1) * (p : ℝ) ^ (ε * (n.factorization p : ℝ)) := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    by_cases hsmall : p ≤ P
    · rw [ite_eq_left hsmall]
      have h2p := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 2) hp2 hε.le
      exact (hCk (n.factorization p)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2p _) (by linarith))
    · rw [ite_eq_right hsmall, one_mul]
      have ht : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have hbase : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) :=
          hP.trans (by exact_mod_cast (by omega : P ≤ p))
        have hh := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 / ε)) hbase hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at hh
        exact hh
      have hb : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
          one_add_mul_sub_le_pow (a := (2 : ℝ)) (by norm_num) (n.factorization p)
      exact hb.trans (pow_le_pow_left₀ (by norm_num) ht _)
  have htau : (n.divisors.card : ℝ) = ∏ p ∈ S, ((n.factorization p : ℝ) + 1) := by
    rw [Nat.card_divisors hn, Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_one]
    rfl
  have hprod := Finset.prod_le_prod₀
    (fun p (_hp : p ∈ S) => show 0 ≤ (n.factorization p : ℝ) + 1 by positivity) hpoint
  rw [Finset.prod_mul_distrib] at hprod
  have hB : (∏ p ∈ S, if p ≤ P then C else 1) = C ^ B.card := by
    rw [← Finset.prod_filter]
    simp [B]
  have hBc : B.card ≤ P + 1 := by
    calc
      B.card ≤ (Finset.range (P + 1)).card := by
        apply Finset.card_le_card
        intro p hp
        have hh := (Finset.mem_filter.mp hp).2
        exact Finset.mem_range.mpr (by omega)
      _ = P + 1 := Finset.card_range _
  have hCP : C ^ B.card ≤ C ^ (P + 1) := pow_le_pow_right₀ hC hBc
  have hrec : (∏ p ∈ S, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have hpow : (∏ p ∈ S, (p : ℝ) ^ (ε * (n.factorization p : ℝ))) = (n : ℝ) ^ ε := by
    have hterm : ∀ p : ℕ, (p : ℝ) ^ (ε * (n.factorization p : ℝ)) =
        ((p : ℝ) ^ n.factorization p) ^ ε := by
      intro p
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      congr 1
      ring
    simp_rw [hterm]
    rw [Real.finsetProd_rpow S (fun p => (p : ℝ) ^ n.factorization p)
      (fun _ _ => by positivity) ε, hrec]
  rw [← htau, hB, hpow] at hprod
  exact hprod.trans (mul_le_mul_of_nonneg_right hCP (Real.rpow_nonneg (Nat.cast_nonneg n) ε))

theorem tau_eq_card_k7q2 (n : ℕ) : ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) n = ((n.divisors.card : ℕ) : ℝ) := by
  dsimp only
  rw [ArithmeticFunction.sigma_apply]
  simp

theorem tau_rpow_le_card_nat_k7q2 (B : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B ≤ ((k.divisors.card : ℕ) : ℝ) ^ (⌈max B 0⌉₊) := by
  rw [tau_eq_card_k7q2]
  have hcard : 0 < k.divisors.card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    rw [Nat.mem_divisors]
    exact ⟨one_dvd k, by omega⟩
  have h1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard
  by_cases hB : B ≤ 0
  · have hle : ((k.divisors.card : ℕ) : ℝ) ^ B ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos h1 hB
    have h0 : ((k.divisors.card : ℕ) : ℝ) ^ (⌈max B 0⌉₊) = 1 := by
      have : max B 0 = 0 := max_eq_right hB
      rw [this]
      simp
    linarith
  · push_neg at hB
    have hmax : max B 0 = B := max_eq_left hB.le
    have hceil : B ≤ ((⌈max B 0⌉₊ : ℕ) : ℝ) := by
      rw [hmax]
      exact Nat.le_ceil B
    calc ((k.divisors.card : ℕ) : ℝ) ^ B
        ≤ ((k.divisors.card : ℕ) : ℝ) ^ ((⌈max B 0⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 hceil
      _ = ((k.divisors.card : ℕ) : ℝ) ^ (⌈max B 0⌉₊) := Real.rpow_natCast _ _

theorem coeff_subpoly_k7q2 (B δ : ℝ) (hδ : 0 < δ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ), 1 ≤ x → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * x →
      ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B ≤ D * x ^ δ := by
  let M : ℝ := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right B 0]
  obtain ⟨K, hK, hKb⟩ := divisors_card_le_rpow_k7q2 (δ / M) (by positivity)
  refine ⟨max 1 (K ^ max B 0 * (2 : ℝ) ^ δ), by positivity, ?_⟩
  intro x hx k hk1 hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hxd : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hcardpos : 0 < k.divisors.card := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    rw [Nat.mem_divisors]
    exact ⟨one_dvd k, by omega⟩
  have hcard1 : (1 : ℝ) ≤ ((k.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcardpos
  by_cases hB : B ≤ 0
  · have hle : ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B ≤ 1 := by
      rw [tau_eq_card_k7q2]
      exact Real.rpow_le_one_of_one_le_of_nonpos hcard1 hB
    have hD1 : (1 : ℝ) ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) := le_max_left _ _
    calc ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B ≤ 1 := hle
      _ ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) := hD1
      _ ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) * x ^ δ := by
          have hDpos : (0 : ℝ) ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) := by positivity
          have hmul := mul_le_mul_of_nonneg_left hxd hDpos
          simpa using hmul
  · push_neg at hB
    have hmax : max B 0 = B := max_eq_left hB.le
    have hM' : M = B + 1 := by dsimp [M]; rw [hmax]
    have hcard := hKb k (by omega)
    have hpowx : (k : ℝ) ^ (δ / M) ≤ (2 * x) ^ (δ / M) :=
      Real.rpow_le_rpow hkpos.le hk2 (by positivity)
    have hcard2 : ((k.divisors.card : ℕ) : ℝ) ≤ K * (2 * x) ^ (δ / M) :=
      hcard.trans (mul_le_mul_of_nonneg_left hpowx hK.le)
    have hcardB : ((k.divisors.card : ℕ) : ℝ) ^ B ≤ (K * (2 * x) ^ (δ / M)) ^ B :=
      Real.rpow_le_rpow (by positivity) hcard2 hB.le
    have hmul : (K * (2 * x) ^ (δ / M)) ^ B = K ^ B * (2 * x) ^ ((δ / M) * B) := by
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg (by positivity) _),
        Real.rpow_mul (by positivity)]
    have hexp_le : (δ / M) * B ≤ δ := by
      rw [hM']
      have hBpos : 0 < B + 1 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hBpos]
      nlinarith
    have hbase2x : (1 : ℝ) ≤ 2 * x := by linarith
    have h2xle : (2 * x) ^ ((δ / M) * B) ≤ (2 * x) ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hbase2x hexp_le
    have hsplit : (2 * x) ^ δ = (2 : ℝ) ^ δ * x ^ δ := by
      rw [Real.mul_rpow (by norm_num) (by linarith : (0 : ℝ) ≤ x)]
    have hDge : K ^ B * (2 : ℝ) ^ δ ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) := by
      rw [hmax]
      exact le_max_right _ _
    calc ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B
        = ((k.divisors.card : ℕ) : ℝ) ^ B := tau_eq_card_k7q2 k ▸ rfl
      _ ≤ (K * (2 * x) ^ (δ / M)) ^ B := hcardB
      _ = K ^ B * (2 * x) ^ ((δ / M) * B) := hmul
      _ ≤ K ^ B * (2 * x) ^ δ := mul_le_mul_of_nonneg_left h2xle (Real.rpow_nonneg hK.le _)
      _ = (K ^ B * (2 : ℝ) ^ δ) * x ^ δ := by rw [hsplit]; ring
      _ ≤ max 1 (K ^ max B 0 * (2 : ℝ) ^ δ) * x ^ δ :=
          mul_le_mul_of_nonneg_right hDge (Real.rpow_nonneg (by linarith) _)


theorem eval_norm_le_log_poly_k7q2 (c : ℝ → ℕ → ℂ) (B : ℝ)
    (hc : ∀ x k, ‖c x k‖ ≤ ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ), 2 ≤ x → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)))‖ ≤
        C * x ^ (1 / 2 : ℝ) * (1 + Real.log (2 * x)) ^ (2 ^ (⌈max B 0⌉₊)) := by
  let K : ℕ := ⌈max B 0⌉₊
  refine ⟨Real.sqrt 2, Real.sqrt_nonneg 2, ?_⟩
  intro x hx q χ t
  have hx0 : 0 < x := by linarith
  have hfloorhalf : 1 ≤ ⌊x / 2⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hsub : Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ ⊆ Finset.Icc 1 ⌊2 * x⌋₊ := by
    intro k hk
    obtain ⟨hkl, hku⟩ := Finset.mem_Ioc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, hku⟩
  have hnorm : ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)))‖ ≤
      ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ‖c x k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hk2 : (k : ℝ) ≤ 2 * x := by
      have hh := (Finset.mem_Ioc.mp hk).2
      have hcast : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hh
      exact hcast.trans (Nat.floor_le (by linarith))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkposc : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hχnorm : ‖χ (k : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hpownorm : ‖(k : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))‖ = (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      change ‖((k : ℝ) : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))‖ = (k : ℝ) ^ (-(1 / 2 : ℝ))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
      congr 1
      dsimp only
      simp [Complex.add_re, Complex.mul_re]
    rw [norm_mul, norm_mul, hpownorm]
    have h1 : ‖c x k‖ * ‖χ (k : ZMod q)‖ ≤ ‖c x k‖ := by
      exact mul_le_of_le_one_right (norm_nonneg _) hχnorm
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkpos.le _)
  calc ‖(∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)))‖
      ≤ ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ‖c x k‖ * (k : ℝ) ^ (-(1 / 2 : ℝ)) := hnorm
    _ ≤ ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, ((k.divisors.card : ℕ) : ℝ) ^ K * ((2 * x) ^ (1 / 2 : ℝ) / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 : 1 ≤ k := by
          have := (Finset.mem_Ioc.mp hk).1
          omega
        have hk2 : (k : ℝ) ≤ 2 * x := by
          have hh := (Finset.mem_Ioc.mp hk).2
          have hcast : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hh
          exact hcast.trans (Nat.floor_le (by linarith))
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hcoef : ‖c x k‖ ≤ ((k.divisors.card : ℕ) : ℝ) ^ K :=
          (hc x k).trans (tau_rpow_le_card_nat_k7q2 B hk1)
        have hgeom : (k : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 * x) ^ (1 / 2 : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkpos]
          have hkpow : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
            have h := Real.rpow_add hkpos (-(1 / 2 : ℝ)) (1 : ℝ)
            have h2 : -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
            rw [h2, Real.rpow_one] at h
            exact h.symm
          rw [hkpow]
          exact Real.rpow_le_rpow hkpos.le hk2 (by norm_num)
        exact mul_le_mul hcoef hgeom (Real.rpow_nonneg hkpos.le _) (by positivity)
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊2 * x⌋₊, ((k.divisors.card : ℕ) : ℝ) ^ K * ((2 * x) ^ (1 / 2 : ℝ) / (k : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro k _ _
        positivity
    _ = (2 * x) ^ (1 / 2 : ℝ) * LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment K ⌊2 * x⌋₊ := by
        unfold LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
    _ ≤ (2 * x) ^ (1 / 2 : ℝ) * (1 + Real.log (2 * x)) ^ (2 ^ K) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        have hNpos : 0 < ⌊2 * x⌋₊ := by
          apply Nat.le_floor
          push_cast
          linarith
        have hlogN : (0 : ℝ) ≤ Real.log (⌊2 * x⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast hNpos)
        have hlelog : Real.log (⌊2 * x⌋₊ : ℝ) ≤ Real.log (2 * x) :=
          Real.log_le_log (by exact_mod_cast hNpos) (Nat.floor_le (by linarith))
        have hbase : 1 + Real.log (⌊2 * x⌋₊ : ℝ) ≤ 1 + Real.log (2 * x) := by linarith
        have hbase_nonneg : (0 : ℝ) ≤ 1 + Real.log (⌊2 * x⌋₊ : ℝ) := by linarith
        exact (LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le K ⌊2 * x⌋₊).trans
          (pow_le_pow_left₀ hbase_nonneg hbase (2 ^ K))
    _ = Real.sqrt 2 * x ^ (1 / 2 : ℝ) * (1 + Real.log (2 * x)) ^ (2 ^ K) := by
        have hsx : (2 * x) ^ (1 / 2 : ℝ) = Real.sqrt (2 * x) := (Real.sqrt_eq_rpow (2 * x)).symm
        rw [hsx, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) x, Real.sqrt_eq_rpow x]
theorem perron_kernel_bound_k7q2 {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x / 2) (t : ℝ) :
    ‖((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - y : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t‖ ≤
      (x / 2) ^ (-(1 / 2 : ℝ)) * y := by
  let s : ℂ := ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t
  have hs : s ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp [s] at hre
  have hxy : 0 < x - y := by linarith
  have hd : ∀ u ∈ Set.Icc (x - y) x,
      HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ s / s)
        ((u : ℂ) ^ (s - 1)) (Set.Icc (x - y) x) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt (hxy.trans_le hu.1)
    have hr : s - 1 ≠ -1 := by intro h; apply hs; linear_combination h
    simpa only [sub_add_cancel] using
      (hasDerivAt_ofReal_cpow_const' hu0 hr).hasDerivWithinAt
  have hb : ∀ u ∈ Set.Ico (x - y) x,
      ‖(u : ℂ) ^ (s - 1)‖ ≤ (x / 2) ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hxy.trans_le hu.1)]
    have hre : (s - 1).re = -(1 / 2 : ℝ) := by simp [s]; norm_num
    rw [hre]
    apply Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x / 2) (by linarith [hu.1] : x / 2 ≤ u)
    norm_num
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hb x
    (show x ∈ Set.Icc (x - y) x from ⟨by linarith, le_rfl⟩)
  simpa only [← sub_div, sub_sub_cancel] using h

/-- Page 25, both high height pieces are bounded by the same kernel estimate.
This is the integral bookkeeping used with the two signs in display 4.1. -/

theorem two_tail_norm_bound_k7q2 (F K : ℝ → ℂ) (hF : Continuous F) (hK : Continuous K)
    {T0 T1 R M : ℝ} (hT : T0 ≤ T1) (hR : 0 ≤ R)
    (hkernel : ∀ t : ℝ, ‖K t‖ ≤ R)
    (hplus : (∫ t in T0..T1, ‖F t‖) ≤ M)
    (hminus : (∫ t in T0..T1, ‖F (-t)‖) ≤ M) :
    ‖(∫ t in (-T1)..T1, F t * K t) -
      ∫ t in (-T0)..T0, F t * K t‖ ≤ 2 * R * M := by
  have hprod : Continuous (fun t => F t * K t) := hF.mul hK
  have hbound {a b : ℝ} (hab : a ≤ b) :
      ‖∫ t in a..b, F t * K t‖ ≤ R * ∫ t in a..b, ‖F t‖ := by
    calc
      _ ≤ ∫ t in a..b, R * ‖F t‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le hab
        · exact Filter.Eventually.of_forall (fun t ht => by
            rw [norm_mul]
            simpa only [mul_comm] using
              mul_le_mul_of_nonneg_left (hkernel t) (norm_nonneg (F t)))
        · exact (continuous_const.mul hF.norm).intervalIntegrable _ _
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hp := (hbound hT).trans (mul_le_mul_of_nonneg_left hplus hR)
  have hn : ‖∫ t in (-T1)..(-T0), F t * K t‖ ≤ R * M := by
    have he : (∫ t in (-T1)..(-T0), ‖F t‖) = ∫ t in T0..T1, ‖F (-t)‖ := by
      exact (intervalIntegral.integral_comp_neg (fun t => ‖F t‖) (a := T0) (b := T1)).symm
    exact (hbound (neg_le_neg hT)).trans
      (mul_le_mul_of_nonneg_left (he.trans_le hminus) hR)
  rw [intervalIntegral.integral_interval_sub_interval_comm'
    (hprod.intervalIntegrable _ _) (hprod.intervalIntegrable _ _) (hprod.intervalIntegrable _ _),
    intervalIntegral.integral_symm (-T1) (-T0), sub_neg_eq_add]
  have hnorm := norm_add_le
    (∫ t in T0..T1, F t * K t) (∫ t in (-T1)..(-T0), F t * K t)
  linarith

/-- Pages 24 and 25, the subexponential low height is eventually below every
fixed positive power height. -/

theorem perron_kernel_first_order_bound_k7q2 {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hyx : y ≤ x / 2) (t : ℝ) :
    ‖((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - y : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t -
      (y : ℂ) * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)‖ ≤
        ‖((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1‖ * (x / 2) ^ (-(3 / 2 : ℝ)) * y ^ 2 := by
  let s : ℂ := ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t
  let H : ℝ := ‖s - 1‖ * (x / 2) ^ (-(3 / 2 : ℝ))
  have hs : s ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [s] at h'
  have hr : s - 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [s] at h'
    norm_num at h'
  have hxy : 0 < x - y := by linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hbound {u v : ℝ} (hu : x - y ≤ u) (hv : u ≤ v) :
      ‖(s - 1) * (v : ℂ) ^ (s - 1 - 1)‖ ≤ H := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < v)]
    have hre : (s - 1 - 1).re = -(3 / 2 : ℝ) := by simp [s]; norm_num
    rw [hre]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x / 2)
      (by linarith : x / 2 ≤ v) (by norm_num)
  have hfirst : ∀ u ∈ Set.Icc (x - y) x,
      ‖(u : ℂ) ^ (s - 1) - (x : ℂ) ^ (s - 1)‖ ≤ H * y := by
    intro u hu
    have hd : ∀ v ∈ Set.Icc u x,
        HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ (s - 1))
          ((s - 1) * (v : ℂ) ^ (s - 1 - 1)) (Set.Icc u x) v := by
      intro v hv
      exact (hasDerivAt_ofReal_cpow_const (by linarith [hu.1, hv.1] : v ≠ 0) hr).hasDerivWithinAt
    have hb : ∀ v ∈ Set.Ico u x,
        ‖(s - 1) * (v : ℂ) ^ (s - 1 - 1)‖ ≤ H := by
      intro v hv
      exact hbound hu.1 hv.1
    have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd hb x
      (show x ∈ Set.Icc u x from ⟨hu.2, le_rfl⟩)
    rw [norm_sub_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hH)
  let g : ℝ → ℂ := fun u => (u : ℂ) ^ s / s - (u : ℂ) * (x : ℂ) ^ (s - 1)
  have hd : ∀ u ∈ Set.Icc (x - y) x,
      HasDerivWithinAt g ((u : ℂ) ^ (s - 1) - (x : ℂ) ^ (s - 1))
        (Set.Icc (x - y) x) u := by
    intro u hu
    have h0 : u ≠ 0 := by linarith [hu.1]
    have hn : s - 1 ≠ -1 := by intro h; apply hs; linear_combination h
    have hpower := hasDerivAt_ofReal_cpow_const' h0 hn
    have hlinear := ((hasDerivAt_id u).ofReal_comp).mul_const ((x : ℂ) ^ (s - 1))
    simpa only [g, Pi.sub_apply, id_eq, sub_add_cancel, Complex.ofReal_one, one_mul] using!
      (hpower.sub hlinear).hasDerivWithinAt
  have hh := norm_image_sub_le_of_norm_deriv_le_segment' hd
    (fun u hu => hfirst u (Set.Ico_subset_Icc_self hu)) x
    (show x ∈ Set.Icc (x - y) x from ⟨by linarith, le_rfl⟩)
  have he : g x - g (x - y) =
      ((x : ℂ) ^ s - ((x - y : ℝ) : ℂ) ^ s) / s -
        (y : ℂ) * (x : ℂ) ^ (s - 1) := by
    dsimp [g]
    push_cast
    ring
  rw [he] at hh
  simpa only [sub_sub_cancel, H, pow_two, mul_assoc] using hh

/-- Page 25, the low height exceeds every fixed power of log x eventually.
This is the logarithmic absorption used in display 4.4. -/

theorem eventually_log_power_le_low_height_k7q2 (D : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ D ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
  have hs : ∀ᶠ u : ℝ in Filter.atTop, D * Real.log u ≤ u ^ (1 / 3 : ℝ) := by
    filter_upwards [((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul_left D).bound
      (by norm_num : (0 : ℝ) < 1), Filter.eventually_ge_atTop (0 : ℝ)] with u hu hu0
    have h : |D * Real.log u| ≤ u ^ (1 / 3 : ℝ) := by
      simpa only [one_mul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg hu0 _)] using hu
    exact (le_abs_self _).trans h
  filter_upwards [Real.tendsto_log_atTop.eventually hs,
    Real.tendsto_log_atTop.eventually (Filter.eventually_gt_atTop (0 : ℝ))] with x hx hx0
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Page 24, the finite polynomial F on the long coefficient support. -/

theorem card_le_of_forall_mem_Icc_k7q2 {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) {s : Finset ℕ}
    (h : ∀ k ∈ s, A ≤ (k : ℝ) ∧ (k : ℝ) ≤ B) :
    (s.card : ℝ) ≤ B - A + 2 := by
  have hsub : s ⊆ Finset.Icc ⌊A⌋₊ ⌊B⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := h k hk
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (Nat.floor_le hA).trans h1, Nat.le_floor h2⟩
  have hcard := Finset.card_le_card hsub
  have hcN : (Finset.Icc ⌊A⌋₊ ⌊B⌋₊).card = ⌊B⌋₊ + 1 - ⌊A⌋₊ := Nat.card_Icc _ _
  have hle : ⌊A⌋₊ ≤ ⌊B⌋₊ + 1 := by
    have := Nat.floor_mono hAB
    omega
  have hcast : ((Finset.Icc ⌊A⌋₊ ⌊B⌋₊).card : ℝ) = (⌊B⌋₊ : ℝ) + 1 - ⌊A⌋₊ := by
    rw [hcN, Nat.cast_sub hle]
    push_cast
    ring
  have hle' : (s.card : ℝ) ≤ (Finset.Icc ⌊A⌋₊ ⌊B⌋₊).card := by exact_mod_cast hcard
  rw [hcast] at hle'
  have hB : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le (hA.trans hAB)
  have hA' : A < (⌊A⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one A
  linarith

/-- A sum of inverse distances to a fixed integer is at most twice the harmonic sum. -/

theorem sum_inv_abs_sub_le_k7q2 (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (|(k : ℝ) - (m : ℝ)|)⁻¹ ≤ 2 * (harmonic N : ℝ) := by
  have hleft : ∑ k ∈ Finset.Icc 1 (m - 1), (|(k : ℝ) - (m : ℝ)|)⁻¹ ≤ (harmonic N : ℝ) := by
    have hinj : Set.InjOn (fun k : ℕ => m - k) ↑(Finset.Icc 1 (m - 1)) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have h1 : a ≤ m := by omega
      have h2 : b ≤ m := by omega
      have hab' : m - a = m - b := hab
      calc a = m - (m - a) := (Nat.sub_sub_self h1).symm
        _ = m - (m - b) := by rw [hab']
        _ = b := Nat.sub_sub_self h2
    have hmap : Finset.image (fun k : ℕ => m - k) (Finset.Icc 1 (m - 1)) ⊆
        Finset.Icc 1 N := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    have hmain := Finset.sum_le_sum_of_injOn
      (f := fun k : ℕ => (|(k : ℝ) - (m : ℝ)|)⁻¹)
      (g := fun j : ℕ => ((j : ℝ))⁻¹) (fun k : ℕ => m - k) hinj hmap ?_ ?_
    · calc ∑ k ∈ Finset.Icc 1 (m - 1), (|(k : ℝ) - (m : ℝ)|)⁻¹
          ≤ ∑ j ∈ Finset.Icc 1 N, ((j : ℝ))⁻¹ := hmain
        _ = (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkm : k ≤ m := by omega
      have hkr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      have habs : |(k : ℝ) - (m : ℝ)| = ((m - k : ℕ) : ℝ) := by
        rw [abs_of_nonpos (by linarith : (k : ℝ) - (m : ℝ) ≤ 0), Nat.cast_sub hkm]
        ring
      rw [habs]
    · intro a ha hna
      positivity
  have hright : ∑ k ∈ Finset.Icc (m + 1) N, (|(k : ℝ) - (m : ℝ)|)⁻¹ ≤
      (harmonic N : ℝ) := by
    have hinj : Set.InjOn (fun k : ℕ => k - m) ↑(Finset.Icc (m + 1) N) := by
      intro a ha b hb hab
      simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
      have h1 : m ≤ a := by omega
      have h2 : m ≤ b := by omega
      have hab' : a - m = b - m := hab
      calc a = (a - m) + m := (Nat.sub_add_cancel h1).symm
        _ = (b - m) + m := by rw [hab']
        _ = b := Nat.sub_add_cancel h2
    have hmap : Finset.image (fun k : ℕ => k - m) (Finset.Icc (m + 1) N) ⊆
        Finset.Icc 1 N := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    have hmain := Finset.sum_le_sum_of_injOn
      (f := fun k : ℕ => (|(k : ℝ) - (m : ℝ)|)⁻¹)
      (g := fun j : ℕ => ((j : ℝ))⁻¹) (fun k : ℕ => k - m) hinj hmap ?_ ?_
    · calc ∑ k ∈ Finset.Icc (m + 1) N, (|(k : ℝ) - (m : ℝ)|)⁻¹
          ≤ ∑ j ∈ Finset.Icc 1 N, ((j : ℝ))⁻¹ := hmain
        _ = (harmonic N : ℝ) := by
            rw [harmonic_eq_sum_Icc]
            simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hmk : m ≤ k := by omega
      have hkr : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      have habs : |(k : ℝ) - (m : ℝ)| = ((k - m : ℕ) : ℝ) := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - (m : ℝ)), Nat.cast_sub hmk]
      rw [habs]
    · intro a ha hna
      positivity
  have hsub : Finset.Icc 1 N ⊆ (Finset.Icc 1 (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) N := by
    intro k hk
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hk ⊢
    rcases lt_trichotomy k m with h | h | h
    · exact Or.inl (Or.inl ⟨hk.1, by omega⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨by omega, hk.2⟩
  have hnn : ∀ k ∈ (Finset.Icc 1 (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) N,
      k ∉ Finset.Icc 1 N → 0 ≤ (|(k : ℝ) - (m : ℝ)|)⁻¹ := by
    intro k _ _
    positivity
  have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsub hnn
  have hd1 : Disjoint (Finset.Icc 1 (m - 1) ∪ {m}) (Finset.Icc (m + 1) N) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at ha hb
    omega
  have hd2 : Disjoint (Finset.Icc 1 (m - 1)) ({m} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_Icc, Finset.mem_singleton] at ha hb
    omega
  rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton] at hmono
  have hfm : (|((m : ℕ) : ℝ) - (m : ℝ)|)⁻¹ = 0 := by simp
  rw [hfm, add_zero] at hmono
  linarith

/-- `log (1 + s) ≥ s/(1+s)` for `s ≥ 0`. -/
theorem log_one_add_ge_k7q2 {s : ℝ} (hs : 0 ≤ s) :
    s / (1 + s) ≤ Real.log (1 + s) := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have h1 : (1 : ℝ) - (1 + s)⁻¹ = s / (1 + s) := by
    field_simp
    ring
  rwa [h1] at h


theorem eval_continuous_k7q2 (c : ℝ → ℕ → ℂ) (x : ℝ) (hx : 2 ≤ x)
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)))) := by
  have hhalf : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  apply continuous_finset_sum
  intro k hk
  have hfloor : 1 ≤ ⌊x / 2⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith
  have hk1 : 1 ≤ k := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hkposc : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hpow : Continuous (fun t : ℝ => (k : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) := by
    have hneg : Continuous (fun t : ℝ => -(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := hhalf.neg
    exact hneg.const_cpow (Or.inl hkposc)
  exact continuous_const.mul hpow

theorem windowKernel_continuous_k7q2 {x w : ℝ} (hx : 0 < x) (hxw : 0 < x - w) :
    Continuous (fun t : ℝ => ((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
  have hhalf : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  apply ((hhalf.const_cpow (Or.inl (by exact_mod_cast ne_of_gt hx))).sub
    (hhalf.const_cpow (Or.inl (by exact_mod_cast ne_of_gt hxw)))).div hhalf
  intro t ht
  have hre := congrArg Complex.re ht
  simp at hre

theorem xpow_factor_k7q2 {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * (x / 2) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) / x := by
  have h1 : (x / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = (2 : ℝ) ^ (3 / 2 : ℝ) / x ^ (3 / 2 : ℝ) := by
    rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg hx.le, Real.rpow_neg (by norm_num)]
    field_simp
  rw [h1]
  have hx3 : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
  have hxsub : x ^ (1 / 2 : ℝ) / x ^ (3 / 2 : ℝ) = x ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_sub hx]
    congr 1
    norm_num
  calc x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (3 / 2 : ℝ) / x ^ (3 / 2 : ℝ))
      = (2 : ℝ) ^ (3 / 2 : ℝ) * (x ^ (1 / 2 : ℝ) / x ^ (3 / 2 : ℝ)) := by ring
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) * x ^ (-(1 : ℝ)) := by rw [hxsub]
    _ = (2 : ℝ) ^ (3 / 2 : ℝ) / x := by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring

theorem low_height_window_bound_k7q2 (c : ℝ → ℕ → ℂ) (B : ℝ)
    (hc : ∀ x k, ‖c x k‖ ≤ ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B) (A : ℝ) (hA : 0 < A) :
    ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℝ),
      0 < w → w ≤ ((fun x : ℝ => x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)))) x →
        ‖(1 / (2 * Real.pi) : ℂ) *
            (∫ t in (-(((fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))) x))..(((fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))) x),
              (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) *
                (((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) -
          (w : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
            (∫ t in (-(((fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))) x))..(((fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))) x),
              (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) *
                (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)))‖ ≤ C * w * ((fun x : ℝ => Real.log x)) x ^ (-A) := by
  obtain ⟨C0, hC0, hbound⟩ := eval_norm_le_log_poly_k7q2 c B hc
  let Knat : ℕ := 2 ^ (⌈max B 0⌉₊)
  let C : ℝ := ‖(1 / (2 * Real.pi) : ℂ)‖ * 4 * C0 * (2 : ℝ) ^ (3 / 2 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨Xe, hXe⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (max 1 ((3 : ℝ) ^ (2 ^ (⌈max B 0⌉₊))))))
  obtain ⟨Xe2, hXe2⟩ := Filter.eventually_atTop.mp
    (eventually_log_power_le_low_height_k7q2 (((Knat : ℕ) : ℝ) + A + 1))
  refine ⟨C, max (max Xe Xe2) 3, ?_⟩
  intro x hx q χ w hw hwle
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hxXe : Xe ≤ x := le_trans (le_trans (le_max_left Xe Xe2) (le_max_left _ _)) hx
  have hxXe2 : Xe2 ≤ x := le_trans (le_trans (le_max_right Xe Xe2) (le_max_left _ _)) hx
  have hx0 : 0 < x := by linarith
  have hw_ref : w ≤ LeanLab.BHP1997.Decomp312c.referenceWidth x := by
    simpa only [LeanLab.BHP1997.Decomp312c.referenceWidth] using hwle
  have hw_half : w ≤ x / 2 := hw_ref.trans (LeanLab.BHP1997.Decomp312c.referenceWidth_lt_half_x hx3).le
  have hxw : 0 < x - w := by linarith
  let T : ℝ := ((fun x : ℝ => Real.exp ((Real.log x) ^ (1 / 3 : ℝ)))) x
  have hT : 1 ≤ T := by
    dsimp [T]
    apply Real.one_le_exp
    exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hTpos : 0 < T := by linarith
  let F : ℝ → ℂ := fun t => (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)))
  let K : ℝ → ℂ := fun t => ((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t
  let Lc : ℝ → ℂ := fun t => (w : ℂ) * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)
  have hFc : Continuous F := eval_continuous_k7q2 c x (by linarith) χ
  have hKc : Continuous K := windowKernel_continuous_k7q2 hx0 hxw
  have hhalf : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hLc : Continuous Lc := by
    dsimp [Lc]
    exact continuous_const.mul ((hhalf.sub continuous_const).const_cpow (Or.inl (by exact_mod_cast ne_of_gt hx0)))
  have he : (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * K t) -
      (w : ℂ) * ((1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1))) =
      (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * (K t - Lc t)) := by
    have hLint : (∫ t in (-T)..T, F t * Lc t) =
        (w : ℂ) * (∫ t in (-T)..T, F t * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)) := by
      dsimp [Lc]
      simp_rw [show ∀ t : ℝ, F t * ((w : ℂ) * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)) =
          (w : ℂ) * (F t * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)) by intro t; ring]
      exact intervalIntegral.integral_const_mul _ _
    have hiK : IntervalIntegrable (fun t => F t * K t) MeasureTheory.volume (-T) T :=
      (hFc.mul hKc).intervalIntegrable _ _
    have hiL : IntervalIntegrable (fun t => F t * Lc t) MeasureTheory.volume (-T) T :=
      (hFc.mul hLc).intervalIntegrable _ _
    have hsub1 : (∫ t in (-T)..T, F t * (K t - Lc t)) =
        (∫ t in (-T)..T, F t * K t) - (∫ t in (-T)..T, F t * Lc t) := by
      rw [← intervalIntegral.integral_sub hiK hiL]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    rw [hsub1, hLint]
    ring
  let Mpoly : ℝ := C0 * x ^ (1 / 2 : ℝ) * (1 + Real.log (2 * x)) ^ Knat
  have hMpoly : 0 ≤ Mpoly := by
    have hl2 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    dsimp [Mpoly]
    exact mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hx0.le _))
      (pow_nonneg (by linarith) _)
  have hb : ∀ t ∈ Set.uIoc (-T) T,
      ‖F t * (K t - Lc t)‖ ≤ Mpoly * ((2 * T) * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) := by
    intro t ht
    rw [Set.uIoc_of_le (by linarith : -T ≤ T)] at ht
    have htT : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
    have hFt : ‖F t‖ ≤ Mpoly := by
      have hbnd := hbound x (by linarith) q χ t
      simpa only [Mpoly, Knat] using hbnd
    have hker0 := perron_kernel_first_order_bound_k7q2 hx0 hw.le hw_half t
    have hker : ‖K t - Lc t‖ ≤ ‖((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1‖ * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2 := by
      simpa only [K, Lc] using hker0
    have hsnorm : ‖((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1‖ ≤ 2 * T := by
      have heh : ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1 = (-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        dsimp only
        push_cast
        ring
      rw [heh]
      calc ‖(-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I‖
          ≤ ‖(-(1 / 2 : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = (1 / 2 : ℝ) + |t| := by
            simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * T := by linarith
    rw [norm_mul]
    calc ‖F t‖ * ‖K t - Lc t‖
        ≤ Mpoly * (‖((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1‖ * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) :=
          mul_le_mul hFt hker (norm_nonneg _) hMpoly
      _ ≤ Mpoly * ((2 * T) * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hMpoly
          have hpos : 0 ≤ (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_right hsnorm hpos
          linarith
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have htlen : |T - -T| = 2 * T := by
    rw [abs_of_nonneg (by linarith)]
    ring
  rw [htlen] at hi
  have hnormbound : ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, F t * (K t - Lc t)‖ ≤
      ‖(1 / (2 * Real.pi) : ℂ)‖ * (4 * T ^ 2 * Mpoly * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) := by
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc ‖∫ t in (-T)..T, F t * (K t - Lc t)‖
        ≤ (Mpoly * ((2 * T) * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2)) * (2 * T) := hi
      _ = 4 * T ^ 2 * Mpoly * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2 := by ring
  have hpowfac := xpow_factor_k7q2 hx0
  have hstep1 : ‖(1 / (2 * Real.pi) : ℂ)‖ * (4 * T ^ 2 * Mpoly * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) =
      C * (T ^ 2 * w ^ 2 / x) * (1 + Real.log (2 * x)) ^ Knat := by
    dsimp [C, Mpoly]
    calc ‖(1 / (2 * Real.pi) : ℂ)‖ * (4 * T ^ 2 * (C0 * x ^ (1 / 2 : ℝ) * (1 + Real.log (2 * x)) ^ Knat) * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2)
        = ‖(1 / (2 * Real.pi) : ℂ)‖ * 4 * C0 * (x ^ (1 / 2 : ℝ) * (x / 2) ^ (-(3 / 2 : ℝ))) * (T ^ 2 * w ^ 2) * (1 + Real.log (2 * x)) ^ Knat := by ring
      _ = ‖(1 / (2 * Real.pi) : ℂ)‖ * 4 * C0 * ((2 : ℝ) ^ (3 / 2 : ℝ) / x) * (T ^ 2 * w ^ 2) * (1 + Real.log (2 * x)) ^ Knat := by rw [hpowfac]
      _ = (‖(1 / (2 * Real.pi) : ℂ)‖ * 4 * C0 * (2 : ℝ) ^ (3 / 2 : ℝ)) * (T ^ 2 * w ^ 2 / x) * (1 + Real.log (2 * x)) ^ Knat := by ring
  have hT2 : T ^ 2 = Real.exp (2 * ((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := by
    dsimp [T]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hwdiv : w / x ≤ Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
    rw [div_le_iff₀ hx0]
    have hh : w ≤ x * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) := by
      exact hwle
    linarith
  have hT2w : T ^ 2 * w ^ 2 / x ≤ w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) := by
    calc T ^ 2 * w ^ 2 / x = w * (w / x) * T ^ 2 := by field_simp [hx0.ne']
      _ ≤ w * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.exp (2 * ((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := by
          have hmul : w * (w / x) ≤ w * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hwdiv hw.le
          calc w * (w / x) * T ^ 2
              ≤ (w * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ))) * T ^ 2 :=
                mul_le_mul_of_nonneg_right hmul (sq_nonneg T)
            _ = w * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) * Real.exp (2 * ((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := by
                rw [hT2]
      _ = w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) := by
          have hL : ((fun x : ℝ => Real.log x)) x = Real.log x := rfl
          have harg : -3 * Real.log x ^ (1 / 3 : ℝ) + 2 * Real.log x ^ (1 / 3 : ℝ) = -(Real.log x ^ (1 / 3 : ℝ)) := by ring
          rw [hL, mul_assoc, ← Real.exp_add, harg]
  have hlog_ge : max 1 ((3 : ℝ) ^ (2 ^ (⌈max B 0⌉₊))) ≤ ((fun x : ℝ => Real.log x)) x := hXe x hxXe
  have hL1 : 1 ≤ ((fun x : ℝ => Real.log x)) x := (le_max_left _ _).trans hlog_ge
  have hLpos : 0 < ((fun x : ℝ => Real.log x)) x := by linarith
  have h3le : (3 : ℝ) ^ (2 ^ (⌈max B 0⌉₊)) ≤ ((fun x : ℝ => Real.log x)) x := (le_max_right _ _).trans hlog_ge
  have hbase_le : 1 + Real.log (2 * x) ≤ 3 * ((fun x : ℝ => Real.log x)) x := by
    have hlogmul : Real.log (2 * x) = Real.log 2 + ((fun x : ℝ => Real.log x)) x := by
      change Real.log (2 * x) = Real.log 2 + Real.log x
      rw [Real.log_mul (by norm_num) (by linarith)]
    have hlog2le : Real.log 2 ≤ 1 := by
      have h := Real.log_two_lt_d9
      norm_num at h
      linarith
    linarith
  have hbase_nonneg : 0 ≤ 1 + Real.log (2 * x) := by
    have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by nlinarith)
    linarith
  have hpowbase : (1 + Real.log (2 * x)) ^ Knat ≤ (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ (Knat : ℝ) := by
    have h1 := pow_le_pow_left₀ hbase_nonneg hbase_le Knat
    have h2 : (3 * ((fun x : ℝ => Real.log x)) x) ^ Knat = (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ Knat := by rw [mul_pow]
    rw [h2] at h1
    simpa only [Real.rpow_natCast] using h1
  have hprod_le1 : (1 + Real.log (2 * x)) ^ Knat * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) ≤ ((fun x : ℝ => Real.log x)) x ^ (-A) := by
    have hLpow : ((fun x : ℝ => Real.log x)) x ^ A = ((fun x : ℝ => Real.log x)) x ^ A := rfl
    have hcomb : (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ (Knat : ℝ) * ((fun x : ℝ => Real.log x)) x ^ A = (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A) := by
      rw [mul_assoc, ← Real.rpow_add hLpos]
    have hle1 : (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A) ≤ ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A + 1) := by
      have hm := mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hLpos.le ((Knat : ℝ) + A))
      calc (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A)
          ≤ ((fun x : ℝ => Real.log x)) x * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A) := hm
        _ = ((fun x : ℝ => Real.log x)) x ^ (1 : ℝ) * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A) := by rw [Real.rpow_one]
        _ = ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A + 1) := by
            rw [← Real.rpow_add hLpos]
            congr 1
            ring
    have hD := hXe2 x hxXe2
    have hle2 : ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A + 1) ≤ Real.exp (((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := by
      exact hD
    have hmain : (1 + Real.log (2 * x)) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ A ≤ Real.exp (((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := by
      calc (1 + Real.log (2 * x)) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ A
          ≤ ((3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ (Knat : ℝ)) * ((fun x : ℝ => Real.log x)) x ^ A :=
            mul_le_mul_of_nonneg_right hpowbase (Real.rpow_nonneg hLpos.le _)
        _ = (3 : ℝ) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A) := hcomb
        _ ≤ ((fun x : ℝ => Real.log x)) x ^ ((Knat : ℝ) + A + 1) := hle1
        _ ≤ Real.exp (((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) := hle2
    have hneg : Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) * Real.exp (((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [Real.rpow_neg hLpos.le, ← one_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
    calc ((1 + Real.log (2 * x)) ^ Knat * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) * ((fun x : ℝ => Real.log x)) x ^ A
        = ((1 + Real.log (2 * x)) ^ Knat * ((fun x : ℝ => Real.log x)) x ^ A) * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) := by ring
      _ ≤ Real.exp (((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)) * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_right hmain (Real.exp_pos _).le
      _ = 1 := by rw [mul_comm, hneg]
  have hstep2 : C * (T ^ 2 * w ^ 2 / x) * (1 + Real.log (2 * x)) ^ Knat ≤
      C * (w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) * (1 + Real.log (2 * x)) ^ Knat := by
    have h1 : C * (T ^ 2 * w ^ 2 / x) ≤ C * (w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hT2w hC
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hbase_nonneg Knat)
  have hstep3 : C * (w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) * (1 + Real.log (2 * x)) ^ Knat =
      C * w * ((1 + Real.log (2 * x)) ^ Knat * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) := by ring
  calc ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * K t) -
      (w : ℂ) * ((1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * (x : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - 1)))‖
      = ‖(1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, F t * (K t - Lc t))‖ := by rw [he]
    _ ≤ ‖(1 / (2 * Real.pi) : ℂ)‖ * (4 * T ^ 2 * Mpoly * (x / 2) ^ (-(3 / 2 : ℝ)) * w ^ 2) := hnormbound
    _ = C * (T ^ 2 * w ^ 2 / x) * (1 + Real.log (2 * x)) ^ Knat := hstep1
    _ ≤ C * (w * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) * (1 + Real.log (2 * x)) ^ Knat := hstep2
    _ = C * w * ((1 + Real.log (2 * x)) ^ Knat * Real.exp (-(((fun x : ℝ => Real.log x)) x ^ (1 / 3 : ℝ)))) := hstep3
    _ ≤ C * w * ((fun x : ℝ => Real.log x)) x ^ (-A) := by
        apply mul_le_mul_of_nonneg_left hprod_le1 (by positivity)

theorem high_height_window_bound_k7q2 (F : ℝ → ℂ) (hF : Continuous F)
    {x w T0x T1x M : ℝ} (hx : 0 < x) (hw : 0 ≤ w) (hwx : w ≤ x / 2)
    (hT0 : 0 < T0x) (hT1 : 0 < T1x) (hT : T0x ≤ T1x)
    (hplus : (∫ t in T0x..T1x, ‖F t‖) ≤ M)
    (hminus : (∫ t in T0x..T1x, ‖F (-t)‖) ≤ M) :
    ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T1x)..T1x, F t * (((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) -
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T0x)..T0x, F t * (((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))‖
      ≤ 2 * ((x / 2) ^ (-(1 / 2 : ℝ)) * w) * M := by
  let K : ℝ → ℂ := fun t => ((x : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t - ((x - w : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t
  have hxw : 0 < x - w := by linarith
  have hK : Continuous K := windowKernel_continuous_k7q2 hx hxw
  let R : ℝ := (x / 2) ^ (-(1 / 2 : ℝ)) * w
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hkernel : ∀ t : ℝ, ‖K t‖ ≤ R := by
    intro t
    exact perron_kernel_bound_k7q2 hx hw hwx t
  have h := two_tail_norm_bound_k7q2 F K hF hK hT hR hkernel hplus hminus
  have hCnorm : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hrew : (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T1x)..T1x, F t * K t) -
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T0x)..T0x, F t * K t) =
      (1 / (2 * Real.pi) : ℂ) *
        ((∫ t in (-T1x)..T1x, F t * K t) - (∫ t in (-T0x)..T0x, F t * K t)) := by ring
  change ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T1x)..T1x, F t * K t) -
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T0x)..T0x, F t * K t)‖ ≤ 2 * R * M
  rw [hrew, norm_mul]
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ *
        ‖(∫ t in (-T1x)..T1x, F t * K t) - ∫ t in (-T0x)..T0x, F t * K t‖
      ≤ 1 * (2 * R * M) := mul_le_mul hCnorm h (norm_nonneg _) (by norm_num)
    _ = 2 * R * M := by ring


theorem eventually_low_height_le_power_k7q2 {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ α := by
  have hs : ∀ᶠ u : ℝ in Filter.atTop, u ^ (-(2 / 3 : ℝ)) < α :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)).eventually
      (eventually_lt_nhds hα)
  filter_upwards [Real.tendsto_log_atTop.eventually hs,
    Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  have he : Real.log x ^ (1 / 3 : ℝ) = Real.log x * Real.log x ^ (-(2 / 3 : ℝ)) := by
    calc
      _ = Real.log x ^ ((1 : ℝ) + (-(2 / 3 : ℝ))) := by norm_num
      _ = _ := by rw [Real.rpow_add hl, Real.rpow_one]
  rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
  apply Real.exp_le_exp.mpr
  rw [he]
  exact mul_le_mul_of_nonneg_left hx.le hl.le

/-- Page 25, the first order expansion of the Perron window kernel.
This is the pointwise Taylor error used in display 4.4. -/

theorem abs_log_ratio_ge_k7q2 {u k : ℝ} (hu : 0 < u) (hk : 0 < k) :
    |Real.log (u / k)| ≥ |u - k| / (2 * max u k) := by
  rcases le_total u k with huk | hku
  · by_cases heq : u = k
    · subst u
      simp
    · have hlt : u < k := lt_of_le_of_ne huk heq
      have hmax : max u k = k := max_eq_right huk
      have hlog : Real.log (u / k) = Real.log u - Real.log k := Real.log_div hu.ne' hk.ne'
      have hs : 0 ≤ (k - u) / u := div_nonneg (by linarith) hu.le
      have hks : k / u = 1 + (k - u) / u := by field_simp [hu.ne']; ring
      have hge := log_one_add_ge_k7q2 hs
      rw [← hks, Real.log_div hk.ne' hu.ne'] at hge
      have hratio : ((k - u) / u) / (k / u) = (k - u) / k := by
        field_simp [hu.ne', hk.ne'] <;> ring
      rw [hratio] at hge
      have habsx : |u - k| = k - u := by
        rw [abs_of_nonpos (sub_nonpos.mpr huk)]
        ring
      have habsl : |Real.log (u / k)| = Real.log k - Real.log u := by
        have hle : Real.log (u / k) ≤ 0 := by
          rw [hlog]
          exact sub_nonpos.mpr (Real.log_le_log hu huk)
        rw [abs_of_nonpos hle, hlog]
        ring
      rw [hmax, habsx, habsl]
      have h1 : (k - u) / (2 * k) ≤ (k - u) / k := by
        rw [div_le_div_iff₀ (by positivity) hk]
        nlinarith
      exact h1.trans hge
  · by_cases heq : k = u
    · subst k
      simp
    · have hlt : k < u := lt_of_le_of_ne hku heq
      have hmax : max u k = u := max_eq_left hku
      have hlog : Real.log (u / k) = Real.log u - Real.log k := Real.log_div hu.ne' hk.ne'
      have hs : 0 ≤ (u - k) / k := div_nonneg (by linarith) hk.le
      have hks : u / k = 1 + (u - k) / k := by field_simp [hk.ne']; ring
      have hge := log_one_add_ge_k7q2 hs
      rw [← hks, Real.log_div hu.ne' hk.ne'] at hge
      have hratio : ((u - k) / k) / (u / k) = (u - k) / u := by
        field_simp [hu.ne', hk.ne'] <;> ring
      rw [hratio] at hge
      have habsx : |u - k| = u - k := abs_of_nonneg (sub_nonneg.mpr hku)
      have habsl : |Real.log (u / k)| = Real.log u - Real.log k := by
        have hge0 : 0 ≤ Real.log (u / k) := by
          rw [hlog]
          exact sub_nonneg.mpr (Real.log_le_log hk hku)
        rw [abs_of_nonneg hge0, hlog]
      rw [hmax, habsx, habsl]
      have h1 : (u - k) / (2 * u) ≤ (u - k) / u := by
        rw [div_le_div_iff₀ (by positivity) hu]
        nlinarith
      exact h1.trans hge

theorem perron_weight_sum_k7q2 (x u T : ℝ) (hx : 3 ≤ x) (hu0 : x / 2 ≤ u)
    (hu1 : u ≤ x) (hT2 : 2 ≤ T) (hTx : T ≤ x) :
    ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (T * |Real.log (u / k)|)))
    ≤ 30 * (x / T) * (1 + Real.log (2 * x)) := by
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let R : ℝ := 4 * x / T
  have hx0 : 0 < x := by linarith
  have hu_pos : 0 < u := by linarith
  have hTpos : 0 < T := by linarith
  have hR2 : 2 ≤ R := by
    dsimp [R]
    rw [le_div_iff₀ hTpos]
    nlinarith
  have hR0 : 0 ≤ R := by linarith
  let P : ℕ → Prop := fun k => |u - (k : ℝ)| ≤ R
  let bnd : ℕ → ℝ := fun k => if P k then 1 else R * |u - (k : ℝ)|⁻¹
  have hpt : ∀ k ∈ S,
      (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (T * |Real.log (u / k)|))) ≤ bnd k := by
    intro k hk
    have hfloor : 1 ≤ ⌊x / 2⌋₊ := by apply Nat.le_floor; push_cast; linarith
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hk2 : (k : ℝ) ≤ 2 * x := by
      have hh := (Finset.mem_Ioc.mp hk).2
      have hcast : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hh
      exact hcast.trans (Nat.floor_le (by linarith))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    by_cases heq : (k : ℝ) = u
    · have hPk : P k := by
        dsimp [P]
        rw [← heq]
        simp
        linarith
      dsimp [bnd]
      rw [if_pos hPk, if_pos heq]
    · have hlogge := abs_log_ratio_ge_k7q2 hu_pos hkpos
      have hmaxle : max u (k : ℝ) ≤ 2 * x := max_le (by linarith) hk2
      have hlogge2 : |u - (k : ℝ)| / (4 * x) ≤ |Real.log (u / (k : ℝ))| := by
        have hd : |u - (k : ℝ)| / (4 * x) ≤ |u - (k : ℝ)| / (2 * max u (k : ℝ)) := by
          apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          linarith
        exact hd.trans hlogge
      have hdpos : 0 < |u - (k : ℝ)| := abs_pos.mpr (by intro h; exact heq (by linarith))
      have hlogpos : 0 < |Real.log (u / (k : ℝ))| := lt_of_lt_of_le (by positivity) hlogge2
      have hdenpos : 0 < T * (|u - (k : ℝ)| / (4 * x)) := by positivity
      have hprodle : T * (|u - (k : ℝ)| / (4 * x)) ≤ T * |Real.log (u / (k : ℝ))| :=
        mul_le_mul_of_nonneg_left hlogge2 hTpos.le
      have hinv_le : 1 / (T * |Real.log (u / (k : ℝ))|) ≤ R * |u - (k : ℝ)|⁻¹ := by
        have h1 := one_div_le_one_div_of_le hdenpos hprodle
        have h2 : 1 / (T * (|u - (k : ℝ)| / (4 * x))) = R * |u - (k : ℝ)|⁻¹ := by
          dsimp [R]
          field_simp [hTpos.ne', hdpos.ne', hx0.ne']
        rwa [h2] at h1
      by_cases hPk : P k
      · dsimp [bnd]
        rw [if_pos hPk, if_neg heq]
        exact min_le_left _ _
      · dsimp [bnd]
        rw [if_neg hPk, if_neg heq]
        exact (min_le_right _ _).trans hinv_le
  have hsumle : (∑ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (T * |Real.log (u / k)|)))) ≤ ∑ k ∈ S, bnd k :=
    Finset.sum_le_sum hpt
  have hsplit : ∑ k ∈ S, bnd k =
      ((S.filter P).card : ℝ) + R * ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ := by
    have h1 : ∀ k ∈ S, bnd k = (if P k then (1 : ℝ) else 0) + (if ¬ P k then R * |u - (k : ℝ)|⁻¹ else 0) := by
      intro k hk
      dsimp [bnd]
      by_cases hP : P k <;> simp [hP]
    calc ∑ k ∈ S, bnd k
        = ∑ k ∈ S, ((if P k then (1 : ℝ) else 0) + (if ¬ P k then R * |u - (k : ℝ)|⁻¹ else 0)) := by
          apply Finset.sum_congr rfl; exact h1
      _ = (∑ k ∈ S, if P k then (1 : ℝ) else 0) + (∑ k ∈ S, if ¬ P k then R * |u - (k : ℝ)|⁻¹ else 0) :=
          Finset.sum_add_distrib
      _ = ((S.filter P).card : ℝ) + R * ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
  have hnear : ((S.filter P).card : ℝ) ≤ 2 * R + 2 := by
    let a : ℝ := max 0 (u - R)
    let b : ℝ := u + R
    have hab : a ≤ b := by
      dsimp [a, b]
      have h0 : 0 ≤ u + R := by linarith
      have h1 : u - R ≤ u + R := by linarith
      exact max_le h0 h1
    have hmem : ∀ k ∈ S.filter P, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b := by
      intro k hk
      have hPk : |u - (k : ℝ)| ≤ R := (Finset.mem_filter.mp hk).2
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hbounds := abs_le.mp hPk
      constructor
      · dsimp [a]
        exact max_le hk0 (by linarith [hbounds.1])
      · dsimp [b]
        linarith [hbounds.2]
    have hcard := card_le_of_forall_mem_Icc_k7q2 (A := a) (B := b) (by dsimp [a]; positivity) hab hmem
    have hba : b - a + 2 ≤ 2 * R + 2 := by
      by_cases hcase : 0 ≤ u - R
      · have ha : a = u - R := max_eq_right hcase
        dsimp [b]
        rw [ha]
        linarith
      · push Not at hcase
        have ha : a = 0 := max_eq_left hcase.le
        dsimp [b]
        rw [ha]
        linarith
    exact hcard.trans hba
  have hfar : ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ ≤ 4 * (1 + Real.log (2 * x)) := by
    let M : ℕ := ⌊2 * x⌋₊
    let m : ℕ := ⌊u⌋₊
    have hm1 : 1 ≤ m := by
      dsimp [m]
      apply Nat.le_floor
      push_cast
      linarith
    have hmM : m ≤ M := by
      dsimp [m, M]
      apply Nat.floor_mono
      linarith
    have hsub : S.filter (fun k => ¬ P k) ⊆ Finset.Icc 1 M := by
      intro k hk
      obtain ⟨hkS, hkP⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkl, hku⟩ := Finset.mem_Ioc.mp hkS
      have hk1 : 1 ≤ k := by
        have hfloor : 1 ≤ ⌊x / 2⌋₊ := by apply Nat.le_floor; push_cast; linarith
        omega
      exact Finset.mem_Icc.mpr ⟨hk1, hku⟩
    have hfar_point : ∀ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ ≤ 2 * |(k : ℝ) - (m : ℝ)|⁻¹ := by
      intro k hk
      obtain ⟨hkS, hkP⟩ := Finset.mem_filter.mp hk
      have hPk : ¬ |u - (k : ℝ)| ≤ R := hkP
      have hgt : R < |u - (k : ℝ)| := lt_of_not_ge hPk
      have hgt2 : 2 ≤ |u - (k : ℝ)| := le_trans hR2 hgt.le
      have hum : |u - (m : ℝ)| ≤ 1 := by
        dsimp [m]
        have hle : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le (by linarith)
        have hlt : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        rw [abs_le]
        constructor <;> linarith
      have hkm : (k : ℝ) ≠ (m : ℝ) := by
        intro hkm
        have heqabs : |u - (k : ℝ)| = |u - (m : ℝ)| := by rw [hkm]
        linarith
      have hposkm : 0 < |(k : ℝ) - (m : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hkm)
      have hposuk : 0 < |u - (k : ℝ)| := by
        apply abs_pos.mpr
        intro h
        rw [h] at hgt2
        simp at hgt2
        linarith
      have htri : |(k : ℝ) - (m : ℝ)| ≤ |u - (k : ℝ)| + |u - (m : ℝ)| := by
        have h1 := abs_sub_le (k : ℝ) u (m : ℝ)
        rw [abs_sub_comm (k : ℝ) u] at h1
        exact h1
      have hdist : |(k : ℝ) - (m : ℝ)| ≤ 2 * |u - (k : ℝ)| := by nlinarith
      have hposhalf : 0 < |(k : ℝ) - (m : ℝ)| / 2 := by positivity
      calc |u - (k : ℝ)|⁻¹ = 1 / |u - (k : ℝ)| := by rw [one_div]
        _ ≤ 1 / (|(k : ℝ) - (m : ℝ)| / 2) := one_div_le_one_div_of_le hposhalf (by linarith)
        _ = 2 * |(k : ℝ) - (m : ℝ)|⁻¹ := by field_simp [hposkm.ne']
    have hstep1 : ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ ≤
        ∑ k ∈ Finset.Icc 1 M, 2 * |(k : ℝ) - (m : ℝ)|⁻¹ := by
      have h1 : ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ ≤
          ∑ k ∈ S.filter (fun k => ¬ P k), 2 * |(k : ℝ) - (m : ℝ)|⁻¹ :=
        Finset.sum_le_sum hfar_point
      have h2 : ∑ k ∈ S.filter (fun k => ¬ P k), 2 * |(k : ℝ) - (m : ℝ)|⁻¹ ≤
          ∑ k ∈ Finset.Icc 1 M, 2 * |(k : ℝ) - (m : ℝ)|⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
      exact h1.trans h2
    have h2sum : ∑ k ∈ Finset.Icc 1 M, 2 * |(k : ℝ) - (m : ℝ)|⁻¹ =
        2 * ∑ k ∈ Finset.Icc 1 M, |(k : ℝ) - (m : ℝ)|⁻¹ := by rw [Finset.mul_sum]
    have h3sum : ∑ k ∈ Finset.Icc 1 M, |(k : ℝ) - (m : ℝ)|⁻¹ ≤ 2 * (harmonic M : ℝ) :=
      sum_inv_abs_sub_le_k7q2 M m hm1 hmM
    have hharm : (harmonic M : ℝ) ≤ 1 + Real.log (2 * x) := by
      have h1 := harmonic_le_one_add_log M
      have hMpos : 0 < M := by
        dsimp [M]
        apply Nat.le_floor
        push_cast
        linarith
      have hlelog : Real.log (M : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log (by exact_mod_cast hMpos) (Nat.floor_le (by linarith))
      linarith
    calc ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹
        ≤ ∑ k ∈ Finset.Icc 1 M, 2 * |(k : ℝ) - (m : ℝ)|⁻¹ := hstep1
      _ = 2 * ∑ k ∈ Finset.Icc 1 M, |(k : ℝ) - (m : ℝ)|⁻¹ := h2sum
      _ ≤ 2 * (2 * (harmonic M : ℝ)) := mul_le_mul_of_nonneg_left h3sum (by norm_num)
      _ ≤ 2 * (2 * (1 + Real.log (2 * x))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hharm (by norm_num)) (by norm_num)
      _ = 4 * (1 + Real.log (2 * x)) := by ring
  have hlog_nonneg : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  calc ∑ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (T * |Real.log (u / k)|)))
      ≤ ∑ k ∈ S, bnd k := hsumle
    _ = ((S.filter P).card : ℝ) + R * ∑ k ∈ S.filter (fun k => ¬ P k), |u - (k : ℝ)|⁻¹ := hsplit
    _ ≤ (2 * R + 2) + R * (4 * (1 + Real.log (2 * x))) :=
        add_le_add hnear (mul_le_mul_of_nonneg_left hfar hR0)
    _ ≤ 30 * (x / T) * (1 + Real.log (2 * x)) := by
        have hxT : x / T = R / 4 := by dsimp [R]; field_simp [hTpos.ne']
        rw [hxT]
        nlinarith [hR2, hlog_nonneg]

theorem perronI_error_bound_k7q2 {y T : ℝ} (hy : 0 < y) (hy2 : y ≤ 2) (hT : 1 ≤ T) :
    ‖LeanLab.DERZ1997.Decomp1529b.perronI y (1 / 2 : ℝ) T - (if (1 : ℝ) < y then (1 : ℂ) else 0)‖ ≤
      2 * (if y = 1 then (1 : ℝ) else min 1 (1 / (T * |Real.log y|))) := by
  have hTpos : 0 < T := by linarith
  have hyhalf : y ^ (1 / 2 : ℝ) ≤ 2 := by
    have h1 : y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hy.le hy2 (by norm_num)
    have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one _
    exact h1.trans h2
  by_cases hy1 : y = 1
  · subst y
    rw [if_neg (lt_irrefl (1 : ℝ)), sub_zero, if_pos rfl]
    have h := LeanLab.DERZ1997.Perron136.perron_norm_small_k7q2 (y := 1) (c := 1 / 2) (T := T)
      one_pos (by norm_num) hTpos (by simp)
    have h' : ‖LeanLab.DERZ1997.Decomp1529b.perronI 1 (1 / 2) T‖ ≤ 1 := by
      simpa using h
    linarith [norm_nonneg (LeanLab.DERZ1997.Decomp1529b.perronI 1 (1 / 2) T)]
  · have hlog_ne : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
    have hposabs : 0 < |Real.log y| := abs_pos.mpr hlog_ne
    have hmin0 : 0 ≤ min 1 (1 / (T * |Real.log y|)) := by
      apply le_min (by norm_num)
      apply one_div_nonneg.mpr
      positivity
    rw [if_neg hy1]
    by_cases hlarge : 1 ≤ T * |Real.log y|
    · by_cases hygt : 1 < y
      · rw [if_pos hygt]
        have hlogpos : 0 < Real.log y := Real.log_pos hygt
        have hlg : 1 ≤ T * Real.log y := by
          have habs := abs_of_pos hlogpos
          rw [habs] at hlarge
          exact hlarge
        have h := LeanLab.DERZ1997.Perron136.perron_gt_one_large_k7q2 (c := 1 / 2) hygt (by norm_num) hTpos hlg
        have hb : y ^ (1 / 2 : ℝ) * min 1 (1 / (T * |Real.log y|)) ≤
            2 * min 1 (1 / (T * |Real.log y|)) :=
          mul_le_mul_of_nonneg_right hyhalf hmin0
        have hb' : y ^ (1 / 2 : ℝ) * min 1 (1 / (T * Real.log y)) ≤
            2 * min 1 (1 / (T * Real.log y)) := by
          simpa only [abs_of_pos hlogpos] using hb
        simpa only [abs_of_pos hlogpos] using h.trans hb' 
      · have hylt : y < 1 := lt_of_le_of_ne (le_of_not_gt hygt) hy1
        rw [if_neg hygt]
        have h := LeanLab.DERZ1997.Perron136.perron_lt_one_large_k7q2 (c := 1 / 2) hy hylt (by norm_num) hTpos hlarge
        have hb : y ^ (1 / 2 : ℝ) * min 1 (1 / (T * |Real.log y|)) ≤
            2 * min 1 (1 / (T * |Real.log y|)) :=
          mul_le_mul_of_nonneg_right hyhalf hmin0
        simpa only [sub_zero] using h.trans hb
    · have hsmall : T * |Real.log y| ≤ 1 := le_of_lt (lt_of_not_ge hlarge)
      have hmin_eq : min 1 (1 / (T * |Real.log y|)) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ (mul_pos hTpos hposabs)]
        nlinarith
      rw [hmin_eq]
      by_cases hygt : 1 < y
      · rw [if_pos hygt]
        have hlogpos : 0 < Real.log y := Real.log_pos hygt
        have hsmall' : T * Real.log y ≤ 1 := by
          have habs := abs_of_pos hlogpos
          rw [habs] at hsmall
          exact hsmall
        have h := LeanLab.DERZ1997.Perron136.perron_gt_one_small_k7q2 (c := 1 / 2) hygt (by norm_num) hTpos hsmall'
        exact h.trans (by nlinarith)
      · have hylt : y < 1 := lt_of_le_of_ne (le_of_not_gt hygt) hy1
        rw [if_neg hygt]
        have h := LeanLab.DERZ1997.Perron136.perron_norm_small_k7q2 (c := 1 / 2) hy (by norm_num) hTpos hsmall
        simpa only [sub_zero] using h.trans (by nlinarith)

theorem sum_range_convert_complex_k7q2 {x y : ℝ} (hx : 3 ≤ x) (hy0 : 0 ≤ y)
    (hyw : y ≤ x / 2) (f : ℕ → ℂ) :
    (∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, f k)
      = ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, f k *
          ((if (k : ℝ) ≤ x then (1 : ℂ) else 0) - (if (k : ℝ) ≤ x - y then (1 : ℂ) else 0)) := by
  have hsub : Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊ ⊆ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
    have h3 : ⌊x / 2⌋₊ ≤ ⌊x - y⌋₊ := Nat.floor_mono (by linarith)
    have h4 : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hx0 : (0 : ℝ) < x := by linarith
  have hxy0 : (0 : ℝ) ≤ x - y := by linarith
  have hiff1 : ∀ k : ℕ, ((k : ℝ) ≤ x ↔ k ≤ ⌊x⌋₊) := by
    intro k
    constructor
    · intro h; exact Nat.le_floor h
    · intro h
      exact (by exact_mod_cast h : (k : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx0.le)
  have hiff2 : ∀ k : ℕ, ((k : ℝ) ≤ x - y ↔ k ≤ ⌊x - y⌋₊) := by
    intro k
    constructor
    · intro h; exact Nat.le_floor h
    · intro h
      exact (by exact_mod_cast h : (k : ℝ) ≤ (⌊x - y⌋₊ : ℝ)).trans (Nat.floor_le hxy0)
  have hpt : ∀ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      f k * ((if (k : ℝ) ≤ x then (1 : ℂ) else 0) - (if (k : ℝ) ≤ x - y then (1 : ℂ) else 0)) =
        (if k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊ then f k else 0) := by
    intro k hk
    by_cases hmem : k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊
    · have h1 : (k : ℝ) ≤ x := (hiff1 k).mpr (Finset.mem_Ioc.mp hmem).2
      have h2 : ¬ (k : ℝ) ≤ x - y := by
        have hgt : ⌊x - y⌋₊ < k := (Finset.mem_Ioc.mp hmem).1
        have hlt : x - y < (⌊x - y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x - y)
        have hcast : (⌊x - y⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊x - y⌋₊ + 1 ≤ k by omega)
        linarith
      rw [if_pos hmem]
      simp [h1, h2]
    · rw [if_neg hmem]
      by_cases h1 : (k : ℝ) ≤ x
      · have h2 : (k : ℝ) ≤ x - y := by
          by_contra h2
          apply hmem
          rw [Finset.mem_Ioc]
          constructor
          · have hk1 : k ≤ ⌊x⌋₊ := (hiff1 k).mp h1
            by_contra hcon
            have hle : k ≤ ⌊x - y⌋₊ := by omega
            exact h2 ((hiff2 k).mpr hle)
          · exact (hiff1 k).mp h1
        simp [h1, h2]
      · have h2 : ¬ (k : ℝ) ≤ x - y := by linarith
        simp [h1, h2]
  rw [Finset.sum_congr rfl hpt, ← Finset.sum_filter]
  congr 1
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

theorem sum_perronI_eq_integral_k7q2 (c : ℝ → ℕ → ℂ) (x u T : ℝ)
    (hx : 2 ≤ x) (hu : 0 < u) (hT : 0 < T) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        c x k * χ (k : ZMod q) *
          LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) T
      = (1 / (2 * Real.pi) : ℂ) *
        ∫ t in (-T)..T,
          (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) *
            (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t := by
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let N : ℂ := 1 / (2 * Real.pi)
  have hhalf : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hhalf_ne : ∀ t : ℝ, ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t ≠ 0 := by
    intro t ht
    have hre := congrArg Complex.re ht
    simp at hre
  have hcont_f : ∀ k ∈ S, Continuous (fun t : ℝ =>
      c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := by
    intro k hk
    have hk1 : 1 ≤ k := by
      have hfloor : 1 ≤ ⌊x / 2⌋₊ := by apply Nat.le_floor; push_cast; linarith
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hbase : ((u / (k : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (div_pos hu hkpos).ne'
    have h1 : Continuous (fun t : ℝ => ((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) :=
      hhalf.const_cpow (Or.inl hbase)
    have h2 : Continuous (fun t : ℝ => ((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
      refine h1.div hhalf ?_
      intro t
      exact hhalf_ne t
    exact continuous_const.mul h2
  have hperron : ∀ k ∈ S,
      LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) T =
        N * ∫ t in (-T)..T, (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
    intro k hk
    unfold LeanLab.DERZ1997.Decomp1529b.perronI
    dsimp only [N]
    apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
    apply intervalIntegral.integral_congr
    intro t ht
    have hhh : (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) = ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t := by
      dsimp only
      push_cast
      ring
    change (((u / (k : ℝ) : ℝ) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
      (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (((u / (k : ℝ) : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)
    rw [hhh]
  have hstep1 : ∑ k ∈ S, c x k * χ (k : ZMod q) *
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) T =
      ∑ k ∈ S, N * ∫ t in (-T)..T,
        c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hperron k hk]
    have hc := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (a := -T) (b := T)
      (c x k * χ (k : ZMod q)) (fun t : ℝ => (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))
    calc c x k * χ (k : ZMod q) *
          (N * ∫ t in (-T)..T, (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))
        = N * ((c x k * χ (k : ZMod q)) * ∫ t in (-T)..T, (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := by ring
      _ = N * ∫ t in (-T)..T, c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
          rw [hc]
  have hstep2 : ∑ k ∈ S, N * ∫ t in (-T)..T,
        c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) =
      N * ∫ t in (-T)..T, ∑ k ∈ S,
        c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [← intervalIntegral.integral_finsetSum]
    intro k hk
    exact (hcont_f k hk).intervalIntegrable _ _
  have hpoint : ∀ t : ℝ, (∑ k ∈ S,
        c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) =
      (∑ n ∈ S, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) * ((u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
    intro t
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 : 1 ≤ k := by
      have hfloor : 1 ≤ ⌊x / 2⌋₊ := by apply Nat.le_floor; push_cast; linarith
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hcast : ((u / (k : ℝ) : ℝ) : ℂ) = (u : ℂ) / ((k : ℝ) : ℂ) := by push_cast; rfl
    have hdiv := Complex.div_cpow_ofReal_nonneg hu.le (by positivity : (0 : ℝ) ≤ (k : ℝ)) (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)
    have hkcast : ((k : ℝ) : ℂ) = (k : ℂ) := by push_cast; rfl
    have hkne : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hpowne : (k : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) ≠ 0 :=
      Complex.cpow_ne_zero_iff_of_exponent_ne_zero (hhalf_ne t) |>.mpr hkne
    rw [hcast, hdiv, hkcast, Complex.cpow_neg]
    field_simp [hhalf_ne t, hpowne]
  rw [hstep1, hstep2]
  apply congrArg (fun z : ℂ => N * z)
  apply intervalIntegral.integral_congr
  intro t ht
  change (∑ k ∈ S, c x k * χ (k : ZMod q) * (((u / (k : ℝ) : ℝ) : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) =
      (∑ n ∈ S, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) * (u : ℂ) ^ ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t
  rw [mul_div_assoc]
  simpa only [S] using hpoint t

theorem integral_window_diff_k7q2 (F : ℝ → ℂ) (hF : Continuous F) {u v T : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hT : 0 < T) :
    (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T)..T, F t * (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) -
      (1 / (2 * Real.pi) : ℂ) *
        (∫ t in (-T)..T, F t * (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) =
    (1 / (2 * Real.pi) : ℂ) *
      (∫ t in (-T)..T, F t * (((u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) - (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := by
  have hhalf : Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by fun_prop
  have hhalf_ne : ∀ t : ℝ, ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t ≠ 0 := by
    intro t ht
    have hre := congrArg Complex.re ht
    simp at hre
  have hcont (u : ℝ) (hu : 0 < u) :
      Continuous (fun t : ℝ => F t * (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
    have hbase : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have h1 : Continuous (fun t : ℝ => (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := hhalf.const_cpow (Or.inl hbase)
    have h2 : Continuous (fun t : ℝ => F t * (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) := by
      refine (hF.mul h1).div hhalf ?_
      intro t
      exact hhalf_ne t
    exact h2
  have hi1 : IntervalIntegrable (fun t : ℝ => F t * (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)
      MeasureTheory.volume (-T) T := (hcont u hu).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => F t * (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)
      MeasureTheory.volume (-T) T := (hcont v hv).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun t : ℝ =>
      F t * (((u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) - (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))
      MeasureTheory.volume (-T) T := by
    have hbaseu : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hbasev : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have h1 : Continuous (fun t : ℝ => (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := hhalf.const_cpow (Or.inl hbaseu)
    have h2 : Continuous (fun t : ℝ => (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := hhalf.const_cpow (Or.inl hbasev)
    have h3 : Continuous (fun t : ℝ => F t * (((u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) - (v : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t)) := by
      refine (hF.mul ((h1.sub h2).div hhalf ?_))
      intro t
      exact hhalf_ne t
    exact h3.intervalIntegrable _ _
  rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  ring

theorem perron_prefix_error_k7q2 (B ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1 / 8)
    (c : ℝ → ℕ → ℂ) (hc : ∀ x k, ‖c x k‖ ≤ ((fun n : ℕ => (ArithmeticFunction.sigma 0 n : ℝ))) k ^ B) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (u : ℝ), x / 2 ≤ u → u ≤ x →
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          c x k * χ (k : ZMod q) * (if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t in (-(((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))..(((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x),
            (∑ n ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) *
              (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t‖ ≤ C * x ^ (0.55 + 11 * ε / 12) := by
  obtain ⟨D, hD, hDbound⟩ := coeff_subpoly_k7q2 B (ε / 8) (by positivity)
  let C : ℝ := 60 * D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hα : 0 < 0.45 - 2 * ε / 3 := by linarith
  have hα1 : 0.45 - 2 * ε / 3 ≤ 1 := by linarith
  have hevT2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x :=
    (tendsto_rpow_atTop hα).eventually (Filter.eventually_ge_atTop 2)
  have hevTx : ∀ᶠ x : ℝ in Filter.atTop, ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x ≤ x := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    change x ^ (0.45 - 2 * ε / 3) ≤ x
    exact (Real.rpow_le_rpow_of_exponent_le hx1 hα1).trans_eq (Real.rpow_one x)
  have hevlog : ∀ᶠ x : ℝ in Filter.atTop, 1 + Real.log (2 * x) ≤ x ^ (ε / 8) := by
    have hε8 : 0 < ε / 8 := by positivity
    have h1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ x ^ (ε / 8) / 2 := by
      have hL := (isLittleO_log_rpow_rpow_atTop 1 hε8).def (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [hL, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hx2
      rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hx2),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx1
      calc Real.log x ≤ (1 / 2 : ℝ) * x ^ (ε / 8) := hx1
        _ = x ^ (ε / 8) / 2 := by ring
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * (1 + Real.log 2) ≤ x ^ (ε / 8) :=
      (tendsto_rpow_atTop hε8).eventually (Filter.eventually_ge_atTop (2 * (1 + Real.log 2)))
    filter_upwards [h1, h2, Filter.eventually_ge_atTop (1 : ℝ)] with x hx1 hx2 hx3
    have hx0 : (0 : ℝ) < x := by linarith
    have hlog : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) (by linarith)
    rw [hlog]
    nlinarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (3 : ℝ)).and (hevT2.and (hevTx.and (hevlog.and
      (Filter.eventually_ge_atTop (1 : ℝ))))))
  refine ⟨C, X, hC, ?_⟩
  intro x hx q _ χ u hu0 hu1
  obtain ⟨hx3, hT2, hTx, hlogx, hx1⟩ := hX x hx
  have hx0 : 0 < x := by linarith
  have hTpos : 0 < ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x := by linarith
  let S := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  have hperr : ∀ k ∈ S,
      ‖c x k * χ (k : ZMod q) * ((if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))‖ ≤
      (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) := by
    intro k hk
    have hfloor : 1 ≤ ⌊x / 2⌋₊ := by apply Nat.le_floor; push_cast; linarith
    have hk1 : 1 ≤ k := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    have hk2 : (k : ℝ) ≤ 2 * x := by
      have hh := (Finset.mem_Ioc.mp hk).2
      have hcast : (k : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hh
      exact hcast.trans (Nat.floor_le (by linarith))
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hkxhalf : x / 2 < (k : ℝ) := by
      have hh := (Finset.mem_Ioc.mp hk).1
      have h1 : (⌊x / 2⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show ⌊x / 2⌋₊ + 1 ≤ k by omega)
      have h2 : x / 2 < (⌊x / 2⌋₊ : ℝ) + 1 := by
        have := Nat.lt_floor_add_one (x / 2)
        linarith
      linarith
    have hcb : ‖c x k * χ (k : ZMod q)‖ ≤ D * x ^ (ε / 8) := by
      have h1 : ‖c x k * χ (k : ZMod q)‖ ≤ ‖c x k‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
      exact h1.trans ((hc x k).trans (hDbound x hx1 k hk1 hk2))
    have hypos : 0 < u / (k : ℝ) := div_pos (by linarith) hkpos
    have hy2 : u / (k : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hkpos]
      nlinarith
    have hperrI := perronI_error_bound_k7q2 hypos hy2 (by linarith : (1 : ℝ) ≤ ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)
    have hy_eq_one : (u / (k : ℝ) = 1) ↔ ((k : ℝ) = u) := by
      constructor
      · intro h; field_simp [hkpos.ne'] at h; linarith
      · intro h; field_simp [hkpos.ne']; linarith
    have hw_eq : (if u / (k : ℝ) = 1 then (1 : ℝ) else min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) =
        (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) := by
      apply if_congr hy_eq_one rfl rfl
    have hterm : ‖(if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)‖ ≤
        2 * (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) := by
      by_cases hle : (k : ℝ) ≤ u
      · by_cases heq : (k : ℝ) = u
        · have hy1 : u / (k : ℝ) = 1 := hy_eq_one.mpr heq
          rw [if_pos hle, if_pos heq, hy1]
          have h1 := LeanLab.DERZ1997.Perron136.perron_norm_small_k7q2 (y := 1) (c := 1 / 2)
            (T := ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) one_pos (by norm_num) hTpos (by simp)
          have h1' : ‖LeanLab.DERZ1997.Decomp1529b.perronI 1 (1 / 2) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)‖ ≤ 1 := by
            simpa using h1
          calc ‖(1 : ℂ) - LeanLab.DERZ1997.Decomp1529b.perronI 1 (1 / 2) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)‖
              ≤ ‖(1 : ℂ)‖ + ‖LeanLab.DERZ1997.Decomp1529b.perronI 1 (1 / 2) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (by norm_num) h1'
            _ = 2 * 1 := by norm_num
        · have hlt : (k : ℝ) < u := lt_of_le_of_ne hle heq
          have hygt : (1 : ℝ) < u / (k : ℝ) := (one_lt_div hkpos).mpr hlt
          rw [if_pos hle, if_neg heq]
          have h := hperrI
          rw [if_pos hygt, hw_eq, if_neg heq] at h
          rw [norm_sub_rev]
          exact h
      · have hle' : u < (k : ℝ) := lt_of_not_ge hle
        have hy_lt_one : u / (k : ℝ) < 1 := (div_lt_one hkpos).mpr hle'
        have hne : (k : ℝ) ≠ u := by linarith
        rw [if_neg hle, if_neg hne]
        have h := hperrI
        have hnotgt : ¬ (1 : ℝ) < u / (k : ℝ) := not_lt.mpr hy_lt_one.le
        rw [if_neg hnotgt, hw_eq, if_neg hne] at h
        simpa only [zero_sub, norm_neg, sub_zero] using h
    rw [norm_mul]
    exact mul_le_mul hcb hterm (norm_nonneg _) (by positivity)
  have hsum_err : ‖∑ k ∈ S, c x k * χ (k : ZMod q) * ((if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))‖ ≤
      ∑ k ∈ S, (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum hperr)
  have hrew : (∑ k ∈ S, c x k * χ (k : ZMod q) * (if (k : ℝ) ≤ u then (1 : ℂ) else 0)) -
        (1 / (2 * Real.pi) : ℂ) *
          ∫ t in (-(((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))..(((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x),
            (∑ n ∈ S, c x n * χ (n : ZMod q) * (n : ℂ) ^ (-(((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t))) * (u : ℂ) ^ (((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t) / ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * Complex.I)) t =
      ∑ k ∈ S, c x k * χ (k : ZMod q) * ((if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x)) := by
    have hid := (sum_perronI_eq_integral_k7q2 c x u (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) (by linarith) (by linarith) hTpos
      (q := q) χ).symm
    dsimp only [S]
    rw [hid, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hwsum := perron_weight_sum_k7q2 x u (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) hx3 hu0 hu1 hT2 hTx
  have hsum_weight : ∀ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else
      min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) =
      (if (k : ℝ) = u then (1 : ℝ) else min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) := fun _ _ => rfl
  have hsumcalc : ∑ k ∈ S, (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) =
      2 * D * x ^ (ε / 8) * (∑ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) := by
    have h1 : ∀ k ∈ S, (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) =
        (2 * D * x ^ (ε / 8)) * (if (k : ℝ) = u then (1 : ℝ) else
        min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) := by
      intro k hk; ring
    calc ∑ k ∈ S, (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
          min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))))
        = ∑ k ∈ S, (2 * D * x ^ (ε / 8)) * (if (k : ℝ) = u then (1 : ℝ) else
          min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|))) := Finset.sum_congr rfl h1
      _ = 2 * D * x ^ (ε / 8) * (∑ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else
          min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) := by rw [Finset.mul_sum]
  have hTxpow : x / ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x = x ^ (0.55 + 2 * ε / 3) := by
    change x / x ^ (0.45 - 2 * ε / 3) = x ^ (0.55 + 2 * ε / 3)
    have hTne : x ^ (0.45 - 2 * ε / 3) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
    rw [div_eq_iff hTne]
    rw [← Real.rpow_add hx0]
    have hexp : 0.55 + 2 * ε / 3 + (0.45 - 2 * ε / 3) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hfactor : x ^ (ε / 8) * (x / ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) * (1 + Real.log (2 * x)) ≤ x ^ (0.55 + 11 * ε / 12) := by
    rw [hTxpow]
    have hprod : x ^ (ε / 8) * x ^ (0.55 + 2 * ε / 3) * (1 + Real.log (2 * x)) ≤
        x ^ (ε / 8) * x ^ (0.55 + 2 * ε / 3) * x ^ (ε / 8) := by
      apply mul_le_mul_of_nonneg_left hlogx
      positivity
    calc x ^ (ε / 8) * x ^ (0.55 + 2 * ε / 3) * (1 + Real.log (2 * x))
        ≤ x ^ (ε / 8) * x ^ (0.55 + 2 * ε / 3) * x ^ (ε / 8) := hprod
      _ = x ^ ((ε / 8) + (0.55 + 2 * ε / 3) + (ε / 8)) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      _ = x ^ (0.55 + 11 * ε / 12) := by
          congr 1
          ring
  have hboundall : ‖∑ k ∈ S, c x k * χ (k : ZMod q) * ((if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
        LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))‖ ≤
      C * x ^ (0.55 + 11 * ε / 12) := by
    calc ‖∑ k ∈ S, c x k * χ (k : ZMod q) * ((if (k : ℝ) ≤ u then (1 : ℂ) else 0) -
          LeanLab.DERZ1997.Decomp1529b.perronI (u / (k : ℝ)) (1 / 2 : ℝ) (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x))‖
        ≤ ∑ k ∈ S, (D * x ^ (ε / 8)) * (2 * (if (k : ℝ) = u then (1 : ℝ) else
            min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) := hsum_err
      _ = 2 * D * x ^ (ε / 8) * (∑ k ∈ S, (if (k : ℝ) = u then (1 : ℝ) else
            min 1 (1 / (((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x * |Real.log (u / k)|)))) := hsumcalc
      _ ≤ 2 * D * x ^ (ε / 8) * (30 * (x / ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) * (1 + Real.log (2 * x))) := by
          apply mul_le_mul_of_nonneg_left hwsum
          positivity
      _ = 60 * D * (x ^ (ε / 8) * (x / ((fun ε x : ℝ => x ^ (0.45 - 2 * ε / 3))) ε x) * (1 + Real.log (2 * x))) := by ring
      _ ≤ 60 * D * x ^ (0.55 + 11 * ε / 12) := by
          apply mul_le_mul_of_nonneg_left hfactor
          positivity
      _ = C * x ^ (0.55 + 11 * ε / 12) := by dsimp [C]
  rw [hrew]
  exact hboundall



end LeanLab.BakerHarmanPintz1997
