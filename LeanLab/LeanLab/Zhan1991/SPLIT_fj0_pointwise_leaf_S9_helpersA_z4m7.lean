/-
Helpers toward Zhan1991/SPLIT_fj0_moment_S9 `fj0_pointwise_leaf_S9`.
Transplanted Perron kernel and summation estimates (from the private helpers of
SPLIT_theorem2_1122.lean, statements untouched except private renaming), plus the
pointwise lemma development for the dyadic block.
AI-written Lean code. Checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.SPLIT_prop1_311_S9
import LeanLab.PNTPort.DirichletZF.Growth

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory
open Filter

noncomputable section

section PerronKernelHelpers

open Complex Filter Topology Set MeasureTheory

theorem jint_bound_two_z4m7 (y : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) (T : ℝ) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - (if 1 < y then 1 else 0)‖ ≤ y ^ 2 / (Real.pi * T * |Real.log y|) := by
  let F : ℂ → ℂ := fun s => (y : ℂ) ^ s / s
  let H : ℝ → ℝ → ℝ → ℂ := fun a b v => ∫ σ in a..b, F ((σ : ℂ) + v * I)
  let V : ℝ → ℂ := fun a => ∫ t in (-T)..T, F ((a : ℂ) + t * I)
  have hF : ∀ s : ℂ, s ≠ 0 → AnalyticAt ℂ F s := by
    intro s hs
    exact (LeanLab.PNTPort.ExplicitPsi1.analyticAt_xpow hy s).div analyticAt_id hs
  have hn : ∀ σ v : ℝ, |v| = T → ‖F ((σ : ℂ) + v * I)‖ ≤ y ^ σ / T := by
    intro σ v hv
    dsimp [F]
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    have hd : T ≤ ‖(σ : ℂ) + v * I‖ := by
      have hh := Complex.abs_im_le_norm ((σ : ℂ) + v * I)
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
        uIoo_of_le (by linarith : -T ≤ T), Set.mem_Ioo]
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
      rw [integral_mul_const]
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
      rw [integral_mul_const]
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
        have h := Complex.abs_re_le_norm ((a : ℂ) + t * I)
        have hre : ((a : ℂ) + t * I).re = a := by simp
        rw [hre] at h
        exact ha.trans h
      dsimp [F]
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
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
  have hpK : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) = c * I * V 2 := by
    have hX : (∫ t in (-T)..T, (y : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) /
        (((2 : ℝ) : ℂ) + t * I)) = V 2 := by
      simp only [V]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [F]
    rw [hcI, hX, one_div]
    push_cast
    try ring
  let D : ℝ := y ^ 2 / (T * |Real.log y|)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  rcases lt_or_gt_of_ne hy1 with hyy | hyy
  · simp only [not_lt.mpr hyy.le, ↓reduceIte, sub_zero]
    have hl : Real.log y < 0 := Real.log_neg hy hyy
    have hhs : ∀ b : ℝ, 2 ≤ b → ∀ v : ℝ, |v| = T → ‖H 2 b v‖ ≤ D := by
      intro b hb v hv
      simpa [D, abs_of_neg hl] using hhr b hb hyy v hv
    have hbound : ∀ n : ℕ, ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I))‖ ≤ (2 * T * y ^ ((n : ℝ) + 3) + 2 * D) / (2 * Real.pi) := by
      intro n
      let b : ℝ := n + 3
      have hb : 2 ≤ b := by dsimp [b]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectR b hb
      have hId : c * (H 2 b (-T) - H 2 b T + I * V b - I * V 2) = 0 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) = c * (H 2 b (-T) - H 2 b T + I * V b) := by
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
    have hbound : ∀ n : ℕ, ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ (2 * T * y ^ (-((n : ℝ) + 1)) + 2 * D) / (2 * Real.pi) := by
      intro n
      let a : ℝ := -((n : ℝ) + 1)
      have ha : a < 0 := by dsimp [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
      have hId := hrectL a ha
      have hId : c * (H a 2 (-T) - H a 2 T + I * V 2 - I * V a) = 1 := by
        simpa only [RectangleIntegral', RectangleIntegral, HIntegral, VIntegral,
          smul_eq_mul, one_div, c, H, V] using hId
      have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) - 1 = c * (I * V a - H a 2 (-T) + H a 2 T) := by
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




theorem jint_rescale_z4m7 {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) :
    (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (  (1 / (2 * π) : ℂ) * ∫ t in (-(((T / (c / 2)) : ℝ)))..(((T / (c / 2)) : ℝ)), ((((y ^ (c / 2)) : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) := by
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
  change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) =
    (1 / (2 * Real.pi) : ℂ) * ∫ u : ℝ in (-(T / a))..(T / a),
      (z : ℂ) ^ ((2 : ℂ) + u * I) / ((2 : ℂ) + u * I)
  rw [← neg_div, heq]

theorem jint_remainder_bound_z4m7 {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c)
    (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - (if 1 < y then 1 else 0)‖ ≤
      y ^ c / (Real.pi * T * |Real.log y|) := by
  have hscale : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (  (1 / (2 * π) : ℂ) * ∫ t in (-(((T / (c / 2)) : ℝ)))..(((T / (c / 2)) : ℝ)), ((((y ^ (c / 2)) : ℝ)) : ℂ) ^ ((((2 : ℝ)) : ℂ) + t * Complex.I) / ((((2 : ℝ)) : ℂ) + t * Complex.I)) := jint_rescale_z4m7 hy hc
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
  have h := jint_bound_two_z4m7 z hz hz1 (T / a) (div_pos hT ha)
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


theorem jint_at_one_z4m7 {c T : ℝ} (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2‖ ≤ c / T := by
  have hn : ∀ t : ℝ, (c : ℂ) + t * I ≠ 0 := by
    intro t h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hcont : Continuous (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * I)) := by
    exact continuous_const.div (by fun_prop) hn
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + t * I))
      MeasureTheory.volume (-T) T := hcont.intervalIntegrable (-T) T
  have hre : (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + t * I)).re =
      2 * Real.arctan (T / c) := by
    calc
      _ = ∫ t : ℝ in (-T)..T, ((1 : ℂ) / ((c : ℂ) + t * I)).re :=
        (Complex.reCLM.intervalIntegral_comp_comm hint).symm
      _ = ∫ t : ℝ in (-T)..T, c / (c ^ 2 + t ^ 2) := by
        congr 1
        funext t
        simp [Complex.div_re, Complex.normSq_apply, pow_two]
      _ = _ := by rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg]; ring
  have him : (∫ t : ℝ in (-T)..T, (1 : ℂ) / ((c : ℂ) + t * I)).im = 0 := by
    calc
      _ = ∫ t : ℝ in (-T)..T, ((1 : ℂ) / ((c : ℂ) + t * I)).im :=
        (Complex.imCLM.intervalIntegral_comp_comm hint).symm
      _ = ∫ t : ℝ in (-T)..T, -(t / (c ^ 2 + t ^ 2)) := by
        congr 1
        funext t
        simp [Complex.div_im, Complex.normSq_apply, pow_two, neg_div]
      _ = _ := by
        rw [intervalIntegral.integral_neg, integral_id_div_sq_add_sq hc.ne']
        simp
  have hval : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = ((Real.arctan (T / c) / Real.pi : ℝ) : ℂ) := by
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have hfac : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [hfac]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, sub_zero, hre]
      ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_mul, add_zero, him]
  have hdiff : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2 = ((Real.arctan (T / c) / Real.pi - 1 / 2 : ℝ) : ℂ) := by
    rw [hval]
    push_cast
    rfl
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
  have hupper : Real.arctan (T / c) / Real.pi ≤ 1 / 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (T / c)]
  rw [abs_of_nonpos (by linarith)]
  have hinv : Real.arctan (c / T) = Real.pi / 2 - Real.arctan (T / c) := by
    simpa only [inv_div] using Real.arctan_inv_of_pos (div_pos hT hc)
  have heq : -(Real.arctan (T / c) / Real.pi - 1 / 2) = Real.arctan (c / T) / Real.pi := by
    rw [hinv]
    field_simp
    ring
  rw [heq]
  exact (div_le_div_of_nonneg_right (Real.arctan_le_self (by positivity))
    Real.pi_pos.le).trans (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))


theorem jint_gt_one_large_z4m7 {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hlarge : 1 ≤ T * Real.log y) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c * min 1 (1 / (T * Real.log y)) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hd : 0 < T * Real.log y := mul_pos hT hlog
  have h := jint_remainder_bound_z4m7 (c := c) (T := T) hy0 (ne_of_gt hy) hc hT
  simp only [hy, ite_true, abs_of_pos hlog] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * Real.log y) = (y ^ c / (T * Real.log y)) / Real.pi := by ring
    _ ≤ y ^ c / (T * Real.log y) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring

theorem jint_lt_one_large_z4m7 {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c)
    (hT : 0 < T) (hlarge : 1 ≤ T * |Real.log y|) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy0 (ne_of_lt hy))
  have hd : 0 < T * |Real.log y| := mul_pos hT hlog
  have h := jint_remainder_bound_z4m7 (c := c) (T := T) hy0 (ne_of_lt hy) hc hT
  simp only [not_lt_of_ge hy.le, ite_false, sub_zero] at h
  refine h.trans ?_
  rw [min_eq_right ((div_le_one hd).mpr hlarge)]
  calc
    y ^ c / (Real.pi * T * |Real.log y|) = (y ^ c / (T * |Real.log y|)) / Real.pi := by ring
    _ ≤ y ^ c / (T * |Real.log y|) := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
    _ = _ := by ring

theorem jint_norm_small_z4m7 {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * |Real.log y| ≤ 1) : ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c := by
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
  have hint : IntervalIntegrable f MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable (-T) T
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
  change ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in (-T)..T, f t‖ ≤ _
  rw [hJ, hfac, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (show 0 < (1 / (2 * Real.pi) : ℝ) by positivity)]
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  exact hR.trans (mul_le_mul_of_nonneg_left (by linarith [Real.pi_gt_three]) hyp.le)

theorem jint_gt_one_small_z4m7 {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * Real.log y ≤ 1) : ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c := by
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
  have hint : IntervalIntegrable f MeasureTheory.volume (-T) T :=
    hcont.intervalIntegrable (-T) T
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
  have hval : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) = (((1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re : ℝ) : ℂ) := by
    change (1 / (2 * Real.pi) : ℂ) * (∫ t in (-T)..T, f t) = _
    rw [hJ, hfac, Complex.ofReal_mul]
  let R : ℝ := (1 / (2 * Real.pi)) * ∫ t in (-T)..T, (f t).re
  have hR0 : 0 ≤ R := mul_nonneg (by positivity) hnonneg
  have hnorm := jint_norm_small_z4m7 hy0 hc hT (by simpa only [abs_of_pos hlog] using hsmall)
  have hR : R ≤ y ^ c := by
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0] at hnorm
    exact hnorm
  have hy1 : 1 ≤ y ^ c := Real.one_le_rpow hy.le hc.le
  have hdiff : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 = ((R - 1 : ℝ) : ℂ) := by
    rw [hval]
    dsimp [R]
    push_cast
    rfl
  rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

theorem jint_gt_one_z4m7 {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1‖ ≤ y ^ c * min 1 (1 / (T * Real.log y)) := by
  by_cases hlarge : 1 ≤ T * Real.log y
  · exact jint_gt_one_large_z4m7 hy hc hT hlarge
  · have hs : T * Real.log y ≤ 1 := (lt_of_not_ge hlarge).le
    have hd : 0 < T * Real.log y := mul_pos hT (Real.log_pos hy)
    rw [min_eq_left ((one_le_div hd).mpr hs), mul_one]
    exact jint_gt_one_small_z4m7 hy hc hT hs

theorem jint_lt_one_z4m7 {y c T : ℝ} (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖(  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := by
  by_cases hlarge : 1 ≤ T * |Real.log y|
  · exact jint_lt_one_large_z4m7 hy0 hy hc hT hlarge
  · have hs : T * |Real.log y| ≤ 1 := (lt_of_not_ge hlarge).le
    have hd : 0 < T * |Real.log y| := mul_pos hT
      (abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy0 (ne_of_lt hy)))
    rw [min_eq_left ((one_le_div hd).mpr hs), mul_one]
    exact jint_norm_small_z4m7 hy0 hc hT hs


theorem perron_single_leaf_pt_z4m7 : ∀ c T y : ℝ, 0 < c → 0 < T → 0 < y →
    ‖( if 1 ≤ ((y : ℝ)) then 1 else 0) - (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((y : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I))‖ ≤ (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) := by
  intro c T y hc hT hy
  rw [norm_sub_rev]
  rcases lt_trichotomy y 1 with hy1 | hy1 | hy1
  · have hHs : ( if 1 ≤ ((y : ℝ)) then (1:ℂ) else 0) = 0 := by
      rw [if_neg (not_le.mpr hy1)]
    have hB : (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) = 2 * y ^ c * min 1 (1 / (T * |Real.log y|)) := by
      rw [if_neg (ne_of_lt hy1)]
    rw [hHs, hB, sub_zero]
    refine (jint_lt_one_z4m7 hy hy1 hc hT).trans ?_
    have hmin : 0 ≤ min 1 (1 / (T * |Real.log y|)) :=
      le_min zero_le_one (by positivity)
    have hyc : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
    have h0 : 0 ≤ y ^ c * min 1 (1 / (T * |Real.log y|)) := mul_nonneg hyc hmin
    nlinarith [h0]
  · subst hy1
    have hHs : ( if 1 ≤ ((1 : ℝ)) then (1:ℂ) else 0) = 1 := by
      rw [if_pos le_rfl]
    have hB : (  if ((1 : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((1 : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((1 : ℝ))|))) = 1 / 2 + c / T := by
      rw [if_pos rfl]
    rw [hHs, hB]
    have h1 := jint_at_one_z4m7 hc hT
    have he : (  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 = ((  (1 / (2 * π) : ℂ) * ∫ t in (-((T : ℝ)))..((T : ℝ)), (((1 : ℝ)) : ℂ) ^ ((((c : ℝ)) : ℂ) + t * Complex.I) / ((((c : ℝ)) : ℂ) + t * Complex.I)) - 1 / 2) + ((1 / 2 : ℂ) - 1) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖((1 / 2 : ℂ) - 1)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) - 1 = -((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [h2]
    linarith
  · have hHs : ( if 1 ≤ ((y : ℝ)) then (1:ℂ) else 0) = 1 := by
      rw [if_pos hy1.le]
    have hlog : 0 < Real.log y := Real.log_pos hy1
    have hB : (  if ((y : ℝ)) = 1 then 1 / 2 + ((c : ℝ)) / ((T : ℝ)) else 2 * ((y : ℝ)) ^ ((c : ℝ)) * min 1 (1 / (((T : ℝ)) * |Real.log ((y : ℝ))|))) = 2 * y ^ c * min 1 (1 / (T * Real.log y)) := by
      rw [if_neg (ne_of_gt hy1), abs_of_pos hlog]
    rw [hHs, hB]
    refine (jint_gt_one_z4m7 hy1 hc hT).trans ?_
    have hmin : 0 ≤ min 1 (1 / (T * Real.log y)) :=
      le_min zero_le_one (by positivity)
    have hyc : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
    have h0 : 0 ≤ y ^ c * min 1 (1 / (T * Real.log y)) := mul_nonneg hyc hmin
    nlinarith [h0]


end PerronKernelHelpers
lemma dyad_one_le_pt_z4m7 {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 1 ≤ n := by
  unfold dyad at h
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

lemma dyad_mem_pt_z4m7 {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : x < n ∧ (n : ℝ) ≤ 2 * x := by
  unfold dyad at h
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
  have hx0 : 0 ≤ x := by
    by_contra hx
    push_neg at hx
    have h20 : ⌊2 * x⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    rw [h20] at h4
    omega
  refine ⟨by exact_mod_cast h2, ?_⟩
  have h5 : (n : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast h4
  have h6 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  linarith

lemma prod_erase_ge_pt_z4m7 {Nv : Fin 20 → ℝ} (j : Fin 20)
    (h : ∀ i, (1 / 2 : ℝ) ≤ Nv i) :
    (1 / 2 : ℝ) ^ 19 ≤ ∏ i ∈ Finset.univ.erase j, Nv i := by
  calc (1 / 2 : ℝ) ^ 19 = ∏ i ∈ Finset.univ.erase j, (1 / 2 : ℝ) := by
        rw [Finset.prod_const]
        congr 1
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i ∈ Finset.univ.erase j, Nv i :=
        Finset.prod_le_prod₀ (fun i _ => by norm_num) (fun i _ => h i)

lemma Nv_le_pt_z4m7 {N : ℕ} {Nv : Fin 20 → ℝ} (hC : Cond35 N Nv) (j : Fin 20) :
    Nv j ≤ 2 ^ 19 * (N : ℝ) := by
  have hprod_le : ∏ i, Nv i ≤ (N : ℝ) := hC.2.2.1
  have hsplit : (1 / 2 : ℝ) ^ 19 * Nv j ≤ ∏ i, Nv i := by
    rw [← Finset.prod_erase_mul Finset.univ Nv (Finset.mem_univ j)]
    exact mul_le_mul_of_nonneg_right (prod_erase_ge_pt_z4m7 j hC.1)
      (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (hC.1 j))
  have h2 : (0:ℝ) < (2:ℝ) ^ 19 := by norm_num
  have h3 : (2:ℝ) ^ 19 * (1 / 2 : ℝ) ^ 19 = 1 := by norm_num
  nlinarith [hsplit, hprod_le, h2, h3]


section PerronSumHelpers2


lemma abs_log_ge_pt_z4m7 {y : ℝ} (hy : 0 < y) : |y - 1| / (1 + y) ≤ |Real.log y| := by
  have h1 : 0 < 1 + y := by linarith
  rcases le_or_gt 1 y with h | h
  · have hlog : 0 ≤ Real.log y := Real.log_nonneg h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ y - 1), abs_of_nonneg hlog]
    have hb : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos hy
    have hdiv : 1 - y⁻¹ = (y - 1) / y := by field_simp
    rw [hdiv] at hb
    have hmono : (y - 1) / (1 + y) ≤ (y - 1) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    linarith
  · have hlog : Real.log y ≤ 0 := Real.log_nonpos hy.le h.le
    have h1y : y - 1 = -(1 - y) := by ring
    rw [h1y, abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - y), abs_of_nonpos hlog]
    have hb : 1 - (y⁻¹)⁻¹ ≤ Real.log y⁻¹ :=
      Real.one_sub_inv_le_log_of_pos (by positivity : (0:ℝ) < y⁻¹)
    rw [inv_inv, Real.log_inv] at hb
    have hle : (1 - y) / (1 + y) ≤ 1 - y := by
      rw [div_le_iff₀ h1]; nlinarith
    linarith


lemma rpow_c_le_pt_z4m7 {N : ℕ} (hN : 2 ≤ N) {y : ℝ} (hy : 0 < y) (hyN : y ≤ N) :
    y ^ (1 + 1 / Real.log N) ≤ 3 * (1 + y) := by
  have hNR : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by linarith)
  rcases le_or_gt y 1 with hy1 | hy1
  · have hle1 : y ^ (1 + 1 / Real.log N) ≤ 1 :=
      Real.rpow_le_one hy.le hy1 (by positivity)
    linarith
  · have hsplit : y ^ (1 + 1 / Real.log N) = y * y ^ (1 / Real.log N) := by
      rw [Real.rpow_add hy, Real.rpow_one]
    rw [hsplit]
    have hb : y ^ (1 / Real.log N) ≤ 3 := by
      rw [Real.rpow_def_of_pos hy]
      have hlogle : Real.log y ≤ Real.log (N:ℝ) := Real.log_le_log hy hyN
      have hexp : Real.log y * (1 / Real.log N) ≤ 1 := by
        rw [mul_one_div, div_le_one hL]; exact hlogle
      calc Real.exp (Real.log y * (1 / Real.log N)) ≤ Real.exp 1 := Real.exp_le_exp.mpr hexp
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [hb, hy1.le]


lemma min_one_div_le_pt_z4m7 {K h : ℝ} (hK : 0 < K) (hh : 0 ≤ h) :
    min 1 (K / h) ≤ 2 * K / (K + h) := by
  have hden : 0 < K + h := by linarith
  rcases eq_or_lt_of_le hh with h0 | hpos
  · rw [← h0, div_zero, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    positivity
  · rcases le_or_gt h K with hle | hlt
    · have hge : 1 ≤ K / h := by rw [le_div_iff₀ hpos]; linarith
      rw [min_eq_left hge, le_div_iff₀ hden]; linarith
    · have hlt1 : K / h < 1 := by rw [div_lt_one hpos]; exact hlt
      rw [min_eq_right hlt1.le, le_div_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith


lemma min_log_bound_pt_z4m7 {y T : ℝ} (hy : 0 < y) (hT : 0 < T) :
    min 1 (1 / (T * |Real.log y|)) ≤ 2 * (1 + y) / (1 + y + T * |y - 1|) := by
  have hge : |y - 1| / (1 + y) ≤ |Real.log y| := abs_log_ge_pt_z4m7 hy
  have hstep : 1 / (T * |Real.log y|) ≤ ((1 + y) / T) / |y - 1| := by
    rcases eq_or_lt_of_le (abs_nonneg (y - 1) : (0:ℝ) ≤ |y - 1|) with h0 | hpos
    · have hy1 : y = 1 := by
        have hz : |y - 1| = 0 := by rw [← h0]
        exact sub_eq_zero.mp (abs_eq_zero.mp hz)
      subst hy1
      rw [Real.log_one, abs_zero, mul_zero, one_div, inv_zero, sub_self, abs_zero, div_zero]
    · have h1 : 0 < T * (|y - 1| / (1 + y)) := by positivity
      have h2 : T * (|y - 1| / (1 + y)) ≤ T * |Real.log y| :=
        mul_le_mul_of_nonneg_left hge hT.le
      have h4 := one_div_le_one_div_of_le h1 h2
      have h5 : 1 / (T * (|y - 1| / (1 + y))) = ((1 + y) / T) / |y - 1| := by
        field_simp
      rwa [h5] at h4
  have hmin := min_one_div_le_pt_z4m7 (K := (1 + y) / T) (h := |y - 1|)
    (by positivity) (abs_nonneg _)
  refine le_trans (min_le_min_left _ hstep) ?_
  have hEq : 2 * ((1 + y) / T) / ((1 + y) / T + |y - 1|) = 2 * (1 + y) / (1 + y + T * |y - 1|) := by
    field_simp
  rw [hEq] at hmin
  exact hmin

end PerronSumHelpers2
section PerronSumHelpers4


lemma sum_inv_Icc_le_pt_z4m7 (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1:ℝ)/k ≤ 1 + Real.log M := by
  induction M with
  | zero => simp
  | succ n ih =>
    have hcast0 : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
    have htop : ∑ k ∈ Finset.Icc 1 (n+1), (1:ℝ)/k
        = ∑ k ∈ Finset.Icc 1 n, (1:ℝ)/k + 1/((n:ℝ)+1) := by
      rw [← hcast0]
      exact Finset.sum_Icc_succ_top (a := 1) (b := n) (by omega) (fun k => (1:ℝ)/k)
    rw [htop]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
      have hlog : (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log (n:ℝ) := by
        have hb := Real.one_sub_inv_le_log_of_pos
          (show (0:ℝ) < ((n:ℝ)+1)/(n:ℝ) by positivity)
        rw [inv_div, Real.log_div (by positivity) (ne_of_gt hn)] at hb
        have he : 1 - (n:ℝ)/((n:ℝ)+1) = 1/((n:ℝ)+1) := by field_simp; ring
        rwa [he] at hb
      rw [hcast0]
      linarith


lemma sum_sub_inv_pt_z4m7 {V : ℕ} (hV : 1 ≤ V) :
    ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m) ≤ 1 + Real.log V := by
  have hterm : ∀ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m) = (1:ℝ)/(((V - m : ℕ)) : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Nat.cast_sub (by omega : m ≤ V)]
  have hstep : ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - m)
      ≤ ∑ k ∈ Finset.Icc 1 (V-1), (1:ℝ)/k := by
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun m : ℕ => V - m) ↑(Finset.Icc 1 (V-1)) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only [] at hab
      have ha' : a ≤ V := by omega
      have hb' : b ≤ V := by omega
      have h1 : V - a + a = V - b + a := by rw [hab]
      have h2 : V - b + b = V := Nat.sub_add_cancel hb'
      have h3 : V - b + a = V := by rw [← h1]; exact Nat.sub_add_cancel ha'
      have h4 : V - b + a = V - b + b := by rw [h3, h2]
      exact Nat.add_left_cancel h4
    have himg : Finset.image (fun m : ℕ => V - m) (Finset.Icc 1 (V-1)) = Finset.Icc 1 (V-1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; omega
      · intro hk
        exact ⟨V - k, ⟨by omega, by omega⟩, by omega⟩
    have hsi := Finset.sum_image (s := Finset.Icc 1 (V-1))
      (g := fun m : ℕ => V - m) (f := fun k : ℕ => (1:ℝ)/k) hinj
    rw [himg] at hsi
    rw [← hsi]
  refine hstep.trans ?_
  rcases eq_or_lt_of_le hV with h | h
  · subst h; simp
  · have h2 : 2 ≤ V := h
    have h0 : (0:ℝ) < ((V-1:ℕ):ℝ) := by
      have : 0 < V - 1 := by omega
      exact_mod_cast this
    have hcast : ((V-1:ℕ):ℝ) ≤ (V:ℝ) := by
      have : V - 1 ≤ V := by omega
      exact_mod_cast this
    have := sum_inv_Icc_le_pt_z4m7 (V-1)
    linarith [Real.log_le_log h0 hcast]


lemma sum_sub_inv_high_pt_z4m7 (V M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V) ≤ 1 + Real.log M := by
  have hterm : ∀ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V) = (1:ℝ)/(((m - V : ℕ)) : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    rw [Nat.cast_sub (by omega : V ≤ m)]
  have hstep : ∑ m ∈ Finset.Icc (V+1) M, (1:ℝ)/((m:ℝ) - V)
      ≤ ∑ k ∈ Finset.Icc 1 M, (1:ℝ)/k := by
    rw [Finset.sum_congr rfl hterm]
    have hinj : Set.InjOn (fun m : ℕ => m - V) ↑(Finset.Icc (V+1) M) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      simp only [] at hab
      have ha' : V ≤ a := by omega
      have hb' : V ≤ b := by omega
      have h1 : a - V + V = b - V + V := by rw [hab]
      have h2 : a - V + V = a := Nat.sub_add_cancel ha'
      have h3 : b - V + V = b := Nat.sub_add_cancel hb'
      rw [h3] at h1
      rw [h2] at h1
      exact h1
    rw [← Finset.sum_image (s := Finset.Icc (V+1) M) (g := fun m : ℕ => m - V)
      (f := fun k : ℕ => (1:ℝ)/k) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro k hk
      simp only [Finset.mem_image, Finset.mem_Icc] at hk ⊢
      obtain ⟨m, ⟨h1, h2⟩, rfl⟩ := hk
      omega
    · intro k _ _; positivity
  exact hstep.trans (sum_inv_Icc_le_pt_z4m7 M)


lemma sum_pf_pt_z4m7 {V : ℕ} (hV : 1 ≤ V) :
    ∑ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((m:ℝ) * ((V:ℝ) - m)) ≤ 2 * (1 + Real.log V) / V := by
  have hVpos : (0:ℝ) < V := by exact_mod_cast hV
  have hterm : ∀ m ∈ Finset.Icc 1 (V-1), (1:ℝ)/((m:ℝ) * ((V:ℝ) - m))
      = (1/(V:ℝ)) * ((1:ℝ)/m + (1:ℝ)/((V:ℝ) - m)) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : (m:ℝ) ≠ 0 := by
      have : 0 < m := by omega
      exact_mod_cast ne_of_gt this
    have hVm : (V:ℝ) - m ≠ 0 := by
      have hlt : m < V := by omega
      have : (m:ℝ) < V := by exact_mod_cast hlt
      linarith
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/x ≤ 1 + Real.log V := by
    refine (sum_inv_Icc_le_pt_z4m7 (V-1)).trans ?_
    rcases eq_or_lt_of_le hV with h | h
    · subst h; simp
    · have h0 : (0:ℝ) < ((V-1:ℕ):ℝ) := by
        have : 0 < V - 1 := by omega
        exact_mod_cast this
      have hcast : ((V-1:ℕ):ℝ) ≤ (V:ℝ) := by
        have : V - 1 ≤ V := by omega
        exact_mod_cast this
      linarith [Real.log_le_log h0 hcast]
  have h2 : ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - x) ≤ 1 + Real.log V :=
    sum_sub_inv_pt_z4m7 hV
  have hsum : (1/(V:ℝ)) * (∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/x
      + ∑ x ∈ Finset.Icc 1 (V-1), (1:ℝ)/((V:ℝ) - x)) ≤ (1/(V:ℝ)) * (2 * (1 + Real.log V)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  refine hsum.trans (le_of_eq ?_)
  field_simp

end PerronSumHelpers4

/-! ### Kernel `K` via `dslope` and weighted Cauchy-Schwarz -/

lemma K_eq_z4m7 (x : ℝ) (w : ℂ) (hw : w ≠ 0) :
    dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 w
      = (((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w) / w := by
  rw [dslope_of_ne _ hw]
  simp [slope, div_eq_inv_mul]

lemma K_zero_z4m7 (x : ℝ) (hx : 0 < x) :
    dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 0
      = ((Real.log 2 : ℝ) : ℂ) := by
  rw [dslope_same]
  have hA : HasDerivAt (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z)
      (Complex.log ((2 * x : ℝ) : ℂ)) 0 := by
    have hne : ((2 * x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (by positivity : (0:ℝ) < 2 * x)
    have h := (hasDerivAt_id (0 : ℂ)).const_cpow (c := ((2 * x : ℝ) : ℂ)) (Or.inl hne)
    simpa using h
  have hB : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z)
      (Complex.log (x : ℂ)) 0 := by
    have hne : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
    have h := (hasDerivAt_id (0 : ℂ)).const_cpow (c := (x : ℂ)) (Or.inl hne)
    simpa using h
  have hd : HasDerivAt (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z)
      (Complex.log ((2 * x : ℝ) : ℂ) - Complex.log (x : ℂ)) 0 := hA.sub hB
  rw [hd.deriv]
  have h1 : Complex.log ((2 * x : ℝ) : ℂ) = ((Real.log (2 * x) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (by positivity : (0:ℝ) ≤ 2 * x)).symm
  have h2 : Complex.log (x : ℂ) = ((Real.log x : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (le_of_lt hx)).symm
  rw [h1, h2]
  have hmul : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul (by norm_num) (ne_of_gt hx)
  rw [hmul]
  push_cast
  ring

lemma K_diff_z4m7 (x : ℝ) (hx : 0 < x) :
    Differentiable ℂ (dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0) := by
  have hne1 : ((2 * x : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (by positivity : (0:ℝ) < 2 * x)
  have hne2 : (x : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hx
  have hf : Differentiable ℂ (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) :=
    (differentiable_id.const_cpow (Or.inl hne1)).sub (differentiable_id.const_cpow (Or.inl hne2))
  have h := (Complex.differentiableOn_dslope
    (f := fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) (c := 0) (s := Set.univ)
    Filter.univ_mem).mpr hf.differentiableOn
  exact differentiableOn_univ.mp h

lemma K_imag_bound_z4m7 (x : ℝ) (hx : 1 / 2 ≤ x) (v : ℝ) :
    ‖dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 ((v : ℂ) * Complex.I)‖
      ≤ 4 / (1 + |v|) := by
  have hxpos : 0 < x := by linarith
  by_cases hv : v = 0
  · subst hv
    simp only [Complex.ofReal_zero, zero_mul]
    rw [K_zero_z4m7 x hxpos]
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hle : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog]
    have hpos : (0:ℝ) < 1 + |(0:ℝ)| := by positivity
    rw [le_div_iff₀ hpos]
    norm_num
    linarith
  · set w : ℂ := (v : ℂ) * Complex.I with hw
    have hw0 : w ≠ 0 := by
      rw [hw]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
    rw [K_eq_z4m7 x w hw0, norm_div]
    have hwn : ‖w‖ = |v| := by
      rw [hw, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    rw [hwn]
    have hRe : w.re = 0 := by simp [hw]
    have hnormA : ‖((2 * x : ℝ) : ℂ) ^ w‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ) < 2 * x) w, hRe,
        Real.rpow_zero]
    have hnormB : ‖(x : ℂ) ^ w‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos w, hRe, Real.rpow_zero]
    have hnum2 : ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ 2 := by
      have h := norm_sub_le (((2 * x : ℝ) : ℂ) ^ w) ((x : ℂ) ^ w)
      rw [hnormA, hnormB] at h
      linarith
    have hnumlog : ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ |v| * Real.log 2 := by
      have hfac : ((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w
          = (x : ℂ) ^ w * (((2 : ℂ) ^ w) - 1) := by
        have hm : ((2 * x : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (x : ℂ) := by push_cast; ring
        rw [hm, Complex.mul_cpow_ofReal_nonneg (by norm_num) hxpos.le w]
        have h2eq : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
        rw [h2eq]
        ring
      rw [hfac, norm_mul, hnormB, one_mul]
      have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
        have h : Complex.log ((2 : ℝ) : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by
          simpa using (Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)).symm
        simpa using h
      have hwlog : ((2 : ℂ) ^ w)
          = Complex.exp (Complex.I * (((v * Real.log 2 : ℝ)) : ℂ)) := by
        rw [hw, Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
        rw [hlog2]
        congr 1
        push_cast
        ring
      rw [hwlog]
      have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := v * Real.log 2)
      have h2' : ‖Complex.exp (Complex.I * (((v * Real.log 2 : ℝ)) : ℂ)) - 1‖ ≤ |v * Real.log 2| := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using h2
      refine h2'.trans ?_
      rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have hpos : (0:ℝ) < 1 + |v| := by positivity
    rcases le_or_gt |v| 1 with hv1 | hv1
    · calc ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ / |v|
          ≤ (|v| * Real.log 2) / |v| :=
            div_le_div_of_nonneg_right hnumlog (abs_nonneg v)
        _ = Real.log 2 := by field_simp
        _ ≤ 4 / (1 + |v|) := by
            rw [le_div_iff₀ hpos]
            have hle : Real.log 2 ≤ 1 := by
              have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
              linarith
            nlinarith
    · calc ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ / |v|
          ≤ 2 / |v| := div_le_div_of_nonneg_right hnum2 (abs_nonneg v)
        _ ≤ 4 / (1 + |v|) := by
            rw [div_le_div_iff₀ (abs_pos.mpr hv) hpos]
            nlinarith

/-! ### Coefficient, indicator and Dirichlet-series identities -/

lemma coeff_norm_le_z4m7 {q : ℕ} (χ : DirichletCharacter ℂ q) {m : ℕ}
    (hm10 : m ≤ 10) {n : ℕ} (hn : 1 ≤ n) :
    ‖aj m n * χ n‖ ≤ (Real.log (n : ℝ)) ^ (if m = 1 then 1 else 0) := by
  have hn0 : 0 < n := by omega
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hχ : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ n
  by_cases hm : m = 1
  · subst hm
    have hbase : aj 1 n = ((Real.log (n : ℝ) : ℝ) : ℂ) := by simp [aj]
    rw [hbase, if_pos rfl]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogn]
    rw [pow_one]
    exact mul_le_of_le_one_right hlogn hχ
  · have haj : aj m n = 1 := by
      simp only [aj, if_neg hm, if_pos hm10]
    rw [haj, if_neg hm, pow_zero]
    simpa using hχ

lemma Hdiff_eq_indicator_z4m7 {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ((if 1 ≤ (2 * x) / (n : ℝ) then (1 : ℂ) else 0)
      - (if 1 ≤ x / (n : ℝ) then (1 : ℂ) else 0))
      = if n ∈ dyad x then (1 : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    have hdy : (0 : ℕ) ∉ dyad x := by simp [dyad]
    rw [if_neg hdy]
    norm_num
  · have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 : (1 : ℝ) ≤ (2 * x) / (n : ℝ) ↔ (n : ℝ) ≤ 2 * x := by
      rw [le_div_iff₀ hnpos]
      constructor <;> intro h <;> linarith
    have h2 : (1 : ℝ) ≤ x / (n : ℝ) ↔ (n : ℝ) ≤ x := by
      rw [le_div_iff₀ hnpos]
      constructor <;> intro h <;> linarith
    have hdmem : n ∈ dyad x ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
      simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1n, h2n⟩, hxlt⟩
        exact ⟨hxlt, (Nat.le_floor_iff' hn).mp h2n⟩
      · rintro ⟨hxlt, hle2⟩
        exact ⟨⟨by omega, (Nat.le_floor_iff' hn).mpr hle2⟩, hxlt⟩
    by_cases hA : (n : ℝ) ≤ x
    · have hB : (n : ℝ) ≤ 2 * x := by nlinarith
      rw [if_pos (h1.mpr hB), if_pos (h2.mpr hA)]
      have hnot : n ∉ dyad x := by rw [hdmem]; intro h; linarith [h.1]
      rw [if_neg hnot]
      norm_num
    · have hxlt : x < (n : ℝ) := lt_of_not_ge hA
      have h2f : ¬ ((1 : ℝ) ≤ x / (n : ℝ)) := by rw [h2]; exact hA
      by_cases hB : (n : ℝ) ≤ 2 * x
      · rw [if_pos (h1.mpr hB), if_neg h2f]
        have hmem : n ∈ dyad x := by rw [hdmem]; exact ⟨hxlt, hB⟩
        rw [if_pos hmem]
        norm_num
      · have h1f : ¬ ((1 : ℝ) ≤ (2 * x) / (n : ℝ)) := by rw [h1]; exact hB
        rw [if_neg h1f, if_neg h2f]
        have hnot : n ∉ dyad x := by rw [hdmem]; intro h; exact hB h.2
        rw [if_neg hnot]
        norm_num

lemma fj_eq_tsum_Hdiff_z4m7 {q : ℕ} (m : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (χ : DirichletCharacter ℂ q) (s : ℂ) :
    fj m x χ s = ∑' n : ℕ, aj m n * χ n * (n : ℂ) ^ (-s) *
      ((if 1 ≤ (2 * x) / (n : ℝ) then (1 : ℂ) else 0)
        - (if 1 ≤ x / (n : ℝ) then (1 : ℂ) else 0)) := by
  set F : ℕ → ℂ := fun n => aj m n * χ n * (n : ℂ) ^ (-s) *
      ((if 1 ≤ (2 * x) / (n : ℝ) then (1 : ℂ) else 0)
        - (if 1 ≤ x / (n : ℝ) then (1 : ℂ) else 0)) with hF
  have hterm : ∀ n : ℕ, F n = if n ∈ dyad x then aj m n * χ n * (n : ℂ) ^ (-s) else 0 := by
    intro n
    rw [hF]
    beta_reduce
    rw [Hdiff_eq_indicator_z4m7 hx n]
    split_ifs <;> ring
  have hsupp : ∀ n ∉ dyad x, F n = 0 := by
    intro n hn
    rw [hterm n, if_neg hn]
  have htsum : (∑' n : ℕ, F n) = fj m x χ s := by
    rw [tsum_eq_sum hsupp]
    unfold fj
    refine Finset.sum_congr rfl (fun n hn => ?_)
    rw [hterm n, if_pos hn]
  rw [hF] at htsum
  exact htsum.symm

lemma LFunction_series_z4m7 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) :
    DirichletCharacter.LFunction χ z = ∑' n : ℕ, χ n * (n : ℂ) ^ (-z) := by
  have hL : DirichletCharacter.LFunction χ z = LSeries (fun n : ℕ => χ n) z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  rw [hL, LSeries]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · have hz0 : -z ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    simp [LSeries.term, Complex.zero_cpow hz0]
  · rw [LSeries.term_of_ne_zero hn]
    rw [div_eq_mul_inv, ← Complex.cpow_neg]

lemma LFunction_deriv_series_z4m7 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 1 < z.re) :
    -(deriv (DirichletCharacter.LFunction χ) z)
      = ∑' n : ℕ, ((Real.log (n : ℝ) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-z) := by
  have hconv : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < (z.re : EReal) := by
    rw [DirichletCharacter.abscissaOfAbsConv_eq_one (NeZero.ne q) χ]
    exact EReal.coe_lt_coe_iff.mpr hz
  have hderiv : deriv (DirichletCharacter.LFunction χ) z
      = - LSeries (LSeries.logMul (fun n : ℕ => χ n)) z := by
    rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz]
    exact LSeries_deriv hconv
  rw [hderiv, neg_neg, LSeries]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.term_zero]
    simp
  · rw [LSeries.term_of_ne_zero hn]
    simp only [LSeries.logMul]
    have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
      simpa using (Complex.ofReal_log (Nat.cast_nonneg n)).symm
    rw [hlog, div_eq_mul_inv, ← Complex.cpow_neg]

lemma summable_log_coeff_z4m7 {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k ≤ 1) :
    Summable (fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [pow_zero, one_mul]
    exact (Real.summable_nat_rpow.mpr (by linarith))
  · simp only [pow_one]
    have hlogO : (fun n : ℕ => Real.log (n : ℝ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (δ / 2) := by
      have h : (fun x : ℝ => Real.log x ^ (1 : ℝ)) =o[atTop] fun x : ℝ => x ^ (δ / 2) :=
        isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by linarith : 0 < δ / 2)
      have h2 : (fun n : ℕ => Real.log (n : ℝ) ^ (1 : ℝ)) =o[atTop]
          fun n : ℕ => (n : ℝ) ^ (δ / 2) := h.comp_tendsto tendsto_natCast_atTop_atTop
      simpa [Real.rpow_one] using h2.isBigO
    have hO := hlogO.mul (Asymptotics.isBigO_refl (fun n : ℕ => (n : ℝ) ^ (-(1 + δ))) atTop)
    have hprod : (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ))) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (-(1 + δ / 2)) := by
      refine hO.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
      rw [← Real.rpow_add hnpos]
      congr 1
      ring
    exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by linarith)) hprod

/-! ### Logarithmic absorption and error-sum kernel bounds -/

lemma exists_const_le_rpow_z4m7 (C δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C ≤ x ^ δ := by
  have ht : Tendsto (fun x : ℝ => x ^ δ) atTop atTop := tendsto_rpow_atTop hδ
  obtain ⟨X, hX⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop C))
  exact ⟨X, fun x hx => hX x hx⟩

lemma exists_log_rpow_le_mul_rpow_z4m7 (c δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ X : ℝ, Real.exp 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → (Real.log x) ^ c ≤ C * x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop c hδ).bound hC
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (h.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨max X (Real.exp 1), le_max_right _ _, fun x hx => ?_⟩
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hexp : Real.exp 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨h1, h2⟩ := hX x hxX
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hexp
  have hL1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hLp : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
  exact h1

lemma log_pow_small_z4m7 (m : ℕ) (δ C : ℝ) (hδ : 0 < δ) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x : ℝ, X ≤ x → C * (Real.log x) ^ m * x ^ (-δ) ≤ 1 := by
  have hδ2 : 0 < δ / 2 := by linarith
  by_cases hC0 : C ≤ 0
  · refine ⟨1, le_rfl, fun x hx => ?_⟩
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hlog : 0 ≤ (Real.log x) ^ m := pow_nonneg (Real.log_nonneg hx) m
    have hxp : 0 ≤ x ^ (-δ) := Real.rpow_nonneg hxpos.le _
    have hprod0 : C * (Real.log x) ^ m * x ^ (-δ) ≤ 0 := by
      have h1 : C * (Real.log x) ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 hlog
      exact mul_nonpos_of_nonpos_of_nonneg h1 hxp
    linarith
  · push Not at hC0
    obtain ⟨X1, hX1exp, hX1⟩ := exists_log_rpow_le_mul_rpow_z4m7 (m : ℝ) (δ / 2) 1 hδ2
      (by norm_num)
    obtain ⟨X2, hX2⟩ := exists_const_le_rpow_z4m7 (max C 0) (δ / 2) hδ2
    refine ⟨max (max X1 X2) 1, le_max_right _ _, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxX1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxX2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hlog_le : (Real.log x) ^ m ≤ x ^ (δ / 2) := by
      have h := hX1 x hxX1
      rw [Real.rpow_natCast] at h
      simpa using h
    have hCle : C ≤ x ^ (δ / 2) :=
      le_trans (le_max_left _ _) (hX2 x hxX2)
    have hxpow_nonneg : 0 ≤ x ^ (δ / 2) := Real.rpow_nonneg hxpos.le _
    have hlog_nonneg : 0 ≤ (Real.log x) ^ m := pow_nonneg (Real.log_nonneg hx1) m
    have hmul_le : x ^ (δ / 2) * x ^ (δ / 2) = x ^ δ := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    calc C * (Real.log x) ^ m * x ^ (-δ)
        ≤ x ^ (δ / 2) * x ^ (δ / 2) * x ^ (-δ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hxpos.le _)
          exact mul_le_mul hCle hlog_le hlog_nonneg hxpow_nonneg
      _ = x ^ δ * x ^ (-δ) := by rw [hmul_le]
      _ = 1 := by
          rw [← Real.rpow_add hxpos]
          simp

lemma y_rpow_c_le_z4m7 {N : ℕ} {y : ℝ} (hN : 3 ≤ N) (hy1 : 1 / 2 ≤ y)
    (hyN : y ≤ (2 : ℝ) ^ 20 * (N : ℝ)) :
    y ^ ((1 / 2 : ℝ) + 1 / Real.log N) ≤ ((2 : ℝ) ^ 20 * Real.exp 1) * y ^ (1 / 2 : ℝ) := by
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  have hpow_add : y ^ ((1 / 2 : ℝ) + 1 / Real.log N)
      = y ^ (1 / 2 : ℝ) * y ^ (1 / Real.log N) := by
    rw [Real.rpow_add hypos]
  rw [hpow_add]
  have hylog : Real.log y ≤ 20 * Real.log 2 + Real.log (N : ℝ) := by
    have hle : y ≤ (2 : ℝ) ^ 20 * (N : ℝ) := hyN
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 20 * (N : ℝ) := by positivity
    have h := Real.log_le_log hypos hle
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow] at h
    push_cast at h
    linarith
  have hexp_le : y ^ (1 / Real.log N) ≤ (2 : ℝ) ^ 20 * Real.exp 1 := by
    rw [Real.rpow_def_of_pos hypos]
    have hdiv : Real.log y * (1 / Real.log (N : ℝ)) ≤ 20 * Real.log 2 + 1 := by
      have hmul := mul_le_mul_of_nonneg_right hylog (by positivity : 0 ≤ 1 / Real.log (N : ℝ))
      have hcalc : (20 * Real.log 2 + Real.log (N : ℝ)) * (1 / Real.log (N : ℝ))
          = 20 * Real.log 2 / Real.log (N : ℝ) + 1 := by
        field_simp [ne_of_gt hLpos]
      rw [hcalc] at hmul
      have hdiv_le : 20 * Real.log 2 / Real.log (N : ℝ) ≤ 20 * Real.log 2 := by
        rw [div_le_iff₀ hLpos]
        have h2 : 0 ≤ 20 * Real.log 2 :=
          mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        nlinarith
      linarith
    calc Real.exp (Real.log y * (1 / Real.log (N : ℝ)))
        ≤ Real.exp (20 * Real.log 2 + 1) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (20 * Real.log 2) * Real.exp 1 := by rw [Real.exp_add]
      _ = (2 : ℝ) ^ 20 * Real.exp 1 := by
          congr 1
          have hlog : Real.log ((2 : ℝ) ^ 20) = 20 * Real.log 2 := by
            rw [Real.log_pow]
            norm_num
          rw [← hlog, Real.exp_log (by positivity)]
  have hyhalf : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hypos.le _
  calc y ^ (1 / 2 : ℝ) * y ^ (1 / Real.log N)
      ≤ y ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ 20 * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hexp_le hyhalf
    _ = ((2 : ℝ) ^ 20 * Real.exp 1) * y ^ (1 / 2 : ℝ) := by ring

lemma Bterm_le_smooth_z4m7 {y : ℝ} (hy : 0 < y) {T : ℝ} (hT : 0 < T)
    {c : ℝ} (hcT : 1 / 2 + c / T ≤ 4) {n : ℕ} (hn : 1 ≤ n) :
    (if y / (n : ℝ) = 1 then 1 / 2 + c / T
      else 2 * (y / (n : ℝ)) ^ c * min 1 (1 / (T * |Real.log (y / (n : ℝ))|)))
      ≤ 4 * (y / (n : ℝ)) ^ c *
          (((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hrpos : 0 < y / (n : ℝ) := div_pos hy hnpos
  have hratio : 2 * (1 + y / (n : ℝ)) / (1 + y / (n : ℝ) + T * |y / (n : ℝ) - 1|)
      = 2 * (((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|)) := by
    have habs : |y / (n : ℝ) - 1| = |y - (n : ℝ)| / (n : ℝ) := by
      have h1 : y / (n : ℝ) - 1 = (y - (n : ℝ)) / (n : ℝ) := by field_simp
      rw [h1, abs_div, abs_of_pos hnpos]
    have hnum : 1 + y / (n : ℝ) = ((n : ℝ) + y) / (n : ℝ) := by field_simp
    have hden : 1 + y / (n : ℝ) + T * |y / (n : ℝ) - 1|
        = ((n : ℝ) + y + T * |(n : ℝ) - y|) / (n : ℝ) := by
      rw [hnum, habs]
      have habs' : |y - (n : ℝ)| = |(n : ℝ) - y| := abs_sub_comm y (n : ℝ)
      rw [habs']
      field_simp [ne_of_gt hnpos]
    rw [hden, hnum]
    field_simp [ne_of_gt hnpos]
  by_cases hr1 : y / (n : ℝ) = 1
  · rw [if_pos hr1]
    have hyeq : y = (n : ℝ) := by
      rw [div_eq_one_iff_eq (ne_of_gt hnpos)] at hr1
      exact hr1
    have hpow1 : (y / (n : ℝ)) ^ c = 1 := by rw [hr1, Real.one_rpow]
    have hratio1 : ((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|) = 1 := by
      rw [hyeq, sub_self, abs_zero, mul_zero, add_zero]
      field_simp
    rw [hpow1, mul_one, hratio1, mul_one]
    exact hcT
  · rw [if_neg hr1]
    have hmin := min_log_bound_pt_z4m7 hrpos hT
    rw [hratio] at hmin
    have hmin2 : min 1 (1 / (T * |Real.log (y / (n : ℝ))|))
        ≤ 2 * (((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|)) := hmin
    calc 2 * (y / (n : ℝ)) ^ c * min 1 (1 / (T * |Real.log (y / (n : ℝ))|))
        ≤ 2 * (y / (n : ℝ)) ^ c *
            (2 * (((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|))) :=
          mul_le_mul_of_nonneg_left hmin2 (by positivity)
      _ = 4 * (y / (n : ℝ)) ^ c *
            (((n : ℝ) + y) / ((n : ℝ) + y + T * |(n : ℝ) - y|)) := by ring

lemma sum_inv_dist_le_z4m7 (y : ℝ) (M : ℕ) (hy0 : 0 ≤ y) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 M,
        (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0)
      ≤ 4 + 2 * Real.log M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  set f : ℕ → ℝ := fun n =>
    (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0) with hf
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n; simp only [hf]; split_ifs <;> positivity
  by_cases hylt : y < (M : ℝ)
  · set V : ℕ := ⌊y⌋₊ with hVdef
    have hVle : (V : ℝ) ≤ y := Nat.floor_le hy0
    have hyltV : y < (V : ℝ) + 1 := Nat.lt_floor_add_one y
    have hVltM : V < M := by
      have : (V : ℝ) < (M : ℝ) := lt_of_le_of_lt hVle hylt
      exact_mod_cast this
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 V ∪ Finset.Icc (V + 1) M := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2
      omega)]
    -- left part: n ≤ V
    have hL : ∑ n ∈ Finset.Icc 1 V, f n ≤ 1 + Real.log M := by
      rcases Nat.eq_zero_or_pos V with hV0 | hVpos
      · rw [hV0]
        simp
        linarith
      · have hpoint : ∀ n ∈ Finset.Icc 1 V, f n ≤ (1 : ℝ) / ((V : ℝ) - n) := by
          intro n hn
          simp only [Finset.mem_Icc] at hn
          simp only [hf]
          by_cases hcond : (1 : ℝ) ≤ |(n : ℝ) - y|
          · rw [if_pos hcond]
            by_cases hnV : n = V
            · subst hnV
              have hlt1 : |(V : ℝ) - y| < 1 := by
                rw [abs_of_nonpos (by linarith)]
                linarith
              linarith
            · have hnlt : n < V := by omega
              have hVn : (0 : ℝ) < (V : ℝ) - n := by
                have hcast : (n : ℝ) < (V : ℝ) := by exact_mod_cast hnlt
                linarith
              have hdist : |(n : ℝ) - y| = y - (n : ℝ) := by
                rw [abs_of_nonpos (by linarith)]; ring
              rw [hdist]
              have hyge : (V : ℝ) - n ≤ y - (n : ℝ) := by linarith
              rw [one_div, one_div]
              exact inv_anti₀ hVn hyge
          · rw [if_neg hcond]
            have : (0 : ℝ) ≤ 1 / ((V : ℝ) - n) := by
              by_cases hnV : n = V
              · subst hnV; simp
              · have hnlt : n < V := by omega
                have hcast : (n : ℝ) < (V : ℝ) := by exact_mod_cast hnlt
                have : (0 : ℝ) < (V : ℝ) - n := by linarith
                positivity
            exact this
        have hstep := Finset.sum_le_sum hpoint
        have heq : ∑ n ∈ Finset.Icc 1 V, (1 : ℝ) / ((V : ℝ) - n)
            = ∑ n ∈ Finset.Icc 1 (V - 1), (1 : ℝ) / ((V : ℝ) - n) := by
          have h := Finset.sum_Icc_succ_top (a := 1) (b := V - 1) (by omega)
            (fun n => (1 : ℝ) / ((V : ℝ) - n))
          have hVeq : V - 1 + 1 = V := by omega
          rw [hVeq] at h
          rw [h, show (1 : ℝ) / ((V : ℝ) - V) = 0 by simp]
          ring
        rw [heq] at hstep
        have hVb := sum_sub_inv_pt_z4m7 hVpos
        have hlogV : Real.log V ≤ Real.log M := by
          apply Real.log_le_log
          · exact_mod_cast hVpos
          · exact_mod_cast (le_of_lt hVltM)
        linarith
    -- right part: n ≥ V + 1
    have hR : ∑ n ∈ Finset.Icc (V + 1) M, f n ≤ 3 + Real.log M := by
      have hsplitR : Finset.Icc (V + 1) M
          = {V + 1} ∪ Finset.Icc (V + 2) M := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hsplitR, Finset.sum_union (by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        simp only [Finset.mem_singleton] at hn1
        simp only [Finset.mem_Icc] at hn2
        omega)]
      have h1 : f (V + 1) ≤ 1 := by
        simp only [hf]
        by_cases hcond : (1 : ℝ) ≤ |((V + 1 : ℕ) : ℝ) - y|
        · rw [if_pos hcond]
          have hpos : (0 : ℝ) < |((V + 1 : ℕ) : ℝ) - y| := lt_of_lt_of_le zero_lt_one hcond
          rw [one_div]
          exact inv_le_one_of_one_le₀ hcond
        · rw [if_neg hcond]; norm_num
      have h2 : ∑ n ∈ Finset.Icc (V + 2) M, f n
          ≤ ∑ n ∈ Finset.Icc (V + 2) M, (1 : ℝ) / ((n : ℝ) - ((V : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [hf]
        by_cases hcond : (1 : ℝ) ≤ |(n : ℝ) - y|
        · rw [if_pos hcond]
          have hn2R : (V : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hdist : |(n : ℝ) - y| = (n : ℝ) - y := by
            rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - y)]
          rw [hdist]
          have hle : (n : ℝ) - (V : ℝ) - 1 ≤ (n : ℝ) - y := by linarith
          have hden : (0 : ℝ) < (n : ℝ) - ((V : ℝ) + 1) := by
            have hn2 : (V : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn.1
            linarith
          have heqden : (n : ℝ) - ((V : ℝ) + 1) = (n : ℝ) - (V : ℝ) - 1 := by ring
          have hden' : (0 : ℝ) < (n : ℝ) - (V : ℝ) - 1 := by linarith
          rw [heqden, one_div, one_div]
          exact inv_anti₀ hden' hle
        · rw [if_neg hcond]
          have : (0 : ℝ) ≤ 1 / ((n : ℝ) - ((V : ℝ) + 1)) := by
            have hn2 : (V : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn.1
            have hden : (0 : ℝ) < (n : ℝ) - ((V : ℝ) + 1) := by linarith
            positivity
          exact this
      have hV'M : ∑ n ∈ Finset.Icc (V + 2) M, (1 : ℝ) / ((n : ℝ) - ((V : ℝ) + 1))
          ≤ 1 + Real.log M := by
        have h := sum_sub_inv_high_pt_z4m7 (V + 1) M hM
        simpa [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using h
      have h2' : ∑ n ∈ Finset.Icc (V + 2) M, f n ≤ 1 + Real.log M := by
        refine h2.trans ?_
        simpa [Nat.cast_add, Nat.cast_one] using hV'M
      rw [Finset.sum_singleton]
      change f (V + 1) + (∑ n ∈ Finset.Icc (V + 2) M, f n) ≤ 3 + Real.log M
      linarith
    linarith
  · push Not at hylt
    -- y ≥ M
    have hsplitM : Finset.Icc 1 M = Finset.Icc 1 (M - 1) ∪ {M} := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplitM, Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_singleton] at hn2
      simp only [Finset.mem_Icc] at hn1
      omega)]
    have h1 : ∑ n ∈ Finset.Icc 1 (M - 1), f n
        ≤ ∑ n ∈ Finset.Icc 1 (M - 1), (1 : ℝ) / ((M : ℝ) - n) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [hf]
      by_cases hcond : (1 : ℝ) ≤ |(n : ℝ) - y|
      · rw [if_pos hcond]
        have hnM : n ≤ M := by omega
        have hnM' : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
        have hdist : |(n : ℝ) - y| = y - (n : ℝ) := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [hdist]
        have hle : (M : ℝ) - n ≤ y - (n : ℝ) := by
          have : (M : ℝ) ≤ y := hylt
          linarith
        have hden : (0 : ℝ) < (M : ℝ) - n := by
          have : n ≤ M - 1 := hn.2
          have : (n : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast this
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM]; simp
          linarith
        rw [one_div, one_div]
        exact inv_anti₀ hden hle
      · rw [if_neg hcond]
        have hden : (0 : ℝ) < (M : ℝ) - n := by
          have : n ≤ M - 1 := hn.2
          have : (n : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast this
          have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
            rw [Nat.cast_sub hM]; simp
          linarith
        positivity
    have hsub := sum_sub_inv_pt_z4m7 hM
    have hLast : f M ≤ 1 := by
      simp only [hf]
      by_cases hcond : (1 : ℝ) ≤ |(M : ℝ) - y|
      · rw [if_pos hcond]
        have hpos : (0 : ℝ) < |(M : ℝ) - y| := lt_of_lt_of_le zero_lt_one hcond
        rw [one_div]
        exact inv_le_one_of_one_le₀ hcond
      · rw [if_neg hcond]; norm_num
    rw [Finset.sum_singleton]
    change (∑ x ∈ Finset.Icc 1 (M - 1), f x) + f M ≤ 4 + 2 * Real.log M
    linarith

/-! ### Bounds on the coefficient series and the near part of the Perron error -/

lemma sum_pow_le_z4m7 (p : ℝ) (hp : 1 < p) :
    (∑' n : ℕ, (n : ℝ) ^ (-p)) ≤ 1 + 1 / (p - 1) := by
  have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsplit := hsumm.sum_add_tsum_nat_add 2
  have hfin : (∑ i ∈ Finset.range 2, ((i : ℕ) : ℝ) ^ (-p)) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Real.zero_rpow (x := -p) (by linarith : -p ≠ 0)]
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro a ha b hb hab
    have hapos : 0 < a := lt_of_lt_of_le zero_lt_one (by simpa using ha)
    exact Real.rpow_le_rpow_of_nonpos hapos hab (by linarith)
  have hint : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi ((1 : ℕ) : ℝ)) := by
    simpa using integrableOn_Ioi_rpow_of_lt (by linarith : -p < -1) (c := (1 : ℝ)) zero_lt_one
  have hnonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-p) := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by simpa using ht
    exact Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht1)) _
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-p))
    (N := 1) hanti hint hnonneg
  have hint_val : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-p) = 1 / (p - 1) := by
    have h := integral_Ioi_rpow_of_lt (a := -p) (by linarith : -p < -1) (c := (1 : ℝ)) zero_lt_one
    have h1 : -p + 1 = -(p - 1) := by ring
    rw [h1, Real.one_rpow] at h
    have hp1 : p - 1 ≠ 0 := by linarith
    have hval : (-1 : ℝ) / (1 - p) = (p - 1)⁻¹ := by
      have h1pne : (1 : ℝ) - p ≠ 0 := by linarith
      field_simp [hp1, h1pne]
      ring
    simpa [hval, Nat.cast_one] using h
  rw [hint_val] at htail
  have htail' : (∑' n : ℕ, (((n + 2 : ℕ)) : ℝ) ^ (-p)) ≤ 1 / (p - 1) := by
    have hidx : ∀ n : ℕ, (n + 2 : ℕ) = n + 1 + 1 := by intro n; omega
    simp only [hidx]
    exact htail
  rw [← hsplit]
  rw [hfin]
  linarith

lemma sum_log_coeff_bound_z4m7 {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k ≤ 1) :
    (∑' n : ℕ, (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))
      ≤ 4 / δ ^ 2 + 4 / δ + 4 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [pow_zero, one_mul]
    have h := sum_pow_le_z4m7 (1 + δ) (by linarith)
    have hval : (1 + δ) - 1 = δ := by ring
    rw [hval] at h
    have h1 : (1 : ℝ) ≤ 4 / δ ^ 2 + 4 / δ + 4 := by
      have hA : 0 ≤ 4 / δ ^ 2 := by positivity
      have hB : 0 ≤ 4 / δ := by positivity
      linarith
    have h2 : 1 / δ ≤ 4 / δ := by
      rw [div_le_div_iff_of_pos_right hδ]
      norm_num
    have hA2 : 0 ≤ 4 / δ ^ 2 := by positivity
    nlinarith [h, h1, h2, hA2]
  · simp only [pow_one]
    have hle : ∀ n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ))
        ≤ (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · have hlog0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simpa using Real.log_zero
        rw [hlog0, zero_mul]
        have hrhs : (0 : ℝ) ≤ (2 : ℝ) / δ * ((0 : ℕ) : ℝ) ^ (-(1 + δ / 2)) := by
          apply mul_nonneg (by positivity)
          simpa using (Real.zero_rpow_nonneg (-(1 + δ / 2)))
        exact hrhs
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have hlog := Real.log_le_rpow_div hnpos.le (by linarith : 0 < δ / 2)
        have hlog' : Real.log (n : ℝ) ≤ (2 / δ) * (n : ℝ) ^ (δ / 2) := by
          have he : (n : ℝ) ^ (δ / 2) / (δ / 2) = (2 / δ) * (n : ℝ) ^ (δ / 2) := by
            field_simp
          linarith
        have hexp : (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(1 + δ)) = (n : ℝ) ^ (-(1 + δ / 2)) := by
          rw [← Real.rpow_add hnpos]
          congr 1
          ring
        have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 + δ)) := Real.rpow_nonneg hnpos.le _
        calc Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ))
            ≤ ((2 / δ) * (n : ℝ) ^ (δ / 2)) * (n : ℝ) ^ (-(1 + δ)) :=
              mul_le_mul_of_nonneg_right hlog' hpow0
          _ = (2 / δ) * ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (-(1 + δ))) := by ring
          _ = (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := by rw [hexp]
    have hsum_g : Summable (fun n : ℕ => (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    have hfnonneg : ∀ n : ℕ, 0 ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ)) := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Real.log_zero, Real.zero_rpow (by linarith : -(1 + δ) ≠ 0)]
      · have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hn : 1 ≤ n))) (Real.rpow_nonneg hnpos.le _)
    have hsum_f : Summable (fun n : ℕ => Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ))) :=
      Summable.of_nonneg_of_le hfnonneg hle hsum_g
    have hstep := hsum_f.tsum_le_tsum hle hsum_g
    have hgval : (∑' n : ℕ, (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)))
        = (2 / δ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ / 2)) := by
      rw [tsum_mul_left]
    have hsum_pow := sum_pow_le_z4m7 (1 + δ / 2) (by linarith)
    have hval : (1 + δ / 2) - 1 = δ / 2 := by ring
    rw [hval] at hsum_pow
    have hbound : (2 / δ) * (1 + 1 / (δ / 2)) ≤ 4 / δ ^ 2 + 4 / δ + 4 := by
      have hδpos : 0 < δ := hδ
      have heq : (2 / δ) * (1 + 1 / (δ / 2)) = 4 / δ ^ 2 + 2 / δ := by
        field_simp
        ring
      rw [heq]
      have h2div : 2 / δ ≤ 4 / δ := by
        rw [div_le_div_iff_of_pos_right hδpos]
        norm_num
      have hB : 0 ≤ 4 / δ := by positivity
      nlinarith
    calc (∑' n : ℕ, Real.log (n : ℝ) * (n : ℝ) ^ (-(1 + δ)))
        ≤ ∑' n : ℕ, (2 / δ) * (n : ℝ) ^ (-(1 + δ / 2)) := hstep
      _ = (2 / δ) * ∑' n : ℕ, (n : ℝ) ^ (-(1 + δ / 2)) := hgval
      _ ≤ (2 / δ) * (1 + 1 / (δ / 2)) := by
          apply mul_le_mul_of_nonneg_left hsum_pow
          positivity
      _ ≤ 4 / δ ^ 2 + 4 / δ + 4 := hbound

lemma coeff_pow_le_two_z4m7 {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : k ≤ 1) :
    (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [pow_zero, one_mul]
    have hg : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have hneg : (n : ℝ) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hnpos.le (1 / 2 : ℝ)
    rw [hneg]
    calc ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg
      _ ≤ 2 := by norm_num
  · simp only [pow_one]
    have hlog := Real.log_le_rpow_div hnpos.le (by norm_num : (0 : ℝ) < 1 / 2)
    have hlog' : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      have he : (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
      linarith
    have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnpos.le _
    have hneg : (n : ℝ) ^ (-(1 / 2 : ℝ)) = ((n : ℝ) ^ (1 / 2 : ℝ))⁻¹ :=
      Real.rpow_neg hnpos.le (1 / 2 : ℝ)
    calc Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog' hpow0
      _ = 2 := by
          rw [hneg]
          have hsqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
            ne_of_gt (Real.rpow_pos_of_pos hnpos _)
          field_simp [hsqrt]

lemma near_eq_floor_or_succ_z4m7 {y : ℝ} (hy0 : 0 ≤ y) {n : ℕ}
    (h : |(n : ℝ) - y| < 1) : n = ⌊y⌋₊ ∨ n = ⌊y⌋₊ + 1 := by
  set V : ℕ := ⌊y⌋₊ with hV
  have hVle : (V : ℝ) ≤ y := Nat.floor_le hy0
  have hylt : y < (V : ℝ) + 1 := Nat.lt_floor_add_one y
  have hab := abs_lt.mp h
  have hlo : y - 1 < (n : ℝ) := by linarith [hab.1]
  have hhi : (n : ℝ) < y + 1 := by linarith [hab.2]
  have hn_ge : V ≤ n := by
    by_contra hnot
    push Not at hnot
    have hnle : n + 1 ≤ V := by omega
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast hnle
    push_cast at hcast
    linarith
  have hn_le : n ≤ V + 1 := by
    by_contra hnot
    have hV2 : V + 2 ≤ n := by omega
    have hcast : ((V + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV2
    push_cast at hcast
    linarith
  omega

lemma near_term_le_z4m7 {N : ℕ} (hN : 3 ≤ N) {y : ℝ} (hy1 : 1 / 2 ≤ y)
    {n : ℕ} (hn1 : 1 ≤ n) (hnear : |(n : ℝ) - y| < 1) {k : ℕ} (hk : k ≤ 1) :
    (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
       else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      ≤ 16 := by
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cpos : 0 < (1 / 2 : ℝ) + 1 / Real.log N := by positivity
  have cle : (1 / 2 : ℝ) + 1 / Real.log N ≤ 2 := by
    have : 1 / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      linarith
    linarith
  have hypos : 0 < y := by linarith
  have hrpos : 0 < y / (n : ℝ) := div_pos hypos hnpos
  have hnear' := abs_lt.mp hnear
  have hr1 : (1 / 2 : ℝ) ≤ y / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    by_cases hn_eq : n = 1
    · subst hn_eq
      simpa using hy1
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      nlinarith [hnear'.2]
  have hr2 : y / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hnpos]
    have hlt : y < (n : ℝ) + 1 := by linarith [hnear'.1]
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith
  have hrpow : (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) ≤ 4 := by
    have h1 : (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N)
        ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / Real.log N) :=
      Real.rpow_le_rpow hrpos.le hr2 cpos.le
    have h2 : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / Real.log N) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) cle
    have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by rw [Real.rpow_two]; norm_num
    linarith
  have hmin0 : 0 ≤ min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) :=
    le_min zero_le_one (div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _)))
  have hmin1 : min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) ≤ 1 :=
    min_le_left _ _
  have hB : (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
      else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))) ≤ 8 := by
    by_cases hrone : y / (n : ℝ) = 1
    · rw [if_pos hrone]
      have hcN : (1 / 2 + 1 / Real.log N) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hNpos]
        linarith
      linarith
    · rw [if_neg hrone]
      have hrpow0 : 0 ≤ (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) :=
        Real.rpow_nonneg hrpos.le _
      calc 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))
          ≤ 2 * 4 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by norm_num)) hmin1 hmin0
              (by norm_num)
        _ = 8 := by norm_num
  have hcoeff := coeff_pow_le_two_z4m7 hn1 hk
  have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    exact mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
      (Real.rpow_nonneg hnpos.le _)
  have hB0 : 0 ≤ (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
      else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))) := by
    by_cases hrone : y / (n : ℝ) = 1
    · rw [if_pos hrone]; positivity
    · rw [if_neg hrone]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hrpos.le _)) hmin0
  calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
            min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      ≤ 2 * 8 := mul_le_mul hcoeff hB hB0 (by norm_num)
    _ = 16 := by norm_num

lemma near_error_sum_le_z4m7 {N : ℕ} (hN : 3 ≤ N) {y : ℝ} (hy1 : 1 / 2 ≤ y)
    {k : ℕ} (hk : k ≤ 1) :
    (∑' n : ℕ, if |(n : ℝ) - y| < 1 then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
           else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      else 0) ≤ 32 := by
  have hy0 : 0 ≤ y := by linarith
  set V : ℕ := ⌊y⌋₊ with hV
  let F : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
           else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      else 0
  have hout : ∀ n ∉ ({V, V + 1} : Finset ℕ), F n = 0 := by
    intro n hn
    simp only [F]
    have hnot : ¬ |(n : ℝ) - y| < 1 := by
      intro hnear
      have hmem := near_eq_floor_or_succ_z4m7 hy0 hnear
      apply hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h <;> [left; right] <;> exact h
    rw [if_neg hnot]
  have hterm_le : ∀ n ∈ ({V, V + 1} : Finset ℕ), F n ≤ 16 := by
    intro n hn
    simp only [F]
    by_cases hnear : |(n : ℝ) - y| < 1
    · rw [if_pos hnear]
      by_cases hn0 : n = 0
      · subst hn0
        have hlog : Real.log ((0 : ℕ) : ℝ) = 0 := by simpa using Real.log_zero
        have hz : (y / ((0 : ℕ) : ℝ)) = 0 := by rw [Nat.cast_zero, div_zero]
        have hB0 : (if y / ((0 : ℕ) : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
            else 2 * (y / ((0 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / ((0 : ℕ) : ℝ))|))) = 0 := by
          rw [if_neg (by rw [hz]; norm_num), hz]
          have h0 : ((0 : ℝ) ^ ((1 / 2 : ℝ) + 1 / Real.log N)) = 0 :=
            Real.zero_rpow (x := (1 / 2 : ℝ) + 1 / Real.log N) (by positivity)
          rw [h0]
          ring
        have hpow0 : ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
          simpa using (Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num))
        rw [hB0, hlog, hpow0]
        simp
      · have hn1 : 1 ≤ n := by omega
        exact near_term_le_z4m7 hN hy1 hn1 hnear hk
    · rw [if_neg hnear]
      norm_num
  have htsum : (∑' n : ℕ, F n) = ∑ n ∈ ({V, V + 1} : Finset ℕ), F n :=
    tsum_eq_sum hout
  rw [show (∑' n : ℕ, if |(n : ℝ) - y| < 1 then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
           else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      else 0) = ∑' n : ℕ, F n from rfl]
  rw [htsum]
  have hsum := Finset.sum_le_sum hterm_le
  have hcard : (∑ n ∈ ({V, V + 1} : Finset ℕ), (16 : ℝ)) = 32 := by
    have hne : V + 1 ≠ V := by omega
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton]
    norm_num
  linarith

lemma rpow_neg_one_sub_le_inv_z4m7 {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ) ^ (-(1 + δ)) ≤ (n : ℝ)⁻¹ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc (n : ℝ) ^ (-(1 + δ)) = (n : ℝ) ^ ((-1 : ℝ) + (-δ)) := by congr 1; ring
    _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ (-δ) := Real.rpow_add hnpos _ _
    _ ≤ (n : ℝ) ^ (-1 : ℝ) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hnpos.le _)
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1R (by linarith)
    _ = (n : ℝ)⁻¹ := by rw [mul_one, Real.rpow_neg_one]

lemma cfun_nonneg_z4m7 {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (n : ℕ) :
    0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) := by
  apply mul_nonneg
  · rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.log_zero]
    · exact pow_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)) k
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using (Real.zero_rpow_nonneg (-(1 + δ) : ℝ))
    · exact Real.rpow_nonneg (by positivity) _

lemma mid_kernel_sum_le_z4m7 {y : ℝ} (hy1 : 1 / 2 ≤ y) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : k ≤ 1) :
    ∑ n ∈ Finset.Icc 1 ⌊2 * y⌋₊,
      (if (1 : ℝ) ≤ |(n : ℝ) - y| then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
       else 0)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 5 * (4 / δ ^ 2 + 4 / δ + 4) := by
  have h2ypos : (0 : ℝ) < 2 * y := by linarith
  have hlog2y : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
  let l : ℝ := Real.log (2 * y)
  let S : ℝ := 4 / δ ^ 2 + 4 / δ + 4
  set M : ℕ := ⌊2 * y⌋₊ with hMdef
  have hM : 1 ≤ M := by
    rw [hMdef]
    exact (Nat.le_floor_iff' (show (1 : ℕ) ≠ 0 by norm_num)).mpr (by norm_cast; linarith)
  have hMle : (M : ℝ) ≤ 2 * y := by
    rw [hMdef]
    exact Nat.floor_le h2ypos.le
  let cfun : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))
  have hcsum : Summable cfun := by
    dsimp [cfun]
    exact summable_log_coeff_z4m7 hδ hk
  have hSbound : (∑' n : ℕ, cfun n) ≤ S := by
    dsimp [cfun, S]
    exact sum_log_coeff_bound_z4m7 hδ hk
  have hcfun0 : ∀ n, 0 ≤ cfun n := by
    intro n
    exact cfun_nonneg_z4m7 hδ k n
  have hpt : ∀ n ∈ Finset.Icc 1 M,
      (if (1 : ℝ) ≤ |(n : ℝ) - y| then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
       else 0)
      ≤ 5 * cfun n + 4 * (1 + l) *
          (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnle : (n : ℝ) ≤ 2 * y := le_trans (by exact_mod_cast hn.2) hMle
    have hlogn_le : Real.log (n : ℝ) ≤ l := by
      have := Real.log_le_log hnpos hnle
      simpa [l] using this
    have hlogn0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hlogpow_le : (Real.log (n : ℝ)) ^ k ≤ 1 + l := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [pow_zero]; linarith
      · simp only [pow_one]; linarith
    have hcoeff0 : 0 ≤ cfun n := hcfun0 n
    have hcoeff0' : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) := by
      simpa [cfun] using hcoeff0
    by_cases hfar : (1 : ℝ) ≤ |(n : ℝ) - y|
    · simp only [if_pos hfar]
      have hden : 0 < |(n : ℝ) - y| := lt_of_lt_of_le zero_lt_one hfar
      have hratio : ((n : ℝ) + y) / |(n : ℝ) - y| ≤ 1 + 2 * y / |(n : ℝ) - y| := by
        rw [div_le_iff₀ hden]
        have hineq : ((n : ℝ) + y) ≤ |(n : ℝ) - y| + 2 * y := by
          by_cases hny : (n : ℝ) ≤ y
          · have habs : |(n : ℝ) - y| = y - n := by
              rw [abs_of_nonpos (by linarith)]
              ring
            rw [habs]; linarith
          · have habs : |(n : ℝ) - y| = (n : ℝ) - y := by
              rw [abs_of_nonneg (by linarith)]
            rw [habs]; linarith
        calc (n : ℝ) + y ≤ |(n : ℝ) - y| + 2 * y := hineq
          _ = (1 + 2 * y / |(n : ℝ) - y|) * |(n : ℝ) - y| := by
              field_simp [ne_of_gt hden]
      have step1 : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
          ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (1 + 2 * y / |(n : ℝ) - y|) :=
        mul_le_mul_of_nonneg_left hratio hcoeff0'
      have step2 : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (2 * y / |(n : ℝ) - y|)
          ≤ 4 * (1 + l) * (1 / |(n : ℝ) - y|)
            + 4 * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) := by
        by_cases hhalf : |(n : ℝ) - y| < y / 2
        · have hq : y / 2 < (n : ℝ) := by
            have hle : y - (n : ℝ) ≤ |(n : ℝ) - y| := by
              have := neg_abs_le ((n : ℝ) - y)
              linarith
            linarith
          have hninv_le : (n : ℝ) ^ (-(1 + δ)) ≤ 2 / y := by
            have h1 := rpow_neg_one_sub_le_inv_z4m7 hn1 hδ
            have h2 : (n : ℝ)⁻¹ ≤ 2 / y := by
              have h2y : (2 : ℝ) / y = 1 / (y / 2) := by field_simp
              rw [inv_eq_one_div, h2y]
              exact one_div_le_one_div_of_le (by linarith) hq.le
            linarith
          have hcoeff_le : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) ≤ (1 + l) * (2 / y) := by
            have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 + δ)) := Real.rpow_nonneg hnpos.le _
            have h1ln : 0 ≤ 1 + l := by linarith
            exact mul_le_mul hlogpow_le hninv_le hpow0 h1ln
          calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (2 * y / |(n : ℝ) - y|)
              ≤ ((1 + l) * (2 / y)) * (2 * y / |(n : ℝ) - y|) := by
                apply mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
            _ = 4 * (1 + l) * (1 / |(n : ℝ) - y|) := by
                field_simp
                ring
            _ ≤ 4 * (1 + l) * (1 / |(n : ℝ) - y|)
                  + 4 * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) := by
                have hA : 0 ≤ 4 * (1 + l) * (1 / |(n : ℝ) - y|) := by positivity
                have hB := hcoeff0'
                linarith
        · push Not at hhalf
          have hratio2 : 2 * y / |(n : ℝ) - y| ≤ 4 := by
            rw [div_le_iff₀ hden]
            have hypos : 0 < y := by linarith
            nlinarith
          have hstep := mul_le_mul_of_nonneg_left hratio2 hcoeff0'
          have hleft : 0 ≤ 4 * (1 + l) * (1 / |(n : ℝ) - y|) := by positivity
          linarith
      calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
          ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (1 + 2 * y / |(n : ℝ) - y|) := step1
        _ = ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))
              + ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (2 * y / |(n : ℝ) - y|)) := by ring
        _ ≤ ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))
              + (4 * (1 + l) * (1 / |(n : ℝ) - y|)
                + 4 * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))) := by
              linarith
        _ = 5 * cfun n + 4 * (1 + l) * (1 / |(n : ℝ) - y|) := by
              simp only [cfun]; ring
    · simp only [if_neg hfar]
      have h5 : 0 ≤ 5 * cfun n := by linarith [hcoeff0]
      have h4 : 0 ≤ 4 * (1 + l) * (0 : ℝ) := by ring_nf; positivity
      linarith
  have hstep := Finset.sum_le_sum hpt
  have h5sum : (∑ n ∈ Finset.Icc 1 M,
        (5 * cfun n + 4 * (1 + l) *
          (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0)))
      = 5 * (∑ n ∈ Finset.Icc 1 M, cfun n)
        + 4 * (1 + l) * (∑ n ∈ Finset.Icc 1 M,
          (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hcsum_le : (∑ n ∈ Finset.Icc 1 M, cfun n) ≤ S := by
    have h := hcsum.sum_le_tsum (Finset.Icc 1 M) (fun n _ => hcfun0 n)
    exact h.trans hSbound
  have hfar_le : (∑ n ∈ Finset.Icc 1 M,
        (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0)) ≤ 4 + 2 * Real.log M :=
    sum_inv_dist_le_z4m7 y M (by linarith) hM
  have hlogM_le : Real.log M ≤ l := by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have h := Real.log_le_log hMpos hMle
    simpa [l] using h
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hB : 4 * (1 + l) * (4 + 2 * Real.log M) ≤ 24 * (1 + l) ^ 2 := by
    have h1 : 4 + 2 * Real.log M ≤ 4 * (1 + l) := by linarith
    have h1l0 : 0 ≤ 1 + l := by linarith
    calc 4 * (1 + l) * (4 + 2 * Real.log M)
        ≤ 4 * (1 + l) * (4 * (1 + l)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 16 * (1 + l) ^ 2 := by ring
      _ ≤ 24 * (1 + l) ^ 2 := by nlinarith [sq_nonneg (1 + l)]
  have hfinal : (∑ n ∈ Finset.Icc 1 M,
        (5 * cfun n + 4 * (1 + l) *
          (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0)))
      ≤ 24 * (1 + l) ^ 2 + 5 * S := by
    rw [h5sum]
    calc 5 * (∑ n ∈ Finset.Icc 1 M, cfun n)
          + 4 * (1 + l) * (∑ n ∈ Finset.Icc 1 M,
            (if (1 : ℝ) ≤ |(n : ℝ) - y| then 1 / |(n : ℝ) - y| else 0))
        ≤ 5 * S + 4 * (1 + l) * (4 + 2 * Real.log M) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hcsum_le (by norm_num)
          · exact mul_le_mul_of_nonneg_left hfar_le (by positivity)
      _ ≤ 5 * S + 24 * (1 + l) ^ 2 := by linarith [hB]
      _ = 24 * (1 + l) ^ 2 + 5 * S := by ring
  have hres := hstep.trans hfinal
  simpa [S, l] using hres

lemma hfun_nonneg_z4m7 (y : ℝ) (hy : 0 < y) {δ : ℝ} (hδ : 0 < δ) (k n : ℕ) :
    0 ≤ (if (1 : ℝ) ≤ |(n : ℝ) - y| then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
      else 0) := by
  by_cases hc : (1 : ℝ) ≤ |(n : ℝ) - y|
  · rw [if_pos hc]
    apply mul_nonneg
    · exact cfun_nonneg_z4m7 hδ k n
    · apply div_nonneg
      · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · exact le_trans zero_le_one hc
  · rw [if_neg hc]

lemma kernel_sum_le_z4m7 {y : ℝ} (hy1 : 1 / 2 ≤ y) {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : k ≤ 1) :
    Summable (fun n : ℕ => if (1 : ℝ) ≤ |(n : ℝ) - y| then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
      else 0) ∧
    (∑' n : ℕ, if (1 : ℝ) ≤ |(n : ℝ) - y| then
        (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
      else 0)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 / δ ^ 2 + 4 / δ + 4) := by
  have h2ypos : (0 : ℝ) < 2 * y := by linarith
  set M : ℕ := ⌊2 * y⌋₊ with hMdef
  have hM : 1 ≤ M := by
    rw [hMdef]
    exact (Nat.le_floor_iff' (show (1 : ℕ) ≠ 0 by norm_num)).mpr (by norm_cast; linarith)
  have hMle : (M : ℝ) ≤ 2 * y := by
    rw [hMdef]
    exact Nat.floor_le h2ypos.le
  have hfloor_lt : 2 * y < (M : ℝ) + 1 := by
    rw [hMdef]
    exact Nat.lt_floor_add_one (2 * y)
  let cfun : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))
  have hcsum : Summable cfun := by
    dsimp [cfun]
    exact summable_log_coeff_z4m7 hδ hk
  have hcf0 : ∀ n, 0 ≤ cfun n := fun n => cfun_nonneg_z4m7 hδ k n
  let hfun : ℕ → ℝ := fun n =>
    if (1 : ℝ) ≤ |(n : ℝ) - y| then
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)
    else 0
  let hmid : ℕ → ℝ := fun n => if n ≤ M then hfun n else 0
  let htail : ℕ → ℝ := fun n => if M < n then hfun n else 0
  change Summable hfun ∧ (∑' n : ℕ, hfun n) ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 / δ ^ 2 + 4 / δ + 4)
  have hdecomp : ∀ n, hfun n = hmid n + htail n := by
    intro n
    by_cases hn : n ≤ M
    · have hnot : ¬ M < n := by omega
      simp [hmid, htail, hn, hnot]
    · have hlt : M < n := by omega
      simp [hmid, htail, hn, hlt]
  have hmid_summ : Summable hmid := by
    apply summable_of_ne_finset_zero (s := Finset.Icc 0 M)
    intro n hn
    have hnot : ¬ n ≤ M := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [hmid, hnot]
  have hfun0 : hfun 0 = 0 := by
    dsimp [hfun]
    have hz : (((0 : ℕ)) : ℝ) ^ (-(1 + δ)) = 0 := by
      simpa using (Real.zero_rpow (x := -(1 + δ)) (by linarith))
    by_cases hc : (1 : ℝ) ≤ |(((0 : ℕ)) : ℝ) - y|
    · rw [if_pos hc, hz]
      ring
    · rw [if_neg hc]
  have hmid_zero : hmid 0 = 0 := by
    dsimp [hmid]
    exact hfun0
  have hmid_tsum : (∑' n : ℕ, hmid n) = ∑ n ∈ Finset.Icc 1 M, hfun n := by
    have hzero_out : ∀ n ∉ Finset.Icc 0 M, hmid n = 0 := by
      intro n hn
      have hnot : ¬ n ≤ M := by
        simp only [Finset.mem_Icc] at hn
        omega
      simp [hmid, hnot]
    rw [tsum_eq_sum hzero_out]
    have hsplit0 : Finset.Icc 0 M = {0} ∪ Finset.Icc 1 M := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hsplit0, Finset.sum_union (by simp)]
    rw [Finset.sum_singleton, hmid_zero, zero_add]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Icc] at hn
    dsimp [hmid]
    rw [if_pos hn.2]
  have hmid_bound : (∑' n : ℕ, hmid n)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 5 * (4 / δ ^ 2 + 4 / δ + 4) := by
    rw [hmid_tsum]
    exact mid_kernel_sum_le_z4m7 hy1 hδ hk
  have hfun_nonneg : ∀ n, 0 ≤ hfun n := by
    intro n
    dsimp [hfun]
    exact hfun_nonneg_z4m7 y (by linarith) hδ k n
  have htail_nonneg : ∀ n, 0 ≤ htail n := by
    intro n
    dsimp [htail]
    split_ifs
    · exact hfun_nonneg n
    · exact le_refl 0
  have htail_le : ∀ n, htail n ≤ 4 * cfun n := by
    intro n
    dsimp [htail]
    by_cases hMn : M < n
    · rw [if_pos hMn]
      have hMnR : (M : ℝ) + 1 ≤ (n : ℝ) := by
        have : M + 1 ≤ n := by omega
        exact_mod_cast this
      have hn2y : 2 * y < (n : ℝ) := by linarith
      have hnpos : (0 : ℝ) < n := by
        have hn1 : 1 ≤ n := le_trans hM (le_of_lt hMn)
        exact_mod_cast (show 0 < n by omega)
      have hfar : (1 : ℝ) ≤ |(n : ℝ) - y| := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - y)]
        by_cases hy1' : y < 1
        · have hn1 : 1 ≤ n := le_trans hM (le_of_lt hMn)
          have h2n : (2 : ℕ) ≤ n := by omega
          have h2nR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n
          linarith
        · push Not at hy1'
          linarith
      dsimp [hfun]
      rw [if_pos hfar]
      have hratio_le : ((n : ℝ) + y) / |(n : ℝ) - y| ≤ 4 := by
        rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - y)]
        have hden : 0 < (n : ℝ) - y := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      have hc0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) :=
        cfun_nonneg_z4m7 hδ k n
      calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) *
            (((n : ℝ) + y) / |(n : ℝ) - y|)
          ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)) * 4 :=
            mul_le_mul_of_nonneg_left hratio_le hc0
        _ = 4 * cfun n := by dsimp [cfun]; ring
    · rw [if_neg hMn]
      have hc0 := hcf0 n
      linarith
  have htail_summ : Summable htail :=
    Summable.of_nonneg_of_le htail_nonneg htail_le (hcsum.mul_left 4)
  have htsum_eq : (∑' n : ℕ, hfun n) = (∑' n : ℕ, hmid n) + (∑' n : ℕ, htail n) := by
    rw [← hmid_summ.tsum_add htail_summ]
    exact tsum_congr (fun n => hdecomp n)
  have htail_bound : (∑' n : ℕ, htail n) ≤ 4 * (4 / δ ^ 2 + 4 / δ + 4) := by
    have hle := htail_summ.tsum_le_tsum htail_le (hcsum.mul_left 4)
    have hts : (∑' n : ℕ, 4 * cfun n) = 4 * (∑' n : ℕ, cfun n) := tsum_mul_left
    calc (∑' n : ℕ, htail n) ≤ ∑' n : ℕ, 4 * cfun n := hle
      _ = 4 * (∑' n : ℕ, cfun n) := hts
      _ ≤ 4 * (4 / δ ^ 2 + 4 / δ + 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          dsimp [cfun]
          exact sum_log_coeff_bound_z4m7 hδ hk
  have hgoal : (∑' n : ℕ, hfun n) ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 / δ ^ 2 + 4 / δ + 4) := by
    rw [htsum_eq]
    linarith
  have hfun_summ : Summable hfun := by
    have hs := hmid_summ.add htail_summ
    exact hs.congr (fun n => (hdecomp n).symm)
  exact ⟨hfun_summ, hgoal⟩

/-! ### The Perron error sum -/

lemma half_mul_div_rpow_z4m7 {y n c : ℝ} (hy : 0 < y) (hn : 0 < n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * (y / n) ^ c
      = y ^ c * (n : ℝ) ^ (-(1 / 2 + c)) := by
  rw [Real.div_rpow hy.le hn.le c]
  have hdiv : y ^ c / n ^ c = y ^ c * (n ^ c)⁻¹ := div_eq_mul_inv (y ^ c) (n ^ c)
  rw [hdiv, ← Real.rpow_neg hn.le c]
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * (y ^ c * (n : ℝ) ^ (-c))
      = y ^ c * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-c)) := by ring
    _ = y ^ c * (n : ℝ) ^ (-(1 / 2 : ℝ) + (-c)) := by rw [Real.rpow_add hn]
    _ = y ^ c * (n : ℝ) ^ (-(1 / 2 + c)) := by congr 2; ring

lemma far_term_le_z4m7 {N : ℕ} (hN : 3 ≤ N) {y : ℝ} (hy1 : 1 / 2 ≤ y)
    (hyN : y ≤ (2 : ℝ) ^ 20 * (N : ℝ)) {k : ℕ} (hk : k ≤ 1)
    {n : ℕ} (hfar : (1 : ℝ) ≤ |(n : ℝ) - y|) :
    (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
       else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
      ≤ (4 * ((2 : ℝ) ^ 20 * Real.exp 1) / (N : ℝ)) * y ^ (1 / 2 : ℝ) *
        ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / Real.log N)) *
          (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  by_cases hn0 : n = 0
  · subst hn0
    have hz_half : ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
      simpa using (Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num))
    have hz_delta : ((0 : ℕ) : ℝ) ^ (-(1 + 1 / Real.log N)) = 0 := by
      have hne : -(1 + 1 / Real.log (N : ℝ)) ≠ 0 := by
        have : 0 < 1 + 1 / Real.log (N : ℝ) := by positivity
        linarith
      simpa using (Real.zero_rpow (x := -(1 + 1 / Real.log N)) hne)
    have hB0 : (if y / ((0 : ℕ) : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
        else 2 * (y / ((0 : ℕ) : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / ((0 : ℕ) : ℝ))|))) = 0 := by
      have hz : (y / ((0 : ℕ) : ℝ)) = 0 := by rw [Nat.cast_zero, div_zero]
      rw [if_neg (by rw [hz]; norm_num), hz]
      have h0 : ((0 : ℝ) ^ ((1 / 2 : ℝ) + 1 / Real.log N)) = 0 :=
        Real.zero_rpow (x := (1 / 2 : ℝ) + 1 / Real.log N) (by positivity)
      rw [h0]
      ring
    rw [hB0, hz_half, hz_delta]
    simp
  · have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hrpos : 0 < y / (n : ℝ) := div_pos hypos hnpos
    have hcT : 1 / 2 + ((1 / 2 : ℝ) + 1 / Real.log N) / (N : ℝ) ≤ 4 := by
      have h1 : ((1 / 2 : ℝ) + 1 / Real.log N) ≤ 2 := by
        have hdiv : 1 / Real.log (N : ℝ) ≤ 1 := by
          rw [div_le_one hLpos]
          linarith
        linarith
      have hdiv2 : ((1 / 2 : ℝ) + 1 / Real.log N) / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hNpos]
        nlinarith
      linarith
    have hB := Bterm_le_smooth_z4m7 hypos hNpos hcT hn1
    have hdpos : (0 : ℝ) < |(n : ℝ) - y| := lt_of_lt_of_le zero_lt_one hfar
    have hnum0 : 0 ≤ (n : ℝ) + y := by
      have hn0R : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hratioN : ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
        ≤ (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
      have hpos2 : 0 < (N : ℝ) * |(n : ℝ) - y| := mul_pos hNpos hdpos
      calc ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
          ≤ ((n : ℝ) + y) / ((N : ℝ) * |(n : ℝ) - y|) := by
            apply div_le_div_of_nonneg_left hnum0 hpos2
            linarith
        _ = (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
            field_simp [ne_of_gt hNpos]
    have hBnonneg : 0 ≤ (if y / (n : ℝ) = 1 then
          1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
        else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))) := by
      by_cases hr : y / (n : ℝ) = 1
      · rw [if_pos hr]; positivity
      · rw [if_neg hr]
        apply mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hrpos.le _))
        exact le_min zero_le_one
          (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))
    have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      exact mul_nonneg
        (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
        (Real.rpow_nonneg hnpos.le _)
    have hcy := y_rpow_c_le_z4m7 hN hy1 hyN
    have hcy0 : 0 ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hypos.le _
    have hlogk0 : 0 ≤ (Real.log (n : ℝ)) ^ k :=
      pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k
    have hrp0 : 0 ≤ (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) :=
      Real.rpow_nonneg hrpos.le _
    have hrat0 : 0 ≤ ((n : ℝ) + y) / |(n : ℝ) - y| :=
      div_nonneg hnum0 (le_of_lt hdpos)
    calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
           else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
        ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (4 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))) :=
          mul_le_mul_of_nonneg_left hB hcoeff0
      _ ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (4 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
              ((1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|))) := by
          apply mul_le_mul_of_nonneg_left _ hcoeff0
          apply mul_le_mul_of_nonneg_left hratioN
          exact mul_nonneg (by norm_num) hrp0
      _ = (4 / (N : ℝ)) *
            ((Real.log (n : ℝ)) ^ k * ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N))) *
            (((n : ℝ) + y) / |(n : ℝ) - y|) := by ring
      _ = (4 / (N : ℝ)) *
            ((Real.log (n : ℝ)) ^ k *
              (y ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
                (n : ℝ) ^ (-(1 / 2 + ((1 / 2 : ℝ) + 1 / Real.log N))))) *
            (((n : ℝ) + y) / |(n : ℝ) - y|) := by
          rw [half_mul_div_rpow_z4m7 hypos hnpos]
      _ ≤ (4 / (N : ℝ)) *
            ((Real.log (n : ℝ)) ^ k *
              ((((2 : ℝ) ^ 20 * Real.exp 1) * y ^ (1 / 2 : ℝ)) *
                (n : ℝ) ^ (-(1 + 1 / Real.log N)))) *
            (((n : ℝ) + y) / |(n : ℝ) - y|) := by
          have hpow0 : 0 ≤ (n : ℝ) ^ (-(1 + 1 / Real.log N)) :=
            Real.rpow_nonneg hnpos.le _
          have hexp : -(1 / 2 + ((1 / 2 : ℝ) + 1 / Real.log N)) = -(1 + 1 / Real.log N) := by
            ring
          have h1 : y ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
                (n : ℝ) ^ (-(1 + 1 / Real.log N))
              ≤ (((2 : ℝ) ^ 20 * Real.exp 1) * y ^ (1 / 2 : ℝ)) *
                (n : ℝ) ^ (-(1 + 1 / Real.log N)) :=
            mul_le_mul_of_nonneg_right hcy hpow0
          have h2 : (Real.log (n : ℝ)) ^ k *
                (y ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
                  (n : ℝ) ^ (-(1 + 1 / Real.log N)))
              ≤ (Real.log (n : ℝ)) ^ k *
                ((((2 : ℝ) ^ 20 * Real.exp 1) * y ^ (1 / 2 : ℝ)) *
                  (n : ℝ) ^ (-(1 + 1 / Real.log N))) :=
            mul_le_mul_of_nonneg_left h1 hlogk0
          have hleft : (Real.log (n : ℝ)) ^ k *
                (y ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
                  (n : ℝ) ^ (-(1 / 2 + ((1 / 2 : ℝ) + 1 / Real.log N))))
              = (Real.log (n : ℝ)) ^ k *
                (y ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
                  (n : ℝ) ^ (-(1 + 1 / Real.log N))) := by rw [hexp]
          rw [hleft]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 / (N : ℝ))) hrat0
      _ = (4 * ((2 : ℝ) ^ 20 * Real.exp 1) / (N : ℝ)) * y ^ (1 / 2 : ℝ) *
            ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / Real.log N)) *
              (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
          field_simp [ne_of_gt hNpos]

lemma y_sqrt_le_z4m7 {N : ℕ} {y : ℝ} (hy1 : 1 / 2 ≤ y)
    (hyN : y ≤ (2 : ℝ) ^ 20 * (N : ℝ)) :
    y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hypos : 0 < y := by linarith
  have h := Real.rpow_le_rpow hypos.le hyN (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmul : ((2 : ℝ) ^ 20 * (N : ℝ)) ^ (1 / 2 : ℝ)
      = ((2 : ℝ) ^ 20) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using (Real.mul_rpow (x := (2 : ℝ) ^ 20) (y := (N : ℝ)) (z := (1 / 2 : ℝ))
      (by positivity) (Nat.cast_nonneg N))
  have h2 : ((2 : ℝ) ^ 20) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ 10 := by
    rw [← Real.rpow_natCast (2 : ℝ) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((20 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hmul, h2] at h
  exact h

lemma err_term_nonneg_z4m7 {N : ℕ} (hN : 3 ≤ N) {y : ℝ} (hy1 : 1 / 2 ≤ y)
    (k n : ℕ) :
    0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
       else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
          min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))) := by
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hypos : 0 < y := by linarith
  by_cases hn0 : n = 0
  · subst hn0
    have hz : ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
      simpa using (Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num))
    rw [hz]
    simp
  · have hn1 : 1 ≤ n := by omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
        (Real.rpow_nonneg hnpos.le _)
    apply mul_nonneg hcoeff0
    by_cases hr : y / (n : ℝ) = 1
    · rw [if_pos hr]; positivity
    · rw [if_neg hr]
      apply mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (div_nonneg hypos.le hnpos.le) _))
      exact le_min zero_le_one
        (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))

lemma error_sum_bound_z4m7 :
    ∃ Nerr : ℝ, 3 ≤ Nerr ∧ ∀ (N : ℕ) (k : ℕ), Nerr ≤ N → k ≤ 1 →
      ∀ y : ℝ, 1 / 2 ≤ y → y ≤ (2 : ℝ) ^ 20 * (N : ℝ) →
      (∑' n : ℕ, (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
           min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))))
        ≤ 64 := by
  let C0 : ℝ := 4 * ((2 : ℝ) ^ 20 * Real.exp 1) * (2 : ℝ) ^ 10
  let D : ℝ := C0 * 1625
  obtain ⟨X, hX1, hX⟩ := log_pow_small_z4m7 2 (1 / 2 : ℝ) D (by norm_num)
  refine ⟨max X 3, le_max_right _ _, fun N k hN hk y hy1 hyN => ?_⟩
  have hNX : X ≤ (N : ℝ) := le_trans (le_max_left X 3) hN
  have hN3R : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right X 3) hN
  have hN3 : 3 ≤ N := by exact_mod_cast hN3R
  have hNR : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  set L : ℝ := Real.log (N : ℝ) with hL
  let err : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if y / (n : ℝ) = 1 then 1 / 2 + (1 / 2 + 1 / Real.log N) / (N : ℝ)
       else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / Real.log N) *
         min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))
  change (∑' n : ℕ, err n) ≤ 64
  let nearF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then err n else 0
  let farF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then 0 else err n
  have hsplit : ∀ n, err n = nearF n + farF n := by
    intro n
    dsimp [nearF, farF]
    by_cases h : |(n : ℝ) - y| < 1
    · simp [h]
    · simp [h]
  have hy0 : 0 ≤ y := by linarith
  set V : ℕ := ⌊y⌋₊ with hV
  have hnear_summ : Summable nearF := by
    apply summable_of_ne_finset_zero (s := ({V, V + 1} : Finset ℕ))
    intro n hn
    have hnot : ¬ |(n : ℝ) - y| < 1 := by
      intro hlt
      have hmem := near_eq_floor_or_succ_z4m7 hy0 hlt
      apply hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h
      · left; exact h
      · right; exact h
    simp [nearF, hnot]
  have hnear_bound : (∑' n : ℕ, nearF n) ≤ 32 := by
    exact near_error_sum_le_z4m7 hN3 hy1 hk
  let Cy : ℝ := (2 : ℝ) ^ 20 * Real.exp 1
  let Kfac : ℝ := (4 * Cy / (N : ℝ)) * y ^ (1 / 2 : ℝ)
  let hfun : ℕ → ℝ := fun n => if (1 : ℝ) ≤ |(n : ℝ) - y| then
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / Real.log N)) *
        (((n : ℝ) + y) / |(n : ℝ) - y|) else 0
  have hδ : 0 < 1 / Real.log N := by positivity
  obtain ⟨hhfun_summ_raw, hhfun_bound_raw⟩ := kernel_sum_le_z4m7 hy1 hδ hk
  have hhfun_summ : Summable hfun := by
    simpa [hfun] using hhfun_summ_raw
  have hδeq : (4 : ℝ) / (1 / Real.log (N : ℝ)) ^ 2 + 4 / (1 / Real.log (N : ℝ)) + 4
      = 4 * L ^ 2 + 4 * L + 4 := by
    have hLne : L ≠ 0 := ne_of_gt hLpos
    rw [← hL]
    field_simp [ne_of_gt hLpos]
  have hhfun_bound : (∑' n : ℕ, hfun n)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4) := by
    have h := hhfun_bound_raw
    rw [hδeq] at h
    simpa [hfun, hL] using h
  have hfar_nonneg : ∀ n, 0 ≤ farF n := by
    intro n
    dsimp [farF]
    by_cases h : |(n : ℝ) - y| < 1
    · simp [h]
    · simp [h]
      exact err_term_nonneg_z4m7 hN3 hy1 k n
  have hfar_le : ∀ n, farF n ≤ Kfac * hfun n := by
    intro n
    by_cases hnear : |(n : ℝ) - y| < 1
    · have hnotfar : ¬ (1 : ℝ) ≤ |(n : ℝ) - y| := by linarith
      dsimp [farF, hfun]
      rw [if_pos hnear, if_neg hnotfar]
      simp
    · have hfar : (1 : ℝ) ≤ |(n : ℝ) - y| := by
        have := not_lt.mp hnear
        exact this
      dsimp [farF, err, hfun, Kfac, Cy]
      rw [if_neg hnear, if_pos hfar]
      exact far_term_le_z4m7 hN3 hy1 hyN hk hfar
  have hK0 : 0 ≤ Kfac := by
    dsimp [Kfac, Cy]
    have : (0 : ℝ) ≤ y ^ (1 / 2 : ℝ) := Real.rpow_nonneg hypos.le _
    positivity
  have hfar_summ : Summable farF :=
    Summable.of_nonneg_of_le hfar_nonneg hfar_le (hhfun_summ.mul_left Kfac)
  have hfar_bound : (∑' n : ℕ, farF n)
      ≤ Kfac * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4)) := by
    have hle := hfar_summ.tsum_le_tsum hfar_le (hhfun_summ.mul_left Kfac)
    have hts : (∑' n : ℕ, Kfac * hfun n) = Kfac * (∑' n : ℕ, hfun n) := tsum_mul_left
    rw [hts] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hhfun_bound hK0)
  have h2ypos : 0 < 2 * y := by linarith
  have hlog2y_le : Real.log (2 * y) ≤ L + 21 := by
    have hle : 2 * y ≤ (2 : ℝ) ^ 21 * (N : ℝ) := by
      have h1 : 2 * y ≤ 2 * ((2 : ℝ) ^ 20 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hyN (by norm_num)
      calc 2 * y ≤ 2 * ((2 : ℝ) ^ 20 * (N : ℝ)) := h1
        _ = (2 : ℝ) ^ 21 * (N : ℝ) := by ring
    have hlog := Real.log_le_log h2ypos hle
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow] at hlog
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h21 : (21 : ℝ) * Real.log 2 ≤ 21 := by nlinarith
    have hNlog : Real.log (N : ℝ) = L := by rw [hL]
    push_cast at hlog
    linarith
  have hBk_le : 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4)
      ≤ 13000 * (L + 1) ^ 2 := by
    have h1 : 1 + Real.log (2 * y) ≤ 23 * (L + 1) := by linarith
    have h10 : 0 ≤ 1 + Real.log (2 * y) := by
      have : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
      linarith
    have h1sq : (1 + Real.log (2 * y)) ^ 2 ≤ (23 * (L + 1)) ^ 2 :=
      pow_le_pow_left₀ h10 h1 2
    have h1L : 0 ≤ L + 1 := by linarith
    have hS : 4 * L ^ 2 + 4 * L + 4 ≤ 4 * (L + 1) ^ 2 := by nlinarith
    nlinarith [h1sq, hS, h1L]
  have hyhalf := y_sqrt_le_z4m7 hy1 hyN
  have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (N : ℝ)).symm
    rw [div_eq_mul_inv, hNinv, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hKfac_le : Kfac ≤ C0 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (0 : ℝ) ≤ 4 * Cy / (N : ℝ) := by
      dsimp [Cy]; positivity
    calc Kfac = (4 * Cy / (N : ℝ)) * y ^ (1 / 2 : ℝ) := rfl
      _ ≤ (4 * Cy / (N : ℝ)) * ((2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hyhalf h1
      _ = (4 * Cy * (2 : ℝ) ^ 10) * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by ring
      _ = (4 * Cy * (2 : ℝ) ^ 10) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hNhalf]
      _ = C0 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by dsimp [C0, Cy]
  have hBk0 : 0 ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4) := by
    have : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
    positivity
  have hNinv_nonneg : 0 ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hNpos.le _
  have hKprod_le : Kfac * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4))
      ≤ C0 * 13000 * (4 * L ^ 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc Kfac * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4))
        ≤ Kfac * (13000 * (L + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hBk_le hK0
      _ ≤ (C0 * (N : ℝ) ^ (-(1 / 2 : ℝ))) * (13000 * (L + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hKfac_le (by positivity)
      _ = C0 * 13000 * ((L + 1) ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ C0 * 13000 * ((4 * L ^ 2) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hNinv_nonneg
          have hL1' : 1 ≤ L := hL1
          nlinarith
      _ = C0 * 13000 * (4 * L ^ 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  have hXprop := hX (N : ℝ) hNX
  have hD_le : D * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    simpa [L] using hXprop
  have hfar_le32 : Kfac * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4)) ≤ 32 := by
    have h32 : (32 : ℝ) * (D * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) ≤ 32 := by
      nlinarith [hD_le]
    have hDeq : (32 : ℝ) * D = C0 * 13000 * 4 := by dsimp [D]; ring
    calc Kfac * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (4 * L ^ 2 + 4 * L + 4))
        ≤ C0 * 13000 * (4 * L ^ 2) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := hKprod_le
      _ = (C0 * 13000 * 4) * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ = (32 : ℝ) * (D * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [← hDeq]; ring
      _ ≤ 32 := h32
  have hsumm_err : Summable err := by
    have hs := hnear_summ.add hfar_summ
    exact hs.congr (fun n => (hsplit n).symm)
  have htsum_eq : (∑' n : ℕ, err n) = (∑' n : ℕ, nearF n) + (∑' n : ℕ, farF n) := by
    rw [← hnear_summ.tsum_add hfar_summ]
    exact tsum_congr (fun n => hsplit n)
  rw [htsum_eq]
  linarith [hnear_bound, hfar_bound, hfar_le32]

/-! ### Horizontal kernel bound and the rectangle shift -/

lemma K_horiz_bound_z4m7 {x u T : ℝ} (hx : 0 < x) (hu : 0 ≤ u) (hT : 0 < T) :
    ‖dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
        ((u : ℂ) + (T : ℂ) * Complex.I)‖
      ≤ 2 * (2 * x) ^ u / T := by
  set w : ℂ := (u : ℂ) + (T : ℂ) * Complex.I with hw
  have hw0 : w ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [hw] at this
    linarith
  rw [K_eq_z4m7 x w hw0, norm_div]
  have hRe : w.re = u := by simp [hw]
  have hnormA : ‖((2 * x : ℝ) : ℂ) ^ w‖ = (2 * x) ^ u := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * x) w, hRe]
  have hnormB : ‖(x : ℂ) ^ w‖ = x ^ u := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx w, hRe]
  have hxu_le : x ^ u ≤ (2 * x) ^ u :=
    Real.rpow_le_rpow hx.le (by linarith) hu
  have hnum : ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ 2 * (2 * x) ^ u := by
    have h := norm_sub_le (((2 * x : ℝ) : ℂ) ^ w) ((x : ℂ) ^ w)
    rw [hnormA, hnormB] at h
    linarith
  have hden : T ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    have him : w.im = T := by simp [hw]
    rw [him, abs_of_pos hT] at h
    exact h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [div_le_div_iff₀ hwpos hT]
  calc ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ * T
      ≤ (2 * (2 * x) ^ u) * T := mul_le_mul_of_nonneg_right hnum hT.le
    _ ≤ (2 * (2 * x) ^ u) * ‖w‖ := mul_le_mul_of_nonneg_left hden (by positivity)

lemma contour_shift_diff_z4m7 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {k : ℕ} (hk : k ≤ 1) {x t c T : ℝ} (hx : 0 < x) (hc : 0 < c) (hT : 0 < T) :
    let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
    let K : ℂ → ℂ := dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℂ) * Complex.I)
    ‖((1 / (2 * π) : ℂ) * ∫ v in (-T)..T,
        G (s0 + ((c : ℂ) + (v : ℂ) * Complex.I)) * K ((c : ℂ) + (v : ℂ) * Complex.I))
      - ((1 / (2 * π) : ℂ) * ∫ v in (-T)..T,
        G (s0 + ((v : ℂ) * Complex.I)) * K ((v : ℂ) * Complex.I))‖
      ≤ (1 / (2 * π)) * (∫ u in (0 : ℝ)..c,
          (‖G (s0 + ((u : ℂ) + (T : ℂ) * Complex.I)) *
              K ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖G (s0 + ((u : ℂ) - (T : ℂ) * Complex.I)) *
              K ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
  intro G K s0
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hGdiff : Differentiable ℂ G := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [G, pow_zero, one_mul, iteratedDeriv_zero]
      exact hL
    · simp only [G, pow_one, iteratedDeriv_one]
      exact hL.deriv.const_mul (-1)
  have hKdiff : Differentiable ℂ K := K_diff_z4m7 x hx
  let F : ℂ → ℂ := fun w => G (s0 + w) * K w
  have hFdiff : Differentiable ℂ F := by
    dsimp [F]
    have hGcomp : Differentiable ℂ (fun w : ℂ => G (s0 + w)) :=
      hGdiff.comp (by fun_prop)
    exact hGcomp.mul hKdiff
  have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
    ((0 : ℂ) - (T : ℂ) * Complex.I) ((c : ℂ) + (T : ℂ) * Complex.I)
    hFdiff.differentiableOn
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.sub_im, Complex.mul_im,
    Complex.add_im, Complex.zero_re, Complex.zero_im] at hC
  simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_sub, zero_add,
    Complex.ofReal_zero, neg_zero] at hC
  set Hlo : ℂ := ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) with hHlo
  set Hhi : ℂ := ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) + (T : ℂ) * Complex.I) with hHhi
  set VcI : ℂ := ∫ y : ℝ in (-T)..T, F ((c : ℂ) + (y : ℂ) * Complex.I) with hVcI
  set V0I : ℂ := ∫ y : ℝ in (-T)..T, F ((y : ℂ) * Complex.I) with hV0I
  have hC' : Hlo - Hhi + Complex.I * (VcI - V0I) = 0 := by
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hrel : VcI - V0I = Complex.I * (Hlo - Hhi) := by
    have h2 : Complex.I * (VcI - V0I) = -(Hlo - Hhi) := by linear_combination hC'
    calc VcI - V0I
        = -(Complex.I) * (Complex.I * (VcI - V0I)) := by
            rw [← mul_assoc, neg_mul, Complex.I_mul_I]; ring
      _ = -(Complex.I) * (-(Hlo - Hhi)) := by rw [h2]
      _ = Complex.I * (Hlo - Hhi) := by ring
  have hHlo_eq : Hlo = ∫ x : ℝ in (0 : ℝ)..c, F ((x : ℂ) - (T : ℂ) * Complex.I) := by
    rw [hHlo]
    apply intervalIntegral.integral_congr
    intro x _
    have harg : (x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I = (x : ℂ) - (T : ℂ) * Complex.I := by
      push_cast
      ring
    exact congrArg F harg
  have hval_c : (∫ v : ℝ in (-T)..T,
      G (s0 + ((c : ℂ) + (v : ℂ) * Complex.I)) * K ((c : ℂ) + (v : ℂ) * Complex.I)) = VcI := rfl
  have hval_0 : (∫ v : ℝ in (-T)..T,
      G (s0 + ((v : ℂ) * Complex.I)) * K ((v : ℂ) * Complex.I)) = V0I := rfl
  have hrhs : (∫ u : ℝ in (0 : ℝ)..c,
        (‖G (s0 + ((u : ℂ) + (T : ℂ) * Complex.I)) *
            K ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖G (s0 + ((u : ℂ) - (T : ℂ) * Complex.I)) *
            K ((u : ℂ) - (T : ℂ) * Complex.I)‖))
      = (∫ u : ℝ in (0 : ℝ)..c,
        (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := rfl
  have hFcont : Continuous F := hFdiff.continuous
  have hcontTop : Continuous (fun u : ℝ => ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖) :=
    (hFcont.comp (Complex.continuous_ofReal.add continuous_const)).norm
  have hcontBot : Continuous (fun u : ℝ => ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖) :=
    (hFcont.comp (Complex.continuous_ofReal.sub continuous_const)).norm
  have hHhi_norm : ‖Hhi‖ ≤ ∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖ := by
    rw [hHhi]
    exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt hc)
  have hHlo_norm : ‖Hlo‖ ≤ ∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖ := by
    rw [hHlo_eq]
    exact intervalIntegral.norm_integral_le_integral_norm (le_of_lt hc)
  have hnorm_rel : ‖VcI - V0I‖ ≤ ‖Hlo‖ + ‖Hhi‖ := by
    rw [hrel, norm_mul, Complex.norm_I, one_mul]
    exact norm_sub_le Hlo Hhi
  have hcoefnorm : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hRHSint : (∫ u : ℝ in (0 : ℝ)..c,
        (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
         + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖))
      = (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖)
        + (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖) := by
    rw [intervalIntegral.integral_add (hcontTop.intervalIntegrable 0 c)
      (hcontBot.intervalIntegrable 0 c)]
  have hv_c : VcI = (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I)) := rfl
  have hv_0 : V0I = (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I)) := rfl
  have hrelF : (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
        - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))
      = Complex.I * (Hlo - Hhi) := by
    simpa only [hv_c, hv_0] using hrel
  have hgoalF : ‖(1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
        - (1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖
      ≤ (1 / (2 * π)) * (∫ u : ℝ in (0 : ℝ)..c,
          (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
    calc ‖(1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
          - (1 / (2 * π) : ℂ) * (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖
        = ‖(1 / (2 * π) : ℂ) * ((∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
            - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I)))‖ := by
            congr 1
            ring
      _ = ‖(1 / (2 * π) : ℂ)‖ * ‖(∫ v : ℝ in (-T)..T, F ((c : ℂ) + (v : ℂ) * Complex.I))
            - (∫ v : ℝ in (-T)..T, F ((v : ℂ) * Complex.I))‖ := norm_mul _ _
      _ ≤ (1 / (2 * π)) * (‖Hlo‖ + ‖Hhi‖) := by
          rw [hcoefnorm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hrelF, norm_mul, Complex.norm_I, one_mul]
          exact norm_sub_le Hlo Hhi
      _ ≤ (1 / (2 * π)) * ((∫ u : ℝ in (0 : ℝ)..c,
            ‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖)
          + (∫ u : ℝ in (0 : ℝ)..c, ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hHhi_norm, hHlo_norm]
      _ = (1 / (2 * π)) * (∫ u : ℝ in (0 : ℝ)..c,
          (‖F ((u : ℂ) + (T : ℂ) * Complex.I)‖
           + ‖F ((u : ℂ) - (T : ℂ) * Complex.I)‖)) := by rw [hRHSint]
  simpa only [F, ← hv_c, ← hv_0] using hgoalF

end

end LeanLab.Zhan1991
