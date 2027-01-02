/-
Pure real-analysis helper lemmas for SPLIT_majorIntegral_asymptotic_residual.
Local convolution cutoff shape bound. No LeanLab imports. Names end _k7q2.
-/
import Mathlib

open MeasureTheory Real Set Filter
open scoped Convolution Topology

namespace LeanLab.Hathi2021.Decomp570aLeavesMajor

theorem b_mul_b_eq_k7q2 {M X t v : ℝ} (hM : 0 < M) (h2M : 2 * M ≤ t) (htX : t ≤ X) :
    (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
      (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v) =
    if v ∈ Set.Icc M (t - M) then
      (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ) else 0 := by
  rw [Set.indicator_apply, Set.indicator_apply]
  by_cases hv : v ∈ Set.Icc M X
  · by_cases htv : t - v ∈ Set.Icc M X
    · have hvmem : v ∈ Set.Icc M (t - M) := by
        simp only [Set.mem_Icc] at hv htv ⊢
        constructor
        · exact hv.1
        · linarith [htv.1]
      have hmem : v ∈ Set.Icc M (t - M) := hvmem
      rw [if_pos hv, if_pos htv, if_pos hmem]
      have hpos1 : 0 ≤ v := by linarith [hv.1]
      have hpos2 : 0 ≤ t - v := by linarith [htv.1]
      have hsq : Real.sqrt (v * (t - v)) = Real.sqrt v * Real.sqrt (t - v) :=
        Real.sqrt_mul hpos1 _
      rw [hsq]
      have hsv : Real.sqrt v ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [hv.1])
      have hstv : Real.sqrt (t - v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [htv.1])
      push_cast
      field_simp [hsv, hstv]
      norm_num
    · have hnot : v ∉ Set.Icc M (t - M) := by
        intro hvm
        apply htv
        simp only [Set.mem_Icc] at hvm ⊢
        constructor <;> nlinarith [hvm.1, hvm.2, hM]
      rw [if_pos hv, if_neg htv, if_neg hnot, mul_zero]
  · have hnot : v ∉ Set.Icc M (t - M) := by
      intro hvm
      apply hv
      simp only [Set.mem_Icc] at hvm ⊢
      constructor
      · exact hvm.1
      · linarith [hvm.2, h2M]
    rw [if_neg hv, if_neg hnot, zero_mul]

theorem w_inner_eq_k7q2 {M X t : ℝ} (hM : 0 < M) (h2M : 2 * M ≤ t) (htX : t ≤ X) :
    (∫ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v)) =
      ∫ v in Set.Icc M (t - M),
        (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ) := by
  have hcongr : ∀ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v) =
      (Set.Icc M (t - M)).indicator (fun v => (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ)) v := by
    intro v
    rw [b_mul_b_eq_k7q2 hM h2M htX, Set.indicator_apply]
  simp_rw [hcongr]
  rw [integral_indicator measurableSet_Icc]

theorem w_zero_of_lt_two_M_k7q2 {M X t : ℝ} (hM : 0 < M) (h2X : 2 * X < t ∨ t < 2 * M)
    (hMX : M ≤ X) :
    (∫ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v)) = 0 := by
  rcases h2X with hbig | hsmall
  · have hzero : ∀ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v) = 0 := by
      intro v
      rw [Set.indicator_apply, Set.indicator_apply]
      by_cases hv : v ∈ Set.Icc M X
      · rw [if_pos hv]
        have hnot : t - v ∉ Set.Icc M X := by
          simp only [Set.mem_Icc] at hv ⊢
          intro h
          linarith [hv.2, h.1]
        rw [if_neg hnot, mul_zero]
      · rw [if_neg hv, zero_mul]
    simp_rw [hzero]
    simp
  · have hzero : ∀ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v) = 0 := by
      intro v
      rw [Set.indicator_apply, Set.indicator_apply]
      by_cases htv : t - v ∈ Set.Icc M X
      · rw [if_pos htv]
        have hnot : v ∉ Set.Icc M X := by
          simp only [Set.mem_Icc] at htv ⊢
          intro h
          linarith [htv.2, h.1]
        rw [if_neg hnot, zero_mul]
      · rw [if_neg htv, mul_zero]
    simp_rw [hzero]
    simp

theorem inner_sqrt_integral_k7q2 {M t : ℝ} (hM : 0 < M) (h2M : 2 * M ≤ t) :
    (∫ v in Set.Icc M (t - M), (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ)) =
      ((Real.pi / 4 - Real.arcsin (Real.sqrt (M / t))) : ℂ) := by
  have htpos : 0 < t := by linarith
  have hMt : M ≤ t - M := by linarith
  have hsub : t - M < t := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMt]
  let H : ℝ → ℝ := fun v => Real.arcsin (Real.sqrt (v / t)) / 2
  have hderiv_basic : ∀ v ∈ Set.uIcc M (t - M),
      HasDerivAt H (4 * Real.sqrt (v * (t - v)))⁻¹ v := by
    intro v hv
    have hvM : 0 < v := lt_of_lt_of_le hM (Set.uIcc_of_le hMt ▸ hv).1
    have hvt : v < t := lt_of_le_of_lt (Set.uIcc_of_le hMt ▸ hv).2 hsub
    have hv0t : 0 < v / t := div_pos hvM htpos
    have hratio_lt : v / t < 1 := (div_lt_one htpos).mpr hvt
    have hne1 : Real.sqrt (v / t) ≠ 1 := by
      intro h
      have hsq := congrArg (fun x : ℝ => x ^ 2) h
      rw [Real.sq_sqrt (le_of_lt hv0t)] at hsq
      norm_num at hsq
      exact (ne_of_lt hratio_lt) hsq
    have hnegs : Real.sqrt (v / t) ≠ -1 := by
      have := Real.sqrt_nonneg (v / t); linarith
    have h1 : HasDerivAt (fun v : ℝ => v / t) (1 / t) v := by
      simpa using (hasDerivAt_id v).div_const t
    have hcomp2 : HasDerivAt ((fun x : ℝ => Real.sqrt x) ∘ (fun v : ℝ => v / t))
        (1 / (2 * Real.sqrt (v / t)) * (1 / t)) v :=
      (Real.hasDerivAt_sqrt hv0t.ne').comp v h1
    have h2 : HasDerivAt (fun v : ℝ => Real.sqrt (v / t))
        (1 / (2 * Real.sqrt (v / t)) * (1 / t)) v := by
      simpa [Function.comp_def] using hcomp2
    have hcomp3 : HasDerivAt (fun v : ℝ => Real.arcsin (Real.sqrt (v / t)))
        ((1 / Real.sqrt (1 - (Real.sqrt (v / t)) ^ 2)) *
          (1 / (2 * Real.sqrt (v / t)) * (1 / t))) v := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arcsin hnegs hne1).comp v h2
    have h4 : HasDerivAt H
        (((1 / Real.sqrt (1 - (Real.sqrt (v / t)) ^ 2)) *
          (1 / (2 * Real.sqrt (v / t)) * (1 / t))) / 2) v := by
      dsimp [H]
      exact hcomp3.div_const 2
    convert h4 using 1
    have hsq : Real.sqrt (1 - (Real.sqrt (v / t)) ^ 2) = Real.sqrt (t - v) / Real.sqrt t := by
      have h1' : 1 - (Real.sqrt (v / t)) ^ 2 = (t - v) / t := by
        rw [Real.sq_sqrt (le_of_lt hv0t)]
        field_simp [htpos.ne']
      rw [h1', Real.sqrt_div (by linarith : 0 ≤ t - v)]
    have hsqv : Real.sqrt (v / t) = Real.sqrt v / Real.sqrt t := Real.sqrt_div (le_of_lt hvM) t
    have hsqrt_prod : Real.sqrt (v * (t - v)) = Real.sqrt v * Real.sqrt (t - v) :=
      Real.sqrt_mul (le_of_lt hvM) (t - v)
    rw [hsq, hsqv, hsqrt_prod]
    have hsv : Real.sqrt v ≠ 0 := Real.sqrt_ne_zero'.mpr hvM
    have hstv : Real.sqrt (t - v) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith : 0 < t - v)
    have hst : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
    field_simp [hsv, hstv, hst]
    rw [Real.sq_sqrt htpos.le]
    ring
  have hint : IntervalIntegrable (fun v : ℝ => (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ)) volume M (t - M) := by
    have hsqrtcont : ContinuousOn (fun v : ℝ => Real.sqrt (v * (t - v))) (Set.uIcc M (t - M)) :=
      (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
    have hinv_nz : ∀ v ∈ Set.uIcc M (t - M), (4 : ℝ) * Real.sqrt (v * (t - v)) ≠ 0 := by
      intro v hv
      have h1 := (Set.uIcc_of_le hMt ▸ hv).1
      have h2 := (Set.uIcc_of_le hMt ▸ hv).2
      have hvpos : 0 < v := lt_of_lt_of_le hM h1
      have htvpos : 0 < t - v := by linarith
      have hpos : 0 < Real.sqrt (v * (t - v)) := Real.sqrt_pos.mpr (mul_pos hvpos htvpos)
      positivity
    have hcontR : ContinuousOn (fun v : ℝ => (4 * Real.sqrt (v * (t - v)))⁻¹)
        (Set.uIcc M (t - M)) :=
      (continuousOn_const.mul hsqrtcont).inv₀ hinv_nz
    have hcont : ContinuousOn (fun v : ℝ => (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ))
        (Set.uIcc M (t - M)) :=
      Complex.continuous_ofReal.comp_continuousOn hcontR
    exact hcont.intervalIntegrable
  have hHc : ContinuousOn H (Set.uIcc M (t - M)) :=
    fun v hv => (hderiv_basic v hv).continuousAt.continuousWithinAt
  have hHcont : ContinuousOn (fun v : ℝ => ((H v : ℝ) : ℂ)) (Set.uIcc M (t - M)) :=
    Complex.continuous_ofReal.comp_continuousOn hHc
  have hderiv_complex : ∀ v ∈ Set.uIcc M (t - M),
      HasDerivAt (fun v : ℝ => ((H v : ℝ) : ℂ)) (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ) v := by
    intro v hv
    exact (hderiv_basic v hv).ofReal_comp
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => ((H v : ℝ) : ℂ))
    (f' := fun v : ℝ => (((4 * Real.sqrt (v * (t - v)))⁻¹ : ℝ) : ℂ))
    hderiv_complex hint
  rw [hmain]
  have hup : Real.arcsin (Real.sqrt ((t - M) / t)) = Real.pi / 2 - Real.arcsin (Real.sqrt (M / t)) := by
    have hposM : 0 ≤ M / t := div_nonneg hM.le htpos.le
    let θ := Real.arcsin (Real.sqrt (M / t))
    have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
    have hsin : Real.sin (Real.pi / 2 - θ) = Real.sqrt ((t - M) / t) := by
      rw [Real.sin_pi_div_two_sub, Real.cos_arcsin]
      rw [Real.sq_sqrt hposM]
      congr 1
      field_simp [htpos.ne']
    have hrange : Real.pi / 2 - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    have := Real.arcsin_eq_of_sin_eq hsin hrange
    exact this
  simp only [H]
  rw [hup]
  push_cast
  ring

theorem w_explicit_k7q2 {M X t : ℝ} (hM : 0 < M) (hMX : M ≤ X)
    (h2M : 2 * M ≤ t) (htX : t ≤ X) :
    (∫ v, (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) v *
        (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ)) (t - v)) =
      ((Real.pi / 4 : ℝ) : ℂ) - ((Real.arcsin (Real.sqrt (M / t)) : ℝ) : ℂ) := by
  rw [w_inner_eq_k7q2 hM h2M htX, inner_sqrt_integral_k7q2 hM h2M]
  congr 1
  push_cast
  ring

theorem conv_outer_eq_k7q2 {M X m : ℝ} (hM : 0 < M) (hMX : M ≤ X)
    (hmX : m ≤ X) (hm : 3 * M < m) :
    let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
    let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
    ((b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ⋆[ContinuousLinearMap.mul ℂ ℂ] a) m =
      (∫ t in (2 * M)..(m - M),
        (((Real.pi / 4 - Real.arcsin (Real.sqrt (M / t))) : ℝ) : ℂ)) := by
  intro a b
  have h2Mm : 2 * M ≤ m - M := by linarith
  rw [convolution_mul]
  have hpt : ∀ t : ℝ, (b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) t * a (m - t) =
      (Set.Icc (2 * M) (m - M)).indicator (fun t =>
        (b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) t) t := by
    intro t
    by_cases hmem : t ∈ Set.Icc (2 * M) (m - M)
    · rw [Set.indicator_of_mem hmem]
      have hm1 : M ≤ m - t := by linarith [hmem.2]
      have hm2 : m - t ≤ X := by linarith [hmem.1]
      have hat : a (m - t) = 1 := by
        dsimp [a]
        rw [Set.indicator_of_mem]
        exact ⟨hm1, hm2⟩
      rw [hat, mul_one]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hlt : t < 2 * M
      · have hw0 : (b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) t = 0 := by
          rw [convolution_mul]
          exact w_zero_of_lt_two_M_k7q2 hM (Or.inr hlt) hMX
        rw [hw0, zero_mul]
      · have hgt : m - M < t := by
          by_contra hle
          exact hmem ⟨le_of_not_gt hlt, le_of_not_gt hle⟩
        have ha0 : a (m - t) = 0 := by
          dsimp [a]
          rw [Set.indicator_of_notMem]
          intro hmem2
          have : M ≤ m - t := hmem2.1
          linarith
        rw [ha0, mul_zero]
  simp_rw [hpt]
  rw [integral_indicator measurableSet_Icc]
  have hsetIcc : (∫ t in Set.Icc (2 * M) (m - M),
      (b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) t) =
      ∫ t in (2 * M)..(m - M), (b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2Mm]
  rw [hsetIcc]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le h2Mm] at ht
  have h2M : 2 * M ≤ t := ht.1
  have htle : t ≤ m - M := ht.2
  have htX : t ≤ X := by linarith [hMX, hmX]
  rw [convolution_mul]
  dsimp only [b]
  beta_reduce
  rw [Complex.ofReal_sub]
  exact w_explicit_k7q2 hM hMX h2M htX

theorem arcsin_sqrt_antideriv_k7q2 {M : ℝ} (hM : 0 < M) :
    ∀ u ∈ Set.Ioi M,
      HasDerivAt (fun u : ℝ => u * Real.arcsin (Real.sqrt (M / u)) + Real.sqrt (M * (u - M)))
        (Real.arcsin (Real.sqrt (M / u))) u := by
  intro u hu
  have huM : M < u := hu
  have hu0 : 0 < u := lt_trans hM huM
  have hune : u ≠ 0 := hu0.ne'
  have hMu0 : 0 < M / u := div_pos hM hu0
  have hMult : M / u < 1 := (div_lt_one hu0).mpr huM
  have hz1 : Real.sqrt (M / u) ≠ 1 := by
    intro h
    have hsq := congrArg (fun x : ℝ => x ^ 2) h
    rw [Real.sq_sqrt hMu0.le] at hsq
    norm_num at hsq
    exact (ne_of_lt hMult) hsq
  have hzneg : Real.sqrt (M / u) ≠ -1 := by
    have := Real.sqrt_nonneg (M / u); linarith
  have hdiv : HasDerivAt (fun u : ℝ => M / u) (-M / u ^ 2) u := by
    have hinv := (hasDerivAt_inv hune).const_mul M
    convert hinv using 1
    · ext x
      rw [div_eq_mul_inv]
    · field_simp [hune]
  have hsqrtcomp : HasDerivAt ((fun x : ℝ => Real.sqrt x) ∘ (fun u : ℝ => M / u))
      (1 / (2 * Real.sqrt (M / u)) * (-M / u ^ 2)) u :=
    (Real.hasDerivAt_sqrt hMu0.ne').comp u hdiv
  have hzderiv : HasDerivAt (fun u : ℝ => Real.sqrt (M / u))
      (1 / (2 * Real.sqrt (M / u)) * (-M / u ^ 2)) u := by
    simpa [Function.comp_def] using hsqrtcomp
  have harcsin : HasDerivAt (fun u : ℝ => Real.arcsin (Real.sqrt (M / u)))
      ((1 / Real.sqrt (1 - (Real.sqrt (M / u)) ^ 2)) *
        (1 / (2 * Real.sqrt (M / u)) * (-M / u ^ 2))) u := by
    have h := (Real.hasDerivAt_arcsin hzneg hz1).comp u hzderiv
    simpa [Function.comp_def] using h
  have hlin : HasDerivAt (fun u : ℝ => M * (u - M)) M u := by
    have hid : HasDerivAt (fun u : ℝ => u - M) 1 u := (hasDerivAt_id u).sub_const M
    have h := (hasDerivAt_const (x := u) M).mul hid
    convert h using 1
    ring
  have hprodpos : 0 < M * (u - M) := mul_pos hM (by linarith)
  have hsqrt2 : HasDerivAt (fun u : ℝ => Real.sqrt (M * (u - M)))
      (1 / (2 * Real.sqrt (M * (u - M))) * M) u := by
    have h := (Real.hasDerivAt_sqrt hprodpos.ne').comp u hlin
    simpa [Function.comp_def] using h
  have hmul : HasDerivAt (fun u : ℝ => u * Real.arcsin (Real.sqrt (M / u)))
      (Real.arcsin (Real.sqrt (M / u)) + u *
        (1 / Real.sqrt (1 - (Real.sqrt (M / u)) ^ 2) *
          (1 / (2 * Real.sqrt (M / u)) * (-M / u ^ 2)))) u := by
    have h := (hasDerivAt_id u).mul harcsin
    convert h using 1
    · ext x
      simp [Pi.mul_apply, id_eq]
    · simp [id_eq]
  have hsum := hmul.add hsqrt2
  have hfinal : HasDerivAt (fun u : ℝ => u * Real.arcsin (Real.sqrt (M / u)) +
      Real.sqrt (M * (u - M)))
      (Real.arcsin (Real.sqrt (M / u)) + u *
        (1 / Real.sqrt (1 - (Real.sqrt (M / u)) ^ 2) *
          (1 / (2 * Real.sqrt (M / u)) * (-M / u ^ 2))) +
        1 / (2 * Real.sqrt (M * (u - M))) * M) u := by
    convert hsum using 1
  convert hfinal using 1
  · -- derivative equality
    have hsq : Real.sqrt (1 - (Real.sqrt (M / u)) ^ 2) = Real.sqrt (u - M) / Real.sqrt u := by
      have h1' : 1 - (Real.sqrt (M / u)) ^ 2 = (u - M) / u := by
        rw [Real.sq_sqrt hMu0.le]
        field_simp [hune]
      rw [h1', Real.sqrt_div (by linarith : 0 ≤ u - M)]
    have hsqrtprod : Real.sqrt (M * (u - M)) = Real.sqrt M * Real.sqrt (u - M) :=
      Real.sqrt_mul hM.le (u - M)
    have hsqv : Real.sqrt (M / u) = Real.sqrt M / Real.sqrt u := Real.sqrt_div hM.le u
    rw [hsq, hsqrtprod, hsqv]
    have hsu : Real.sqrt u ≠ 0 := Real.sqrt_ne_zero'.mpr hu0
    have hsum' : Real.sqrt (u - M) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith : 0 < u - M)
    have hsm : Real.sqrt M ≠ 0 := Real.sqrt_ne_zero'.mpr hM
    field_simp [hune, hsu, hsum', hsm]
    rw [Real.sq_sqrt hu0.le]
    ring

theorem arcsin_sqrt_integral_k7q2 {M m : ℝ} (hM : 0 < M) (hm : 3 * M < m) :
    (∫ u in (2 * M)..(m - M), Real.arcsin (Real.sqrt (M / u))) =
      (m - M) * Real.arcsin (Real.sqrt (M / (m - M))) +
        Real.sqrt (M * (m - 2 * M)) - Real.pi * M / 2 - M := by
  have h2Mm : 2 * M ≤ m - M := by linarith
  let G : ℝ → ℝ := fun u => u * Real.arcsin (Real.sqrt (M / u)) + Real.sqrt (M * (u - M))
  have hp : ∀ u ∈ Set.uIcc (2 * M) (m - M), M < u := by
    intro u hu
    have h := (Set.uIcc_of_le h2Mm ▸ hu).1
    linarith
  have hderiv : ∀ u ∈ Set.uIcc (2 * M) (m - M),
      HasDerivAt G (Real.arcsin (Real.sqrt (M / u))) u := by
    intro u hu
    exact arcsin_sqrt_antideriv_k7q2 hM u (hp u hu)
  have hdivcont : ContinuousOn (fun u : ℝ => M / u) (Set.uIcc (2 * M) (m - M)) :=
    continuousOn_const.div continuousOn_id (fun u hu => (ne_of_gt (lt_trans hM (hp u hu))))
  have hsqrtcont : ContinuousOn (fun u : ℝ => Real.sqrt (M / u)) (Set.uIcc (2 * M) (m - M)) :=
    Real.continuous_sqrt.comp_continuousOn hdivcont
  have hrange : ∀ u ∈ Set.uIcc (2 * M) (m - M),
      Real.sqrt (M / u) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    have huM := hp u hu
    have hpos : 0 < M / u := div_pos hM (lt_trans hM huM)
    have hle : M / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h0 := Real.sqrt_nonneg (M / u)
    have h1 : Real.sqrt (M / u) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hle
    exact ⟨by linarith, h1⟩
  have hint : IntervalIntegrable (fun u : ℝ => Real.arcsin (Real.sqrt (M / u)))
      volume (2 * M) (m - M) :=
    hsqrtcont.arcsin.intervalIntegrable
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := G) (f' := fun u : ℝ => Real.arcsin (Real.sqrt (M / u))) hderiv hint
  rw [hmain]
  dsimp [G]
  have hlow : Real.arcsin (Real.sqrt (M / (2 * M))) = Real.pi / 4 := by
    have harg : Real.sqrt (M / (2 * M)) = Real.sqrt 2 / 2 := by
      have hfrac : M / (2 * M) = 1 / 2 := by field_simp [hM.ne']
      rw [hfrac]
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [harg]
    have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hrange : Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [Real.pi_pos]
    exact Real.arcsin_eq_of_sin_eq hsin hrange
  have hlow2 : (2 * M) * Real.arcsin (Real.sqrt (M / (2 * M))) = Real.pi * M / 2 := by
    rw [hlow]; ring
  have hsqrtzero : Real.sqrt (M * (2 * M - M)) = M := by
    have harg : M * (2 * M - M) = M ^ 2 := by ring
    rw [harg, Real.sqrt_sq hM.le]
  rw [hlow2, hsqrtzero]
  ring

theorem arcsin_le_add_cube_k7q2 {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x ^ 2 ≤ 1 / 2) :
    Real.arcsin x ≤ x + x ^ 3 := by
  let r : ℝ := 1 / Real.sqrt 2
  have hrpos : 0 < r := by
    dsimp [r]
    positivity
  have hr2 : r ^ 2 = 1 / 2 := by
    dsimp [r]
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hxr : x ≤ r := by
    apply le_of_sq_le_sq _ hrpos.le
    rwa [hr2]
  let f : ℝ → ℝ := fun y => y + y ^ 3 - Real.arcsin y
  have hcont : ContinuousOn f (Set.Icc 0 r) := by
    have hc : Continuous f := by
      dsimp [f]
      fun_prop
    exact hc.continuousOn
  have hderiv : ∀ y ∈ Set.Ioo 0 r,
      HasDerivAt f (1 + 3 * y ^ 2 - 1 / Real.sqrt (1 - y ^ 2)) y := by
    intro y hy
    have hy0 : 0 < y := hy.1
    have hyr : y < r := hy.2
    have hy1 : y < 1 := by
      have hrlt1 : r < 1 := by
        dsimp [r]
        rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hpow : HasDerivAt (fun y : ℝ => y + y ^ 3) (1 + 3 * y ^ 2) y := by
      have h := (hasDerivAt_id y).add (hasDerivAt_pow 3 y)
      convert h using 1
      ext z
      simp [id_eq]
    have harc : HasDerivAt (fun y : ℝ => Real.arcsin y) (1 / Real.sqrt (1 - y ^ 2)) y := by
      have h := Real.hasDerivAt_arcsin (by linarith : y ≠ -1) (by linarith : y ≠ 1)
      simpa using h
    have hsub := hpow.sub harc
    convert hsub using 1
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 r)) := by
    intro y hy
    rw [interior_Icc] at hy
    exact (hderiv y hy).differentiableAt.differentiableWithinAt
  have hnonneg : ∀ y ∈ interior (Set.Icc 0 r), 0 ≤ deriv f y := by
    intro y hy
    rw [interior_Icc] at hy
    rw [(hderiv y hy).deriv]
    have hy0 : 0 < y := hy.1
    have hyr : y < r := hy.2
    have hy1 : y < 1 := by
      have hrlt1 : r < 1 := by
        dsimp [r]
        rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hz0 : 0 ≤ y ^ 2 := sq_nonneg y
    have hzle : y ^ 2 ≤ 1 / 2 := by
      have hlt : y ^ 2 < r ^ 2 := by
        have hrpos' : 0 < r := hy0.trans hy.2
        have h1 := mul_lt_mul_of_pos_right hy.2 hy0
        have h2 := mul_lt_mul_of_pos_left hy.2 hrpos'
        nlinarith
      rw [hr2] at hlt
      linarith
    have hsqrt_pos : 0 < Real.sqrt (1 - y ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    have hpoly : 0 ≤ 5 + 3 * y ^ 2 - 9 * (y ^ 2) ^ 2 := by
      have hsqle : (y ^ 2) ^ 2 ≤ (1 / 2) * y ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hzle hz0]
      nlinarith
    have hineq_sq : (1 / (1 + 3 * y ^ 2)) ^ 2 ≤ 1 - y ^ 2 := by
      have hone : 0 < 1 + 3 * y ^ 2 := by nlinarith
      rw [div_pow, one_pow, div_le_iff₀ (by positivity : 0 < (1 + 3 * y ^ 2) ^ 2)]
      have hprod : (1 + 3 * y ^ 2) ^ 2 * (1 - y ^ 2) =
          1 + y ^ 2 * (5 + 3 * y ^ 2 - 9 * (y ^ 2) ^ 2) := by ring
      rw [mul_comm (1 - y ^ 2)]
      rw [hprod]
      nlinarith [mul_nonneg hz0 hpoly]
    have hrecip : 1 / (1 + 3 * y ^ 2) ≤ Real.sqrt (1 - y ^ 2) :=
      Real.le_sqrt (by positivity) (by nlinarith) |>.mpr hineq_sq
    have hone : 0 < 1 + 3 * y ^ 2 := by nlinarith
    have : 1 / Real.sqrt (1 - y ^ 2) ≤ 1 + 3 * y ^ 2 := by
      rw [div_le_iff₀ hsqrt_pos]
      have := mul_le_mul_of_nonneg_left hrecip (by positivity : (0 : ℝ) ≤ 1 + 3 * y ^ 2)
      field_simp [hone.ne', hsqrt_pos.ne'] at this ⊢
      linarith
    linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r) hcont hdiff hnonneg
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 r := ⟨le_rfl, hrpos.le⟩
  have hmemx : x ∈ Set.Icc 0 r := ⟨hx0, hxr⟩
  have hle := hmono hmem0 hmemx hx0
  dsimp [f] at hle
  simp at hle
  linarith

theorem conv_area_bound_k7q2 {M X m : ℝ} (hM : 0 < M) (hMX : M ≤ X)
    (hmX : m ≤ X) (hm : 3 * M < m) :
    let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
    let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
    ‖((b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ⋆[ContinuousLinearMap.mul ℂ ℂ] a) m -
        ((Real.pi / 4 * m : ℝ) : ℂ)‖ ≤ 2 * Real.sqrt (M * m) + Real.pi * M / 4 := by
  intro a b
  rw [conv_outer_eq_k7q2 hM hMX hmX hm]
  have h2Mm : 2 * M ≤ m - M := by linarith
  set J : ℝ := ∫ t in (2 * M)..(m - M),
    (Real.pi / 4 - Real.arcsin (Real.sqrt (M / t))) with hJ
  have hreal : (∫ t in (2 * M)..(m - M),
        (((Real.pi / 4 - Real.arcsin (Real.sqrt (M / t))) : ℝ) : ℂ)) = (J : ℂ) := by
    rw [hJ]
    exact intervalIntegral.integral_ofReal
  rw [hreal]
  have hsplit : J = (∫ t in (2 * M)..(m - M), (Real.pi / 4 : ℝ)) -
        (∫ t in (2 * M)..(m - M), Real.arcsin (Real.sqrt (M / t))) := by
    rw [hJ, ← intervalIntegral.integral_sub]
    · exact continuous_const.intervalIntegrable _ _
    · have hdivcont : ContinuousOn (fun t : ℝ => M / t) (Set.uIcc (2 * M) (m - M)) :=
        continuousOn_const.div continuousOn_id (fun t ht => by
          have h1 := (Set.uIcc_of_le h2Mm ▸ ht).1
          linarith)
      have hsqrtcont : ContinuousOn (fun t : ℝ => Real.sqrt (M / t)) (Set.uIcc (2 * M) (m - M)) :=
        Real.continuous_sqrt.comp_continuousOn hdivcont
      exact (hsqrtcont.arcsin).intervalIntegrable
  have hJval : J = Real.pi / 4 * (m - M - (2 * M)) -
      ((m - M) * Real.arcsin (Real.sqrt (M / (m - M))) +
        Real.sqrt (M * (m - 2 * M)) - Real.pi * M / 2 - M) := by
    rw [hsplit, intervalIntegral.integral_const, arcsin_sqrt_integral_k7q2 hM hm]
    simp only [smul_eq_mul]
    ring
  have hnorm : ‖(J : ℂ) - ((Real.pi / 4 * m : ℝ) : ℂ)‖ = |J - Real.pi / 4 * m| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hsubexpr : (Real.pi / 4 * (m - M - (2 * M)))
      - ((m - M) * Real.arcsin (Real.sqrt (M / (m - M))) +
          Real.sqrt (M * (m - 2 * M)) - Real.pi * M / 2 - M)
      - Real.pi / 4 * m =
      -((m - M) * Real.arcsin (Real.sqrt (M / (m - M))) +
          Real.sqrt (M * (m - 2 * M)) - (M - Real.pi * M / 4)) := by
    ring
  rw [hJval, hsubexpr, abs_neg]
  let θ := Real.arcsin (Real.sqrt (M / (m - M)))
  let A := (m - M) * θ + Real.sqrt (M * (m - 2 * M))
  let B := M - Real.pi * M / 4
  change |A - B| ≤ 2 * Real.sqrt (M * m) + Real.pi * M / 4
  have hA_ge_M : M ≤ A := by
    have hsqrt_ge : M ≤ Real.sqrt (M * (m - 2 * M)) := by
      have harg : M ^ 2 ≤ M * (m - 2 * M) := by nlinarith
      have := Real.le_sqrt hM.le (by nlinarith : 0 ≤ M * (m - 2 * M)) |>.mpr ?_
      · exact this
      · exact harg
    have hθnonneg : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
    have hmMpos : 0 < m - M := by linarith
    have : 0 ≤ (m - M) * θ := mul_nonneg hmMpos.le hθnonneg
    dsimp [A]
    linarith
  have hB_le_M : B ≤ M := by
    dsimp [B]
    have hpi : 0 ≤ Real.pi * M / 4 := by positivity
    linarith
  have hAB_nonneg : 0 ≤ A - B := by linarith
  rw [abs_of_nonneg hAB_nonneg]
  have hmMpos : 0 < m - M := by linarith
  have hθ_bound : θ ≤ Real.sqrt (M / (m - M)) + (Real.sqrt (M / (m - M))) ^ 3 := by
    apply arcsin_le_add_cube_k7q2 (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (le_of_lt (div_pos hM hmMpos))]
    rw [div_le_div_iff₀ (by linarith : 0 < m - M) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hA_bound : A ≤ 2 * Real.sqrt (M * m) + M := by
    have hx_nonneg : 0 ≤ Real.sqrt (M / (m - M)) := Real.sqrt_nonneg _
    have hθmul : (m - M) * θ ≤
        (m - M) * (Real.sqrt (M / (m - M)) + (Real.sqrt (M / (m - M))) ^ 3) :=
      mul_le_mul_of_nonneg_left hθ_bound (by linarith)
    have hx_sq : (Real.sqrt (M / (m - M))) ^ 2 = M / (m - M) :=
      Real.sq_sqrt (le_of_lt (div_pos hM hmMpos))
    have h1 : (m - M) * Real.sqrt (M / (m - M)) = Real.sqrt (M * (m - M)) := by
      have hsq : ((m - M) * Real.sqrt (M / (m - M))) ^ 2 = M * (m - M) := by
        rw [mul_pow, hx_sq]
        field_simp [show (m - M) ≠ 0 by linarith]
      have hnonneg : 0 ≤ (m - M) * Real.sqrt (M / (m - M)) :=
        mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      rw [← hsq]
      rw [Real.sqrt_sq hnonneg]
    have h2 : (m - M) * (Real.sqrt (M / (m - M))) ^ 3 =
        M * Real.sqrt (M / (m - M)) := by
      have : (Real.sqrt (M / (m - M))) ^ 3 =
          (M / (m - M)) * Real.sqrt (M / (m - M)) := by
        rw [pow_succ, hx_sq]
      rw [this]
      field_simp [show (m - M) ≠ 0 by linarith]
    have h2_le : M * Real.sqrt (M / (m - M)) ≤ M := by
      have hsq : Real.sqrt (M / (m - M)) ≤ 1 := by
        rw [← Real.sqrt_one]
        apply Real.sqrt_le_sqrt
        rw [div_le_one (by linarith)]
        linarith
      nlinarith [hM]
    have hsqrt1 : Real.sqrt (M * (m - M)) ≤ Real.sqrt (M * m) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hsqrt2 : Real.sqrt (M * (m - 2 * M)) ≤ Real.sqrt (M * m) :=
      Real.sqrt_le_sqrt (by nlinarith)
    calc A = (m - M) * θ + Real.sqrt (M * (m - 2 * M)) := rfl
      _ ≤ (m - M) * (Real.sqrt (M / (m - M)) + (Real.sqrt (M / (m - M))) ^ 3) +
            Real.sqrt (M * (m - 2 * M)) := by linarith
      _ = Real.sqrt (M * (m - M)) + M * Real.sqrt (M / (m - M)) +
            Real.sqrt (M * (m - 2 * M)) := by rw [mul_add, h1, h2]
      _ ≤ Real.sqrt (M * m) + M + Real.sqrt (M * m) := by linarith
      _ = 2 * Real.sqrt (M * m) + M := by ring
  have hfinal : A - B ≤ 2 * Real.sqrt (M * m) + Real.pi * M / 4 := by
    have : B = M - Real.pi * M / 4 := rfl
    linarith
  exact hfinal


theorem one_add_four_div_le_ratio_pow_k7q2 {p : ℝ} (hp : 2 ≤ p) :
    1 + 4 / p ≤ (p / (p - 1)) ^ 4 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hsum : 1 + 4 / p = (p + 4) / p := by field_simp
  rw [hsum, div_le_iff₀ hp0, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp1 4)]
  have hpoly : 0 ≤ 10 * p ^ 3 - 25 * p ^ 2 + 15 * p - 4 := by
    nlinarith [sq_nonneg (p - 2), mul_nonneg (sq_nonneg (p - 2)) (by linarith : (0 : ℝ) ≤ p)]
  nlinarith [hp0, hp1, hpoly]



theorem loglog_le_eighth_k7q2 {x : ℝ} (hx : 1 ≤ x) :
    Real.log (Real.log x) ≤ 8 * (Real.log x) ^ (1 / 8 : ℝ) := by
  have hlog := Real.log_le_rpow_div (Real.log_nonneg hx) (by norm_num : (0 : ℝ) < 1 / 8)
  have hdiv : (Real.log x) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) = 8 * (Real.log x) ^ (1 / 8 : ℝ) := by
    field_simp
  rwa [hdiv] at hlog

theorem exists_log_absorption_k7q2 (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      K * (Real.log (n : ℝ)) ^ (5 / 8 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ (2 : ℝ) := by
  let A : ℝ := K / c
  have hA : 0 ≤ A := div_nonneg hK hc.le
  have htend_log : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_rpow : Filter.Tendsto (fun t : ℝ => t ^ (11 / 8 : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop (by norm_num)
  have htend := htend_rpow.comp htend_log
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop A))
  refine ⟨max N 3, ?_⟩
  intro n hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hNn : N ≤ n := le_trans (le_max_left _ _) hn
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    exact hlog3.trans (Real.log_le_log (by norm_num) hn3r)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hge : A ≤ (Real.log (n : ℝ)) ^ (11 / 8 : ℝ) := by
    simpa [Function.comp_def] using hN n hNn
  have hKc : K ≤ c * (Real.log (n : ℝ)) ^ (11 / 8 : ℝ) := by
    calc K = c * A := by dsimp [A]; field_simp [hc.ne']
      _ ≤ c * (Real.log (n : ℝ)) ^ (11 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left hge hc.le
  have hpow : (Real.log (n : ℝ)) ^ (2 : ℝ) =
      (Real.log (n : ℝ)) ^ (11 / 8 : ℝ) * (Real.log (n : ℝ)) ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_add hlogpos]
    norm_num
  have hnonneg : 0 ≤ (Real.log (n : ℝ)) ^ (5 / 8 : ℝ) := Real.rpow_nonneg hlogpos.le _
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hKc hnonneg


theorem prelim_bounds_k7q2 {C n n₁ m Lv : ℝ}
    (hC : 1 < C) (hn : 4096 ≤ n) (hnn : n ≤ n₁) (hratio : n₁ ≤ C * n)
    (hn2C : 2 * C ≤ n) (hlogC : 164 * C ≤ Real.log n₁)
    (hlo : n - 82 * (n₁ / Real.log n₁) ≤ m) (hmle : m ≤ n)
    (hLv : Lv = Real.log (n₁ / Real.log n₁) / Real.log 2) :
    (n / 2 ≤ m) ∧
    (Real.log n / (2 * Real.log 2) ≤ Lv) ∧
    (2 ≤ Lv) ∧
    (0 < Lv) ∧
    (Real.log (Real.log n₁) ≤ 8 * (2 * Real.log n) ^ (1 / 8 : ℝ)) ∧
    (0 < Real.log (Real.log n₁)) ∧
    (Real.log (Real.log (m + 3)) ≤ 8 * (2 * Real.log n) ^ (1 / 8 : ℝ)) ∧
    (0 < Real.log (Real.log (m + 3))) ∧
    (m + 3 ≤ n₁ + 3) := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnpos : 0 < n := by linarith
  have hn1pos : 0 < n₁ := by linarith
  have hn16 : 16 ≤ n := by linarith
  have hCpos : 0 < C := by linarith
  have hlogpos : 0 < Real.log n₁ := by
    have hlin : (0 : ℝ) < 164 * C := by positivity
    linarith
  have hlog_ge_one : 1 ≤ Real.log n₁ := by linarith
  have hlog_n1_le : Real.log n₁ ≤ 2 * Real.log n := by
    have hlogC2C : Real.log C ≤ Real.log (2 * C) := Real.log_le_log hCpos (by nlinarith [hC])
    have hlog2C : Real.log (2 * C) ≤ Real.log n := Real.log_le_log (by linarith [hC]) hn2C
    calc Real.log n₁ ≤ Real.log (C * n) := Real.log_le_log hn1pos hratio
      _ = Real.log C + Real.log n := Real.log_mul hCpos.ne' hnpos.ne'
      _ ≤ 2 * Real.log n := by linarith
  have hm_ge : n / 2 ≤ m := by
    have hlog_n_ge : 4 * Real.log 2 ≤ Real.log n := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (by linarith : (16 : ℝ) ≤ n)
      have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        have : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hXle : 82 * (n₁ / Real.log n₁) ≤ n / 2 := by
      have hdiv' : 82 * (n₁ / Real.log n₁) = (82 * n₁) / Real.log n₁ := by ring
      rw [hdiv']
      have h82C : 82 * C ≤ Real.log n₁ / 2 := by linarith
      calc (82 * n₁) / Real.log n₁
          ≤ (82 * (C * n)) / Real.log n₁ :=
            div_le_div_of_nonneg_right (by nlinarith [hratio]) hlogpos.le
        _ = (82 * C / Real.log n₁) * n := by ring
        _ ≤ (1 / 2) * n := by
            apply mul_le_mul_of_nonneg_right _ hnpos.le
            rw [div_le_iff₀ hlogpos]; linarith
        _ = n / 2 := by ring
    linarith
  have hloglog_half : Real.log (Real.log n₁) ≤ Real.log n₁ / 2 := by
    set y := Real.log n₁
    have hy16 : (16 : ℝ) ≤ y := by dsimp [y]; linarith
    have hypos : 0 < y := by linarith
    have hsqrtpos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hlog_y : Real.log y = 2 * Real.log (Real.sqrt y) := by
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hypos.le
      rw [← hsq, Real.log_pow]; norm_num
    have hlogsqrt : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
      Real.log_le_sub_one_of_pos hsqrtpos
    have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt y := by
      have h4 : (4 : ℝ) ^ 2 ≤ y := by norm_num; linarith
      have := Real.sqrt_le_sqrt h4
      simpa using this
    have h2sqrt : 2 * Real.sqrt y ≤ y / 2 := by
      have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hypos.le
      nlinarith
    linarith
  have hLv_lower : Real.log n / (2 * Real.log 2) ≤ Lv := by
    have hlog_n_le_n1 : Real.log n ≤ Real.log n₁ := Real.log_le_log hnpos hnn
    have hsub : Real.log (n₁ / Real.log n₁) = Real.log n₁ - Real.log (Real.log n₁) :=
      Real.log_div hn1pos.ne' hlogpos.ne'
    have hnum : Real.log n / 2 ≤ Real.log (n₁ / Real.log n₁) := by
      rw [hsub]; linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlog2pos.le
    rw [hLv]
    calc Real.log n / (2 * Real.log 2) = (Real.log n / 2) / Real.log 2 := by ring
      _ ≤ _ := hdiv
  have hlog_n_ge : 4 * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 16) (by linarith : (16 : ℝ) ≤ n)
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]; norm_num
    linarith
  have hLv_ge2 : 2 ≤ Lv := by
    have h1 : 2 ≤ Real.log n / (2 * Real.log 2) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * Real.log 2)]
      linarith
    linarith
  have hLvpos : 0 < Lv := by linarith
  have hloglog_n1_le : Real.log (Real.log n₁) ≤ 8 * (2 * Real.log n) ^ (1 / 8 : ℝ) := by
    have h1 := loglog_le_eighth_k7q2 (show (1 : ℝ) ≤ n₁ by linarith)
    have hlogpos' : 0 ≤ Real.log n₁ := hlogpos.le
    have hpow_le : (Real.log n₁) ^ (1 / 8 : ℝ) ≤ (2 * Real.log n) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hlogpos' hlog_n1_le (by norm_num)
    calc Real.log (Real.log n₁) ≤ 8 * (Real.log n₁) ^ (1 / 8 : ℝ) := h1
      _ ≤ _ := by nlinarith
  have hllpos : 0 < Real.log (Real.log n₁) := Real.log_pos (by linarith)
  have hm3_le : m + 3 ≤ n₁ + 3 := by linarith
  have hlog_m3 : Real.log (m + 3) ≤ 2 * Real.log n := by
    have hm3pos : 0 < m + 3 := by linarith
    have h1 : Real.log (m + 3) ≤ Real.log (n₁ + 3) := Real.log_le_log hm3pos hm3_le
    have hn3le : n₁ + 3 ≤ 2 * C * n := by nlinarith [hratio, hC, hn]
    have h2 : Real.log (n₁ + 3) ≤ Real.log (2 * C * n) :=
      Real.log_le_log (by positivity) hn3le
    have hmul : Real.log (2 * C * n) = Real.log (2 * C) + Real.log n :=
      Real.log_mul (by positivity) hnpos.ne'
    have hlog2C : Real.log (2 * C) ≤ Real.log n := Real.log_le_log (by linarith [hC]) hn2C
    linarith
  have hm3_ge1 : (1 : ℝ) ≤ m + 3 := by linarith [hm_ge]
  have hloglog_m_le : Real.log (Real.log (m + 3)) ≤ 8 * (2 * Real.log n) ^ (1 / 8 : ℝ) := by
    have h1 := loglog_le_eighth_k7q2 hm3_ge1
    have hlogmp : 0 < Real.log (m + 3) := Real.log_pos (by linarith : (1 : ℝ) < m + 3)
    have hpow_le : (Real.log (m + 3)) ^ (1 / 8 : ℝ) ≤ (2 * Real.log n) ^ (1 / 8 : ℝ) :=
      Real.rpow_le_rpow hlogmp.le hlog_m3 (by norm_num)
    calc Real.log (Real.log (m + 3)) ≤ 8 * (Real.log (m + 3)) ^ (1 / 8 : ℝ) := h1
      _ ≤ _ := by nlinarith
  have hloglog_m_pos : 0 < Real.log (Real.log (m + 3)) := by
    apply Real.log_pos
    rw [Real.lt_log_iff_exp_lt (by linarith : (0 : ℝ) < m + 3)]
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  exact ⟨hm_ge, hLv_lower, hLv_ge2, hLvpos, hloglog_n1_le, hllpos, hloglog_m_le, hloglog_m_pos,
    hm3_le⟩


theorem local_error_bound_k7q2 {M m n Lv δ : ℝ}
    (hLv : 2 ≤ Lv) (hn : 0 < n) (hM : 0 < M) (hM_eq : M = n / Lv ^ 9)
    (hmm : n / 2 ≤ m) (hmle : m ≤ n) (hδ : 0 < δ) (hδlow : Lv ^ 10 / n ≤ δ) :
    2 * Real.sqrt (M * m) + Real.pi * M / 4 + (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ ≤
      (Real.pi + 3) * n / Lv ^ 2 := by
  have hLv0 : 0 < Lv := by linarith
  have hLv1 : 1 ≤ Lv := by linarith
  have hLv2pos : 0 < Lv ^ 2 := by positivity
  have hL4 : 0 < Lv ^ 4 := by positivity
  have hL9pos : 0 < Lv ^ 9 := by positivity
  have hL9_ge4 : Lv ^ 4 ≤ Lv ^ 9 := by
    have h9 : Lv ^ 9 = Lv ^ 4 * Lv ^ 5 := by ring
    have h5 : (1 : ℝ) ≤ Lv ^ 5 := one_le_pow₀ hLv1
    nlinarith [hL4, h5]
  have hL2_le9 : Lv ^ 2 ≤ Lv ^ 9 := by
    have h9 : Lv ^ 9 = Lv ^ 2 * Lv ^ 7 := by ring
    have h7 : (1 : ℝ) ≤ Lv ^ 7 := one_le_pow₀ hLv1
    nlinarith [hLv2pos, h7]
  have hMnonneg : 0 ≤ M := le_of_lt hM
  have hmpos : 0 < m := lt_of_lt_of_le (by linarith) hmm
  have hsqrt_bound : Real.sqrt (M * m) ≤ n / Lv ^ 2 := by
    have hsq : (Real.sqrt (M * m)) ^ 2 ≤ (n / Lv ^ 2) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg hMnonneg hmpos.le)]
      rw [hM_eq, div_pow]
      have hleft : (n / Lv ^ 9) * m ≤ (n / Lv ^ 9) * n :=
        mul_le_mul_of_nonneg_left hmle (by positivity)
      have hnn : (n / Lv ^ 9) * n ≤ n ^ 2 / Lv ^ 4 := by
        have hl9 : (0 : ℝ) < Lv ^ 9 := hL9pos
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hl9 hL4]
        have : n ^ 2 * Lv ^ 4 ≤ n ^ 2 * Lv ^ 9 := mul_le_mul_of_nonneg_left hL9_ge4 (sq_nonneg n)
        nlinarith [hL9pos]
      have hden : (Lv ^ 2) ^ 2 = Lv ^ 4 := by ring
      rw [hden]
      exact le_trans hleft hnn
    have hr : 0 ≤ n / Lv ^ 2 := by positivity
    exact le_of_sq_le_sq hsq hr
  have hM_le : M ≤ n / Lv ^ 2 := by
    rw [hM_eq]
    rw [div_le_div_iff₀ hL9pos hLv2pos]
    have : n * Lv ^ 2 ≤ Lv ^ 9 * n := by nlinarith [hL2_le9, hn]
    linarith
  have hδ_sq : Lv ^ 20 / n ^ 2 ≤ δ ^ 2 := by
    have hpos : 0 ≤ Lv ^ 10 / n := div_nonneg (by positivity) hn.le
    have hsq := pow_le_pow_left₀ hpos hδlow 2
    have heq : (Lv ^ 10 / n) ^ 2 = Lv ^ 20 / n ^ 2 := by
      rw [div_pow, ← pow_mul]
    rwa [heq] at hsq
  have hMδ : Lv ^ 11 / n ≤ M * δ ^ 2 := by
    have h1 : (n / Lv ^ 9) * (Lv ^ 20 / n ^ 2) ≤ M * δ ^ 2 := by
      apply mul_le_mul (by rw [hM_eq]) hδ_sq (by positivity) hMnonneg
    have heq : (n / Lv ^ 9) * (Lv ^ 20 / n ^ 2) = Lv ^ 11 / n := by
      rw [div_mul_div_comm]
      field_simp [hn.ne', hL9pos.ne']
    rwa [heq] at h1
  have hδ2pos : 0 < δ ^ 2 := by positivity
  have hMδ2pos : 0 < M * δ ^ 2 := mul_pos hM hδ2pos
  have htail : (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ ≤ n / Lv ^ 2 := by
    have hApos : 0 < 4 * Real.pi ^ 3 * (Lv ^ 11 / n) := by positivity
    have hBpos : 0 < 4 * Real.pi ^ 3 * (M * δ ^ 2) := by positivity
    have hAB : 4 * Real.pi ^ 3 * (Lv ^ 11 / n) ≤ 4 * Real.pi ^ 3 * (M * δ ^ 2) :=
      mul_le_mul_of_nonneg_left hMδ (by positivity)
    have hinv : (4 * Real.pi ^ 3 * (M * δ ^ 2))⁻¹ ≤ (4 * Real.pi ^ 3 * (Lv ^ 11 / n))⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hApos hAB
    have hinv' : (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ = (4 * Real.pi ^ 3 * (M * δ ^ 2))⁻¹ := by ring
    have heq : (4 * Real.pi ^ 3 * (Lv ^ 11 / n))⁻¹ = n / (4 * Real.pi ^ 3 * Lv ^ 11) := by
      field_simp [hn.ne', Real.pi_ne_zero, pow_ne_zero 11 hLv0.ne']
    have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 3 := by
      have hpi3 : (1 : ℝ) ≤ Real.pi ^ 3 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      nlinarith [Real.pi_gt_three, hpi3, pow_pos Real.pi_pos 3]
    have hL11 : Lv ^ 2 ≤ Lv ^ 11 := by
      have h11 : Lv ^ 11 = Lv ^ 2 * Lv ^ 9 := by ring
      have h9 : (1 : ℝ) ≤ Lv ^ 9 := one_le_pow₀ hLv1
      nlinarith [hLv2pos, h9]
    have hden_le : Lv ^ 2 ≤ 4 * Real.pi ^ 3 * Lv ^ 11 := by
      calc Lv ^ 2 = (1 : ℝ) * Lv ^ 2 := by ring
        _ ≤ (4 * Real.pi ^ 3) * Lv ^ 11 := mul_le_mul hpi4 hL11 (by positivity) (by positivity)
    have hdiv_le : n / (4 * Real.pi ^ 3 * Lv ^ 11) ≤ n / Lv ^ 2 :=
      div_le_div_of_nonneg_left hn.le (by positivity) hden_le
    have h1 : (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ ≤ n / (4 * Real.pi ^ 3 * Lv ^ 11) := by
      have h2 : (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ ≤ (4 * Real.pi ^ 3 * (Lv ^ 11 / n))⁻¹ := by
        simpa [hinv'] using hinv
      rwa [heq] at h2
    exact h1.trans hdiv_le
  have hπM : Real.pi * M / 4 ≤ Real.pi * (n / Lv ^ 2) := by
    calc Real.pi * M / 4 = (Real.pi / 4) * M := by ring
      _ ≤ (Real.pi / 4) * (n / Lv ^ 2) := mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ ≤ Real.pi * (n / Lv ^ 2) := by
          gcongr
          linarith [Real.pi_pos]
  have hshape : 2 * Real.sqrt (M * m) + Real.pi * M / 4 ≤ (Real.pi + 2) * n / Lv ^ 2 := by
    calc 2 * Real.sqrt (M * m) + Real.pi * M / 4
        ≤ 2 * (n / Lv ^ 2) + Real.pi * (n / Lv ^ 2) := by
          exact add_le_add (by nlinarith [hsqrt_bound]) hπM
      _ = (Real.pi + 2) * n / Lv ^ 2 := by ring
  calc 2 * Real.sqrt (M * m) + Real.pi * M / 4 + (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹
      = (2 * Real.sqrt (M * m) + Real.pi * M / 4) + (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by ring
    _ ≤ (Real.pi + 2) * n / Lv ^ 2 + n / Lv ^ 2 := add_le_add hshape htail
    _ = (Real.pi + 3) * n / Lv ^ 2 := by ring


theorem B_absorption_k7q2 {K η n Lv B : ℝ} (hK : 0 ≤ K) (hη : 0 < η)
    (hlog1 : 1 ≤ Real.log n)
    (hLv : Real.log n / (2 * Real.log 2) ≤ Lv)
    (hB : B = 8 * (2 * Real.log n) ^ (1 / 8 : ℝ))
    (habs : K * 2 * 8 ^ 5 * (Real.log n) ^ (5 / 8 : ℝ) ≤
      η / (16 * (Real.log 2) ^ 2) * (Real.log n) ^ 2) :
    K * B ^ 5 ≤ η / 4 * Lv ^ 2 := by
  have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hBpow : B ^ 5 = 8 ^ 5 * (2 * Real.log n) ^ (5 / 8 : ℝ) := by
    rw [hB, mul_pow, ← Real.rpow_natCast ((2 * Real.log n) ^ (1 / 8 : ℝ)) 5,
      ← Real.rpow_mul (by positivity : 0 ≤ 2 * Real.log n)]
    norm_num
  have h2pow : (2 * Real.log n) ^ (5 / 8 : ℝ) ≤ 2 * (Real.log n) ^ (5 / 8 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : (0 : ℝ) ≤ Real.log n)]
    have h2 : (2 : ℝ) ^ (5 / 8 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (5 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by norm_num : (5 / 8 : ℝ) ≤ 1)
        _ = 2 := Real.rpow_one 2
    have hnonneg : 0 ≤ (Real.log n) ^ (5 / 8 : ℝ) := Real.rpow_nonneg (by linarith) _
    nlinarith [h2, hnonneg]
  have hKB : K * B ^ 5 ≤ η / (16 * (Real.log 2) ^ 2) * (Real.log n) ^ 2 := by
    rw [hBpow]
    calc K * (8 ^ 5 * (2 * Real.log n) ^ (5 / 8 : ℝ))
        ≤ K * (8 ^ 5 * (2 * (Real.log n) ^ (5 / 8 : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hK
          exact mul_le_mul_of_nonneg_left h2pow (by norm_num)
      _ = K * 2 * 8 ^ 5 * (Real.log n) ^ (5 / 8 : ℝ) := by ring
      _ ≤ η / (16 * (Real.log 2) ^ 2) * (Real.log n) ^ 2 := habs
  have hLvsq : (Real.log n) ^ 2 / (4 * (Real.log 2) ^ 2) ≤ Lv ^ 2 := by
    have hLvnonneg : 0 ≤ Real.log n / (2 * Real.log 2) := div_nonneg (by linarith) (by positivity)
    have hsq := pow_le_pow_left₀ hLvnonneg hLv 2
    have heq : (Real.log n / (2 * Real.log 2)) ^ 2 = (Real.log n) ^ 2 / (4 * (Real.log 2) ^ 2) := by
      field_simp [hlog2pos.ne']
      ring
    rwa [heq] at hsq
  have hηcoeff : η / (16 * (Real.log 2) ^ 2) * (Real.log n) ^ 2 ≤ η / 4 * Lv ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hLvsq (by positivity : 0 ≤ η / 4)
    calc η / (16 * (Real.log 2) ^ 2) * (Real.log n) ^ 2
        = η / 4 * ((Real.log n) ^ 2 / (4 * (Real.log 2) ^ 2)) := by
          field_simp [hlog2pos.ne']; ring
      _ ≤ η / 4 * Lv ^ 2 := hmul
  exact hKB.trans hηcoeff


theorem final_sum_bound_k7q2 {I : Finset ℕ} {c : ℕ → ℂ} {J : ℕ → ℂ} {a : ℂ}
    {η n B Lv logl : ℝ} {Ksum : ℝ}
    (hJ : ∀ q ∈ I, ‖J q - a‖ ≤ (Real.pi + 3) * n / Lv ^ 2)
    (hcoeff : (∑ q ∈ I, ‖c q‖) ≤ Ksum * B ^ 4)
    (hKsum : 0 ≤ Ksum) (hη : 0 < η) (hn : 0 < n)
    (hB : 0 < B) (hLv : 0 < Lv) (hlogl : 0 < logl) (hloglB : logl ≤ B)
    (hB5 : ((Ksum + 1) * (Real.pi + 3)) * B ^ 5 ≤ η / 4 * Lv ^ 2) :
    ‖(∑ q ∈ I, c q * J q) - a * (∑ q ∈ I, c q)‖ ≤ η / 4 * n / logl := by
  have hCpos : 0 < (Real.pi + 3) * n / Lv ^ 2 := by positivity
  have hsplit : (∑ q ∈ I, c q * J q) - a * (∑ q ∈ I, c q) =
      ∑ q ∈ I, c q * (J q - a) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q hq; ring
  rw [hsplit]
  have hnorm : ‖∑ q ∈ I, c q * (J q - a)‖ ≤ (∑ q ∈ I, ‖c q‖) * ((Real.pi + 3) * n / Lv ^ 2) := by
    calc ‖∑ q ∈ I, c q * (J q - a)‖
        ≤ ∑ q ∈ I, ‖c q * (J q - a)‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ I, ‖c q‖ * ((Real.pi + 3) * n / Lv ^ 2) := by
          apply Finset.sum_le_sum
          intro q hq
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hJ q hq) (norm_nonneg _)
      _ = (∑ q ∈ I, ‖c q‖) * ((Real.pi + 3) * n / Lv ^ 2) := by rw [Finset.sum_mul]
  have hle1 : (∑ q ∈ I, ‖c q‖) * ((Real.pi + 3) * n / Lv ^ 2) ≤
      ((Ksum + 1) * B ^ 4) * ((Real.pi + 3) * n / Lv ^ 2) := by
    have hK1 : (∑ q ∈ I, ‖c q‖) ≤ (Ksum + 1) * B ^ 4 := by
      calc (∑ q ∈ I, ‖c q‖) ≤ Ksum * B ^ 4 := hcoeff
        _ ≤ (Ksum + 1) * B ^ 4 := by
            have hB4 : 0 ≤ B ^ 4 := pow_nonneg hB.le 4
            have := mul_le_mul_of_nonneg_right (show Ksum ≤ Ksum + 1 by linarith) hB4
            linarith
    exact mul_le_mul_of_nonneg_right hK1 hCpos.le
  have hle2 : ((Ksum + 1) * B ^ 4) * ((Real.pi + 3) * n / Lv ^ 2) =
      ((Ksum + 1) * (Real.pi + 3)) * B ^ 4 * (n / Lv ^ 2) := by ring
  have hle3 : ((Ksum + 1) * (Real.pi + 3)) * B ^ 4 * (n / Lv ^ 2) ≤
      η / 4 * n / B := by
    have hLv2pos : 0 < Lv ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB5 (div_nonneg hn.le hLv2pos.le)
    calc ((Ksum + 1) * (Real.pi + 3)) * B ^ 4 * (n / Lv ^ 2)
        = (((Ksum + 1) * (Real.pi + 3)) * B ^ 5) * (n / Lv ^ 2) / B := by
          field_simp [hB.ne']
      _ ≤ (η / 4 * Lv ^ 2) * (n / Lv ^ 2) / B := by
          apply div_le_div_of_nonneg_right hmul hB.le
      _ = η / 4 * n / B := by field_simp [hLv.ne']
  have hle4 : η / 4 * n / B ≤ η / 4 * n / logl := by
    apply div_le_div_of_nonneg_left (by positivity : 0 ≤ η / 4 * n) hlogl hloglB
  exact (hnorm.trans (hle1.trans (le_of_eq hle2))).trans (hle3.trans hle4)

end LeanLab.Hathi2021.Decomp570aLeavesMajor
