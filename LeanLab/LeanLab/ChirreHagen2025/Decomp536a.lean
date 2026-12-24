import Mathlib
import LeanLab.ChirreHagen2025.IntegralRepair391c
import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2Aux

/-!
Partial summation components for the Mangoldt transfer.
Ramare 2013 pages 118 to 120, equation 5.1 and the following displays.
JRT 2023 page 3, proof of Lemma 9.
https://doi.org/10.4064/aa159-2-2
https://arxiv.org/abs/2303.13785
This file imports neither Decomp429e nor a module importing it.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp536a
open MeasureTheory Set Filter Topology

/-- Ramare page 119, phi two with a equal to log x divided by R. -/
noncomputable def tailWeight (a t : ℝ) : ℝ :=
  Real.exp (-a / Real.log t) / t ^ 2

/-- Ramare page 119, the derivative retained with its sign. -/
noncomputable def tailDerivative (a t : ℝ) : ℝ :=
  Real.exp (-a / Real.log t) * (a - 2 * Real.log t ^ 2) /
    (t ^ 3 * Real.log t ^ 2)

/-- Ramare page 119, differentiation before partial summation. -/
theorem tailWeight_hasDerivAt (a t : ℝ) (ht : 1 < t) :
    HasDerivAt (tailWeight a) (tailDerivative a t) t := by
  have ht0 : t ≠ 0 := ne_of_gt (by linarith : 0 < t)
  have hl0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
  have hlog := Real.hasDerivAt_log ht0
  have he := ((hasDerivAt_const t (-a)).div hlog hl0).exp
  have hh := he.div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht0)
  convert hh using 1
  · funext u
    rfl
  · dsimp [tailDerivative]
    field_simp
    <;> ring

/-- Ramare page 119, phi two is nonnegative on its integration range. -/
theorem tailWeight_nonneg (a t : ℝ) : 0 ≤ tailWeight a t := by
  exact div_nonneg (Real.exp_pos _).le (sq_nonneg t)

/-- Ramare page 119, the elementary envelope used for the small branch. -/
theorem tailWeight_le_inverse_square (a t : ℝ) (ha : 0 ≤ a) (ht : 1 < t) :
    tailWeight a t ≤ 1 / t ^ 2 := by
  have he : Real.exp (-a / Real.log t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_pos ht).le)
  exact div_le_div_of_nonneg_right he (sq_nonneg t)

/-- Ramare page 119, one jump of a finite counting function. -/
theorem count_step_integral (T B v c : ℝ) (hTv : T < v) (hvB : v ≤ B)
    (f f' : ℝ → ℝ) (hd : ∀ t ∈ Icc T B, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Icc T B)) :
    (∫ t in Ioc T B, (Ici v).indicator (fun t => c * f' t) t) =
      c * (f B - f v) := by
  have hset : Ioc T B ∩ Ici v = Icc v B := by
    ext t
    constructor
    · intro ht
      exact ⟨ht.2, ht.1.2⟩
    · intro ht
      exact ⟨⟨hTv.trans_le ht.1, ht.2⟩, ht.1⟩
  rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hvB, intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    rw [uIcc_of_le hvB] at ht
    exact hd t ⟨hTv.le.trans ht.1, ht.2⟩
  · apply ContinuousOn.intervalIntegrable_of_Icc hvB
    exact hc.mono (fun t ht => ⟨hTv.le.trans ht.1, ht.2⟩)

/-- Ramare page 119, weighted finite zero counting on real ordinates. -/
noncomputable def finiteCount {ι : Type*} (s : Finset ι) (h c : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, if h i ≤ t then c i else 0

/-- Ramare page 119, partial summation before the infinite zero limit. -/
theorem finite_partial_summation {ι : Type*} (s : Finset ι) (h c : ι → ℝ)
    (T B : ℝ) (hTB : T ≤ B) (hs : ∀ i ∈ s, h i ∈ Ioc T B)
    (f f' : ℝ → ℝ) (hd : ∀ t ∈ Icc T B, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Icc T B)) :
    (∑ i ∈ s, c i * f (h i)) = f B * (∑ i ∈ s, c i) -
      ∫ t in Ioc T B, finiteCount s h c t * f' t := by
  classical
  have hi : IntegrableOn f' (Ioc T B) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have heq : (fun t => finiteCount s h c t * f' t) =
      fun t => ∑ i ∈ s, (Ici (h i)).indicator (fun t => c i * f' t) t := by
    funext t
    simp only [finiteCount, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hh : h i ≤ t <;> simp [hh, indicator_of_mem, indicator_of_notMem]
  rw [heq, integral_finsetSum]
  · have hv : (∑ i ∈ s, ∫ t in Ioc T B,
          (Ici (h i)).indicator (fun t => c i * f' t) t) =
        ∑ i ∈ s, c i * (f B - f (h i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact count_step_integral T B (h i) (c i) (hs i hi).1 (hs i hi).2 f f' hd hc
    rw [hv]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul]
    ring
  · intro i _
    exact (hi.const_mul (c i)).indicator measurableSet_Ici

/-- Ramare page 119, retain the absolute derivative through the saddle. -/
theorem tailDerivative_abs_bound (a T t : ℝ) (ha : 0 ≤ a) (hT : 1 < T) (ht : T ≤ t) :
    |tailDerivative a t| ≤ (a / Real.log T ^ 2 + 2) / t ^ 3 := by
  have ht1 : 1 < t := hT.trans_le ht
  have ht0 : 0 < t := by linarith
  have hLT : 0 < Real.log T := Real.log_pos hT
  have hLt : 0 < Real.log t := Real.log_pos ht1
  have hlogs : Real.log T ^ 2 ≤ Real.log t ^ 2 :=
    pow_le_pow_left₀ hLT.le (Real.log_le_log (by linarith) ht) 2
  have hr : a / Real.log t ^ 2 ≤ a / Real.log T ^ 2 :=
    div_le_div_of_nonneg_left ha (sq_pos_of_pos hLT) hlogs
  have habs : |a - 2 * Real.log t ^ 2| ≤ a + 2 * Real.log t ^ 2 := by
    calc
      _ = |a + -(2 * Real.log t ^ 2)| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-(2 * Real.log t ^ 2)| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg ha, abs_neg, abs_of_nonneg (by positivity)]
  have he : Real.exp (-a / Real.log t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hLt.le)
  rw [tailDerivative, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < t ^ 3 * Real.log t ^ 2)]
  apply (div_le_iff₀ (by positivity : 0 < t ^ 3 * Real.log t ^ 2)).mpr
  have hm : Real.exp (-a / Real.log t) * |a - 2 * Real.log t ^ 2| ≤
      a + 2 * Real.log t ^ 2 := by
    calc
      _ ≤ 1 * |a - 2 * Real.log t ^ 2| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
      _ ≤ _ := by simpa using habs
  apply hm.trans
  have hh : a ≤ (a / Real.log T ^ 2) * Real.log t ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hLt)).mp hr
  calc
    _ ≤ (a / Real.log T ^ 2 + 2) * Real.log t ^ 2 := by nlinarith
    _ = _ := by field_simp

/-- Ramare page 119, actual integrability of the signed derivative. -/
theorem tailDerivative_integrable (a T : ℝ) (ha : 0 ≤ a) (hT : 1 < T) :
    IntegrableOn (tailDerivative a) (Ioi T) := by
  have hT0 : 0 < T := by linarith
  have hmaj : IntegrableOn (fun t : ℝ => (a / Real.log T ^ 2 + 2) / t ^ 3) (Ioi T) := by
    have hh := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hT0).const_mul
      (a / Real.log T ^ 2 + 2)
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.rpow_neg (hT0.trans ht).le, Real.rpow_ofNat]
    ring
  have hc : ContinuousOn (tailDerivative a) (Ioi T) := by
    have hlog : ContinuousOn Real.log (Ioi T) :=
      continuousOn_id.log (fun t ht => ne_of_gt (hT0.trans ht))
    have hexp : ContinuousOn (fun t : ℝ => Real.exp (-a / Real.log t)) (Ioi T) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.div hlog
        (fun t ht => ne_of_gt (Real.log_pos (hT.trans ht))))
    exact (hexp.mul (continuousOn_const.sub ((hlog.pow 2).const_mul 2))).div
      ((continuousOn_id.pow 3).mul (hlog.pow 2))
      (fun t ht => mul_ne_zero (pow_ne_zero _ (ne_of_gt (hT0.trans ht)))
        (pow_ne_zero _ (ne_of_gt (Real.log_pos (hT.trans ht)))))
  apply hmaj.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [Real.norm_eq_abs] using tailDerivative_abs_bound a T t ha hT ht.le

/-- Ramare page 119, the boundary weight vanishes at infinity. -/
theorem tailWeight_tendsto_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (tailWeight a) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (tailWeight_nonneg a))
    (Filter.eventually_atTop.2 ⟨2, fun t ht => tailWeight_le_inverse_square a t ha (by linarith)⟩)
  have hh := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg ht.le]
  norm_num

/-- Ramare page 119, one jump integrated on the infinite tail. -/
theorem count_step_tail_integral (T v c : ℝ) (hTv : T < v)
    (f f' : ℝ → ℝ) (hd : ∀ t ∈ Ici T, HasDerivAt f (f' t) t)
    (hi : IntegrableOn f' (Ioi T)) (hz : Tendsto f atTop (𝓝 0)) :
    (∫ t in Ioi T, (Ici v).indicator (fun t => c * f' t) t) = -c * f v := by
  have hset : Ioi T ∩ Ici v = Ici v := by
    ext t
    exact ⟨fun h => h.2, fun h => ⟨hTv.trans_le h, h⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, hset, integral_Ici_eq_integral_Ioi,
    integral_const_mul]
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t ht => hd t (hTv.le.trans ht)) (hi.mono_set (Ioi_subset_Ioi hTv.le)) hz
  rw [hh]
  ring

/-- Ramare page 119, a countable real-ordinate counting function. -/
noncomputable def countSeries {ι : Type*} (h c : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, if h i ≤ t then c i else 0

/-- Ramare page 119 first display, partial summation with an explicit
absolute-integral hypothesis for the exchange of sum and integral. -/
theorem infinite_partial_summation {ι : Type*} [Countable ι]
    (h c : ι → ℝ) (T : ℝ) (hT : ∀ i, T < h i)
    (f f' : ℝ → ℝ) (hd : ∀ t ∈ Ici T, HasDerivAt f (f' t) t)
    (hi : IntegrableOn f' (Ioi T)) (hz : Tendsto f atTop (𝓝 0))
    (habs : Summable (fun i => ∫ t in Ioi T,
      ‖(Ici (h i)).indicator (fun t => c i * f' t) t‖)) :
    HasSum (fun i => c i * f (h i))
      (-(∫ t in Ioi T, countSeries h c t * f' t)) := by
  have hfi (i : ι) : IntegrableOn
      ((Ici (h i)).indicator (fun t => c i * f' t)) (Ioi T) :=
    (hi.const_mul (c i)).indicator measurableSet_Ici
  have hh := (hasSum_integral_of_summable_integral_norm hfi habs).neg
  have heq : (fun i => -(∫ t in Ioi T,
      (Ici (h i)).indicator (fun t => c i * f' t) t)) =
      (fun i => c i * f (h i)) := by
    funext i
    rw [count_step_tail_integral T (h i) (c i) (hT i) f f' hd hi hz]
    ring
  rw [heq] at hh
  convert hh using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  rw [countSeries, ← tsum_mul_right]
  apply tsum_congr
  intro i
  by_cases ht : h i ≤ t <;> simp [ht]

/-- Ramare page 119 second and third displays, the smooth counting main term. -/
noncomputable def smoothCount (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * Real.log (t / (2 * Real.pi)) - t / (2 * Real.pi) + 7 / 8

/-- Ramare page 119 third display, derivative of the smooth zero count. -/
theorem smoothCount_hasDerivAt (t : ℝ) (ht : 0 < t) :
    HasDerivAt smoothCount (Real.log (t / (2 * Real.pi)) / (2 * Real.pi)) t := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hv : t / (2 * Real.pi) ≠ 0 := div_ne_zero ht.ne' hpi
  have hd := (hasDerivAt_id t).div_const (2 * Real.pi)
  have hh := ((hd.mul (hd.log hv)).sub hd).add_const (7 / 8)
  convert hh using 1
  · funext u
    rfl
  · simp only [id_eq]
    field_simp [ht.ne', hpi]
    <;> ring

/-- Ramare page 119 second and third displays, signed discrepancy split.
All three integrals and the vanishing boundary are explicit premises. -/
theorem counting_error_identity (T N0 : ℝ) (N M M' f f' : ℝ → ℝ)
    (hM : ∀ t ∈ Ici T, HasDerivAt M (M' t) t)
    (hf : ∀ t ∈ Ici T, HasDerivAt f (f' t) t)
    (hiM : IntegrableOn (fun t => M' t * f t) (Ioi T))
    (hif : IntegrableOn (fun t => (M t - N0) * f' t) (Ioi T))
    (hiD : IntegrableOn (fun t => (N t - M t) * f' t) (Ioi T))
    (hlim : Tendsto (fun t => (M t - N0) * f t) atTop (𝓝 0)) :
    -(∫ t in Ioi T, (N t - N0) * f' t) =
      (M T - N0) * f T + (∫ t in Ioi T, M' t * f t) -
        ∫ t in Ioi T, (N t - M t) * f' t := by
  have hd (t : ℝ) (ht : t ∈ Ici T) :
      HasDerivAt (fun t => (M t - N0) * f t)
        (M' t * f t + (M t - N0) * f' t) t :=
    ((hM t ht).sub_const N0).mul (hf t ht)
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hiM.add hif) hlim
  rw [integral_add hiM hif, zero_sub] at hh
  have heq : (fun t => (N t - N0) * f' t) =
      fun t => (M t - N0) * f' t + (N t - M t) * f' t := by
    funext t
    ring
  rw [heq, integral_add hif hiD]
  linarith

/-- Ramare page 118, the exact critical-line magnitude before summation. -/
theorem critical_line_term_norm (x : ℝ) (hx : 0 < x) (z : ℂ)
    (hz : z.re = 1 / 2) (m : ℕ) :
    ‖(m : ℂ) * (x : ℂ) ^ (z - 1) / (z * (z - 1))‖ =
      (m : ℝ) / (Real.sqrt x * ‖z * (z - 1)‖) := by
  rw [norm_div, norm_mul, Complex.norm_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp only [Complex.sub_re, Complex.one_re, hz]
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  ring

/-- Reflection of a strip zero, with its analytic multiplicity. -/
private theorem reflected_zero_and_order_m4v9 {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    riemannZeta (1 - ρ) = 0 ∧
      analyticOrderNatAt riemannZeta (1 - ρ) = analyticOrderNatAt riemannZeta ρ := by
  let F : ℂ → ℂ := fun s =>
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (Real.pi * s / 2)
  have hnn {s : ℂ} (hs : 0 < s.re) : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    rw [hn] at hs
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hcos {s : ℂ} (hs : ∀ k : ℤ, s ≠ 2 * k + 1) :
      Complex.cos (Real.pi * s / 2) ≠ 0 := by
    intro hc
    rw [Complex.cos_eq_zero_iff] at hc
    obtain ⟨k, hk⟩ := hc
    apply hs k
    have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have heq : (Real.pi : ℂ) * s = (2 * k + 1) * Real.pi := by
      linear_combination 2 * hk
    have hcancel := mul_left_cancel₀ hπ (heq.trans (mul_comm _ _))
    exact hcancel
  have hodd : ∀ k : ℤ, ρ ≠ 2 * k + 1 := by
    intro k hk
    have hre := congr_arg Complex.re hk
    simp at hre
    rw [hre] at h0 h1
    have ha : (-1 : ℝ) < k := by linarith
    have hb : (k : ℝ) < 0 := by linarith
    have ha' : (-1 : ℤ) < k := by exact_mod_cast ha
    have hb' : k < 0 := by exact_mod_cast hb
    omega
  have hF0 : F ρ ≠ 0 := by
    dsimp [F]
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero hπ
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      ((Complex.cpow_ne_zero_iff).2 (Or.inl h2π))) (Complex.Gamma_ne_zero (hnn h0))) (hcos hodd)
  have hFd {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ F s := by
    dsimp [F]
    have h2π : (2 * (Real.pi : ℂ)) ≠ 0 := by
      have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact mul_ne_zero two_ne_zero hπ
    apply DifferentiableAt.mul
    · apply DifferentiableAt.mul
      · apply DifferentiableAt.const_mul
        exact (differentiableAt_id.neg).const_cpow (Or.inl h2π)
      · exact Complex.differentiableAt_Gamma s (hnn hs)
    · exact Complex.differentiableAt_cos.comp s
        ((differentiableAt_id.const_mul _).div_const _)
  have hopen : IsOpen {s : ℂ | 0 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hFa : AnalyticAt ℂ F ρ := by
    have hd : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
      fun _ hs => (hFd hs).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds h0)
  have hfe (s : ℂ) (hs0 : 0 < s.re) (hs1 : s.re < 1) :
      riemannZeta (1 - s) = F s * riemannZeta s := by
    have hsne : s ≠ 1 := by
      intro h
      rw [h] at hs1
      simp at hs1
    rw [riemannZeta_one_sub (hnn hs0) hsne]
  have hzref : riemannZeta (1 - ρ) = 0 := by
    rw [hfe ρ h0 h1, hz, mul_zero]
  refine ⟨hzref, ?_⟩
  have hρmem : ρ ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} := ⟨h0, h1⟩
  have hρ1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticAt_riemannZeta hρ1
  have hAff : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ := analyticAt_const.sub analyticAt_id
  have hcomp : analyticOrderAt (riemannZeta ∘ fun s : ℂ => 1 - s) ρ =
      analyticOrderAt riemannZeta (1 - ρ) := by
    apply analyticOrderAt_comp_of_deriv_ne_zero hAff
    have hd : deriv (fun s : ℂ => 1 - s) ρ = -1 := by
      have hd' : HasDerivAt (fun s : ℂ => 1 - s) (-1) ρ := by
        simpa using (hasDerivAt_id ρ).const_sub (1 : ℂ)
      exact hd'.deriv
    rw [hd]
    norm_num
  have hstripopen : IsOpen {s : ℂ | 0 < s.re ∧ s.re < 1} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hev : (riemannZeta ∘ fun s : ℂ => 1 - s) =ᶠ[𝓝 ρ] (F * riemannZeta) := by
    filter_upwards [hstripopen.mem_nhds hρmem] with s hs
    simp only [Function.comp_apply, Pi.mul_apply]
    exact hfe s hs.1 hs.2
  have hmul : analyticOrderAt (F * riemannZeta) ρ = analyticOrderAt riemannZeta ρ := by
    rw [analyticOrderAt_mul hFa hζ, analyticOrderAt_eq_zero.mpr (Or.inr hF0), zero_add]
  have heq : analyticOrderAt riemannZeta (1 - ρ) = analyticOrderAt riemannZeta ρ := by
    rw [← hcomp, analyticOrderAt_congr hev, hmul]
  simp only [analyticOrderNatAt, heq]

/-- A nontrivial zero has positive analytic multiplicity. -/
private theorem zeta_order_pos_m4v9 {ρ : ℂ} (hρ : riemannZeta ρ = 0) (h1 : ρ ≠ 1) :
    1 ≤ analyticOrderNatAt riemannZeta ρ := by
  have hU : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun _ hz => analyticAt_riemannZeta hz
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have h2 : analyticOrderAt riemannZeta 2 ≠ ⊤ := by
    rw [analyticOrderAt_eq_zero.mpr
      (Or.inr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))]
    simp
  have htop : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    hU.analyticOrderAt_ne_top_of_isPreconnected hconn (x := 2) (y := ρ)
      (by simp) (by simpa using h1) h2
  have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [ne_eq, analyticOrderAt_eq_zero]
    push_neg
    exact ⟨analyticAt_riemannZeta h1, hρ⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast]
  rw [← hn] at h0
  exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast h0)

/-- The real-part mass of a distinct reflected pair is at most the global constant. -/
private theorem pair_real_mass_le_m4v9 {z : ℂ}
    (hz : riemannZeta z = 0) (h0 : 0 < z.re) (h1 : z.re < 1)
    (hne : z ≠ 1 - z) :
    (analyticOrderNatAt riemannZeta z : ℝ) *
        (2 * ((1 / z).re + (1 / (1 - z)).re)) ≤
      2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by
  classical
  have href := reflected_zero_and_order_m4v9 h0 h1 hz
  let S : Finset ℂ := {z, 1 - z}
  have hS : ∀ w ∈ S, riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1 := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨hz, h0, h1⟩
    · refine ⟨href.1, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.one_re] <;> linarith
  have hm := LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_zero_mass_proof S hS
  have hsum : (∑ w ∈ S, (analyticOrderNatAt riemannZeta w : ℝ) * (2 * (1 / w).re)) =
      (analyticOrderNatAt riemannZeta z : ℝ) *
        (2 * ((1 / z).re + (1 / (1 - z)).re)) := by
    simp only [S]
    rw [Finset.sum_pair hne]
    rw [href.2]
    ring
  rwa [hsum] at hm

/-- A universal lower bound for the paired real-part weight in the open strip. -/
private theorem paired_re_lower_m4v9 {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) :
    (1 : ℝ) / (1 + z.im ^ 2) ≤ (1 / z).re + (1 / (1 - z)).re := by
  set σ : ℝ := z.re with hσdef
  set t : ℝ := z.im with htdef
  have hσ0 : 0 < σ := by rw [hσdef]; exact h0
  have hσ1 : σ < 1 := by rw [hσdef]; exact h1
  set a : ℝ := Complex.normSq z with hadef
  set b : ℝ := Complex.normSq (1 - z) with hbdef
  have ha_eq : a = σ ^ 2 + t ^ 2 := by
    rw [hadef]
    simp only [Complex.normSq_apply, hσdef, htdef]
    ring
  have hb_eq : b = (1 - σ) ^ 2 + t ^ 2 := by
    rw [hbdef]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hσdef, htdef]
    ring
  have ha_pos : 0 < a := by rw [ha_eq]; positivity
  have hb_pos : 0 < b := by rw [hb_eq]; positivity
  set U : ℝ := σ * (1 - σ) + t ^ 2 with hUdef
  have hU_pos : 0 < U := by
    rw [hUdef]
    have hp : 0 < σ * (1 - σ) := mul_pos hσ0 (by linarith)
    positivity
  have hA : (1 / z).re + (1 / (1 - z)).re = U / (a * b) := by
    rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
    have hnormz : Complex.normSq z = a := hadef.symm
    have hnorm1z : Complex.normSq (1 - z) = b := hbdef.symm
    rw [hnormz, hnorm1z]
    have hre1 : (1 - z).re = 1 - σ := by
      simp only [Complex.sub_re, Complex.one_re, hσdef]
    have hrez : z.re = σ := hσdef.symm
    rw [hre1, hrez, ha_eq, hb_eq, hUdef]
    have hd1 : σ ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hd2 : (1 - σ) ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [hd1, hd2]
    ring
  rw [hA]
  have hQ : 0 < 1 + t ^ 2 := by positivity
  rw [show (1 : ℝ) / (1 + z.im ^ 2) = 1 / (1 + t ^ 2) by rw [htdef]]
  rw [div_le_div_iff₀ hQ (mul_pos ha_pos hb_pos)]
  have hp : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
  have hfactor : U * (1 + t ^ 2) - a * b =
      (σ * (1 - σ)) * (3 * t ^ 2 + σ ^ 2 - σ + 1) := by
    rw [hUdef, ha_eq, hb_eq]
    ring
  have hsecond : 0 ≤ 3 * t ^ 2 + σ ^ 2 - σ + 1 := by
    nlinarith [sq_nonneg t, sq_nonneg (σ - 1 / 2)]
  have hterm : 0 ≤ (σ * (1 - σ)) * (3 * t ^ 2 + σ ^ 2 - σ + 1) :=
    mul_nonneg hp hsecond
  nlinarith

/-- Off the critical line, every strip zero has ordinate greater than six. -/
private theorem six_lt_abs_im_of_off_line_m4v9 {z : ℂ}
    (hz : riemannZeta z = 0) (h0 : 0 < z.re) (h1 : z.re < 1)
    (hline : z.re ≠ 1 / 2) : 6 < |z.im| := by
  have hne : z ≠ 1 - z := by
    intro heq
    apply hline
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hm := pair_real_mass_le_m4v9 hz h0 h1 hne
  have hz1 : z ≠ 1 := by
    intro heq
    rw [heq] at h1
    simp at h1
  have hordNat := zeta_order_pos_m4v9 hz hz1
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta z : ℝ) := by
    exact_mod_cast hordNat
  have hlow := paired_re_lower_m4v9 h0 h1
  have hC := LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_constant_lt
  by_contra! him
  have hsq : z.im ^ 2 ≤ (6 : ℝ) ^ 2 := by
    have hmul := mul_le_mul him him (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 6)
    simpa [sq_abs, sq] using hmul
  have hden : 1 + z.im ^ 2 ≤ (37 : ℝ) := by nlinarith
  have h37 : (1 : ℝ) / 37 ≤ 1 / (1 + z.im ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hg : (1 : ℝ) / 37 ≤ (1 / z).re + (1 / (1 - z)).re := h37.trans hlow
  have hg0 : 0 ≤ 2 * ((1 / z).re + (1 / (1 - z)).re) := by
    have hnonneg : 0 ≤ (1 : ℝ) / 37 := by norm_num
    linarith
  have hmg : 2 * ((1 / z).re + (1 / (1 - z)).re) ≤
      (analyticOrderNatAt riemannZeta z : ℝ) *
        (2 * ((1 / z).re + (1 / (1 - z)).re)) := by
    calc
      _ = 1 * (2 * ((1 / z).re + (1 / (1 - z)).re)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hord hg0
  nlinarith

/-- On the critical line, the reciprocal denominator equals the paired real-part weight. -/
private theorem reciprocal_eq_paired_of_re_half_m4v9 {z : ℂ} (hz : z.re = 1 / 2) :
    (1 : ℝ) / ‖z * (z - 1)‖ = (1 / z).re + (1 / (1 - z)).re := by
  have hprod : z * (z - 1) = -(((1 / 4 + z.im ^ 2 : ℝ) : ℂ)) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hz, sq] <;> ring
  have hnorm : ‖z * (z - 1)‖ = 1 / 4 + z.im ^ 2 := by
    rw [hprod, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have htwo : (1 : ℝ) / ‖z * (z - 1)‖ = 2 * (1 / z).re := by
    rw [hnorm]
    have hpos : (0 : ℝ) < 1 / 4 + z.im ^ 2 := by positivity
    rw [show (1 : ℝ) / (1 / 4 + z.im ^ 2) = (1 / 4 + z.im ^ 2)⁻¹ from one_div _,
      show (1 / z : ℂ) = z⁻¹ from one_div z, Complex.inv_re, Complex.normSq_apply]
    rw [show z.re = 1 / 2 by exact hz]
    field_simp [hpos.ne']
    ring
  have href : (1 / (1 - z)).re = (1 / z).re := by
    rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
    simp only [Complex.sub_re, Complex.one_re, Complex.normSq_apply, Complex.sub_im,
      Complex.one_im, hz]
    ring_nf
  rw [htwo, href]
  ring

/-- Above ordinate six, the reciprocal mass is at most the paired weight times 73/72. -/
private lemma reciprocal_norm_le_six_m4v9 {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (ht : 6 < |z.im|) :
    (1 : ℝ) / ‖z * (z - 1)‖ ≤
      (1 + 1 / (2 * (6 : ℝ) ^ 2)) * ((1 / z).re + (1 / (1 - z)).re) := by
  set σ : ℝ := z.re with hσdef
  set t : ℝ := z.im with htdef
  have ht_abs : (6 : ℝ) < |t| := by rw [htdef]; exact ht
  have ht_pos : 0 < t ^ 2 := by
    have : t ≠ 0 := abs_pos.mp (lt_trans (by norm_num) ht_abs)
    positivity
  have ht_ne : t ≠ 0 := abs_pos.mp (lt_trans (by norm_num) ht_abs)
  have hσ0 : 0 < σ := by rw [hσdef]; exact h0
  have hσ1 : σ < 1 := by rw [hσdef]; exact h1
  set a : ℝ := Complex.normSq z with hadef
  set b : ℝ := Complex.normSq (1 - z) with hbdef
  have ha_pos : 0 < a := by
    rw [hadef]
    apply Complex.normSq_pos.mpr
    intro hz
    have h0' : (0 : ℝ) < z.re := by simpa [hσdef] using h0
    rw [hz] at h0'; simp at h0'
  have hb_pos : 0 < b := by
    rw [hbdef]
    apply Complex.normSq_pos.mpr
    intro hz; have := congr_arg Complex.re hz; simp at this; linarith
  have ha_eq : a = σ ^ 2 + t ^ 2 := by
    rw [hadef]; simp only [Complex.normSq_apply, hσdef, htdef]; ring
  have hb_eq : b = (1 - σ) ^ 2 + t ^ 2 := by
    rw [hbdef]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hσdef, htdef]
    ring
  have hnormSq_sub : Complex.normSq (z - 1) = b := by
    have : z - 1 = -(1 - z) := by ring
    rw [this, Complex.normSq_neg, hbdef]
  have hnorm : ‖z * (z - 1)‖ = Real.sqrt (a * b) := by
    rw [show ‖z * (z - 1)‖ = Real.sqrt (Complex.normSq (z * (z - 1))) from
      Complex.norm_def _, Complex.normSq_mul, hnormSq_sub, ← hadef]
  have hA : (1 / z).re + (1 / (1 - z)).re =
      ((σ * (1 - σ) + t ^ 2) / (a * b)) := by
    rw [one_div, one_div, Complex.inv_re, Complex.inv_re]
    have hnormz : Complex.normSq z = a := hadef.symm
    have hnorm1z : Complex.normSq (1 - z) = b := hbdef.symm
    rw [hnormz, hnorm1z]
    have hre1 : (1 - z).re = 1 - σ := by
      simp only [Complex.sub_re, Complex.one_re, hσdef]
    have hrez : z.re = σ := hσdef.symm
    rw [hre1, hrez, ha_eq, hb_eq]
    have hd1 : σ ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hd2 : (1 - σ) ^ 2 + t ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
    ring
  set U : ℝ := σ * (1 - σ) + t ^ 2 with hUdef
  have hU_nonneg : 0 ≤ U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith [ht_pos]
  have hU_pos : 0 < U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith [ht_pos]
  have hU_ge : t ^ 2 ≤ U := by
    rw [hUdef]
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    linarith
  have hcross : (1 - 2 * σ) ^ 2 ≤ 1 := by
    have hprod : 0 ≤ σ * (1 - σ) := mul_nonneg hσ0.le (by linarith)
    nlinarith
  have hab_eq : a * b = U ^ 2 + t ^ 2 * (1 - 2 * σ) ^ 2 := by
    rw [ha_eq, hb_eq, hUdef]
    ring
  have hsqrt_le : Real.sqrt (a * b) ≤ U * (1 + 1 / (2 * t ^ 2)) := by
    have hsplit : (U * (1 + 1 / (2 * t ^ 2))) ^ 2 =
        U ^ 2 + U ^ 2 * (1 / t ^ 2 + 1 / (4 * t ^ 4)) := by
      field_simp [ht_ne]
      ring
    have hsquare : a * b ≤ (U * (1 + 1 / (2 * t ^ 2))) ^ 2 := by
      rw [hab_eq, hsplit]
      have h1 : t ^ 2 * (1 - 2 * σ) ^ 2 ≤ t ^ 2 := by
        calc t ^ 2 * (1 - 2 * σ) ^ 2 ≤ t ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hcross ht_pos.le
          _ = t ^ 2 := mul_one _
      have h2 : t ^ 2 ≤ U ^ 2 * (1 / t ^ 2) := by
        have hdiv : t ^ 2 ≤ U ^ 2 / t ^ 2 := by
          rw [le_div_iff₀ ht_pos]
          have hsq : t ^ 2 * t ^ 2 ≤ U ^ 2 := by
            have := mul_le_mul hU_ge hU_ge ht_pos.le hU_nonneg
            simpa [sq] using this
          simpa [mul_comm, mul_left_comm, mul_assoc] using hsq
        calc t ^ 2 ≤ U ^ 2 / t ^ 2 := hdiv
          _ = U ^ 2 * (1 / t ^ 2) := by rw [div_eq_mul_one_div]
      have h3 : U ^ 2 * (1 / t ^ 2) ≤ U ^ 2 * (1 / t ^ 2 + 1 / (4 * t ^ 4)) := by
        have hnn : 0 ≤ 1 / (4 * t ^ 4) := by positivity
        have hle2 : 1 / t ^ 2 ≤ 1 / t ^ 2 + 1 / (4 * t ^ 4) := by linarith
        exact mul_le_mul_of_nonneg_left hle2 (sq_nonneg U)
      linarith
    have hc_t : 0 ≤ 1 + 1 / (2 * t ^ 2) := by
      have hdiv : 0 ≤ 1 / (2 * t ^ 2) :=
        div_nonneg zero_le_one (by nlinarith [ht_pos])
      linarith
    have hnonneg : 0 ≤ U * (1 + 1 / (2 * t ^ 2)) :=
      mul_nonneg hU_nonneg hc_t
    rw [← Real.sqrt_sq hnonneg]
    exact Real.sqrt_le_sqrt hsquare
  have hsqrt_le_6 : Real.sqrt (a * b) ≤ U * (1 + 1 / (2 * (6 : ℝ) ^ 2)) := by
    refine hsqrt_le.trans ?_
    apply mul_le_mul_of_nonneg_left _ hU_pos.le
    have hsq6 : (6 : ℝ) ^ 2 ≤ t ^ 2 := by
      have habs : (6 : ℝ) ≤ |t| := le_of_lt ht_abs
      have hm := mul_le_mul habs habs (by norm_num) (abs_nonneg t)
      simpa [sq_abs, sq] using hm
    have hden : 2 * (6 : ℝ) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have hinv : 1 / (2 * t ^ 2) ≤ 1 / (2 * (6 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by positivity) hden
    linarith
  rw [hnorm, hA]
  have hs_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha_pos hb_pos)
  have hab_sq : a * b = Real.sqrt (a * b) ^ 2 :=
    (Real.sq_sqrt (mul_nonneg ha_pos.le hb_pos.le)).symm
  have hRHS_eq : (1 + 1 / (2 * (6 : ℝ) ^ 2)) * (U / (a * b)) =
      (1 + 1 / (2 * (6 : ℝ) ^ 2)) * (U / Real.sqrt (a * b) ^ 2) := by
    conv_lhs => rw [hab_sq]
  rw [hRHS_eq]
  have hfold : (1 + 1 / (2 * (6 : ℝ) ^ 2)) *
      (U / Real.sqrt (a * b) ^ 2) =
      ((1 + 1 / (2 * (6 : ℝ) ^ 2)) * U) / Real.sqrt (a * b) ^ 2 := by
    rw [mul_div_assoc']
  rw [hfold]
  rw [div_le_div_iff₀ hs_pos (pow_pos hs_pos 2)]
  have hmul := mul_le_mul_of_nonneg_right hsqrt_le_6 hs_pos.le
  calc (1 : ℝ) * Real.sqrt (a * b) ^ 2
      = Real.sqrt (a * b) * Real.sqrt (a * b) := by ring
    _ ≤ (U * (1 + 1 / (2 * (6 : ℝ) ^ 2))) * Real.sqrt (a * b) := hmul
    _ = ((1 + 1 / (2 * (6 : ℝ) ^ 2)) * U) * Real.sqrt (a * b) := by ring

/-- The pointwise reciprocal-mass bound for every strip zero. -/
private theorem reciprocal_mass_term_le_m4v9 {z : ℂ}
    (hz : riemannZeta z = 0) (h0 : 0 < z.re) (h1 : z.re < 1) :
    (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖ ≤
      (1 + 1 / (2 * (6 : ℝ) ^ 2)) *
        ((analyticOrderNatAt riemannZeta z : ℝ) *
          ((1 / z).re + (1 / (1 - z)).re)) := by
  have hg : 0 ≤ (1 / z).re + (1 / (1 - z)).re := by
    have hp : 0 < (1 : ℝ) / (1 + z.im ^ 2) := by positivity
    exact hp.le.trans (paired_re_lower_m4v9 h0 h1)
  have hc : (1 : ℝ) ≤ 1 + 1 / (2 * (6 : ℝ) ^ 2) := by norm_num
  have hbase : (1 : ℝ) / ‖z * (z - 1)‖ ≤
      (1 + 1 / (2 * (6 : ℝ) ^ 2)) * ((1 / z).re + (1 / (1 - z)).re) := by
    by_cases hline : z.re = 1 / 2
    · rw [reciprocal_eq_paired_of_re_half_m4v9 hline]
      calc
        _ = 1 * ((1 / z).re + (1 / (1 - z)).re) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hc hg
    · exact reciprocal_norm_le_six_m4v9 h0 h1 (six_lt_abs_im_of_off_line_m4v9 hz h0 h1 hline)
  calc
    (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖
        = (analyticOrderNatAt riemannZeta z : ℝ) * (1 / ‖z * (z - 1)‖) := by
            rw [div_eq_mul_one_div]
    _ ≤ (analyticOrderNatAt riemannZeta z : ℝ) *
          ((1 + 1 / (2 * (6 : ℝ) ^ 2)) * ((1 / z).re + (1 / (1 - z)).re)) :=
        mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The full reciprocal-mass bound from the clean real-part zero-mass theorem. -/
private theorem reciprocal_mass_global_m4v9 (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.047 := by
  classical
  let c : ℝ := 1 + 1 / (2 * (6 : ℝ) ^ 2)
  let C : ℝ := 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)
  have hc : 0 < c := by dsimp [c]; norm_num
  have hterm (z : ℂ) (hz : z ∈ s) :
      (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖ ≤
        c * ((analyticOrderNatAt riemannZeta z : ℝ) *
          ((1 / z).re + (1 / (1 - z)).re)) := by
    dsimp [c]
    exact reciprocal_mass_term_le_m4v9 (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2
  have hsum : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤
      c * ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((1 / z).re + (1 / (1 - z)).re) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hm1 := LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_zero_mass_proof s hs
  have hinj : Set.InjOn (fun z : ℂ => 1 - z) (s : Set ℂ) := by
    intro a _ b _ hab
    have h := congrArg (fun w : ℂ => 1 - w) hab
    simpa using h
  have hsref : ∀ w ∈ s.image (fun z : ℂ => 1 - z),
      riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1 := by
    intro w hw
    rw [Finset.mem_image] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    have href := reflected_zero_and_order_m4v9 (hs z hz).2.1 (hs z hz).2.2 (hs z hz).1
    refine ⟨href.1, ?_, ?_⟩ <;> simp only [Complex.sub_re, Complex.one_re] <;>
      linarith [(hs z hz).2.1, (hs z hz).2.2]
  have hm2 := LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_zero_mass_proof
    (s.image (fun z : ℂ => 1 - z)) hsref
  have hreindex :
      (∑ w ∈ s.image (fun z : ℂ => 1 - z),
        (analyticOrderNatAt riemannZeta w : ℝ) * (2 * (1 / w).re)) =
        ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (2 * (1 / (1 - z)).re) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    rw [(reflected_zero_and_order_m4v9 (hs z hz).2.1 (hs z hz).2.2 (hs z hz).1).2]
  rw [hreindex] at hm2
  have hm1' : 2 * (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re) ≤ C := by
    rw [Finset.mul_sum]
    dsimp [C]
    convert hm1 using 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring
  have hm2' : 2 * (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re) ≤ C := by
    rw [Finset.mul_sum]
    dsimp [C]
    convert hm2 using 1 <;> apply Finset.sum_congr rfl <;> intro z hz <;> ring
  have hsplit : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
        ((1 / z).re + (1 / (1 - z)).re)) =
      (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / z).re) +
        ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) * (1 / (1 - z)).re := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    ring
  have hgC : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) *
      ((1 / z).re + (1 / (1 - z)).re)) ≤ C := by
    rw [hsplit]
    linarith
  have hnum : c * C < 0.047 := by
    have hC := LeanLab.ChirreHagen2025.Decomp536aSplitMassP2.lemma43_constant_lt
    have hlt : c * C < c * 0.0462 := mul_lt_mul_of_pos_left hC hc
    calc
      c * C < c * 0.0462 := hlt
      _ < 0.047 := by dsimp [c]; norm_num
  exact (hsum.trans (mul_le_mul_of_nonneg_left hgC hc.le)).trans hnum.le

/-- Every reciprocal-mass summand is nonnegative. -/
theorem reciprocal_mass_summand_nonneg (z : ℂ) :
    0 ≤ (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖ :=
  div_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

/-- LEAF. Ramare page 118 Lemma 4.3 and the first estimate after equation 5.1.
The source verifies the first zeros and uses Lemma 4.2 for their tail.
Zeros are counted with analytic multiplicity. This is a finite subsum
of the source reciprocal-mass bound 0.047, with no power of x. -/
theorem verified_reciprocal_mass (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1) :
    (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.047 := by
  classical
  -- Empty finite set is immediate; the nonempty case uses the global helper above.
  by_cases hempty : s = ∅
  · subst hempty
    simp
    norm_num
  · -- The permitted import supplies a proved real-part zero-mass bound.
    have _hpos : 0 ≤ ∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖ :=
      Finset.sum_nonneg fun z _ => reciprocal_mass_summand_nonneg z
    -- The permitted P2Aux import supplies the real-part zero mass. Reflection and
    -- the elementary 73/72 denominator estimate close the uniform finite-subsum bound.
    have hbound : (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) ≤ 0.047 := by exact reciprocal_mass_global_m4v9 s hs
    exact hbound

/-- LEAF. Ramare page 118 paragraph after Lemma 4.3, citing Gourdon.
Every nontrivial zero through the verified height T0 is on the critical line.
This finite-height verification does not assume RH at other heights. -/
theorem verified_low_zeros (z : ℂ)
    (hz : riemannZeta z = 0) (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (hT : |z.im| ≤ 2.44 * 10 ^ 12) : z.re = 1 / 2 := by
  have h_not_ge_one : ¬ (1 ≤ z.re) := by
    intro h
    have h₁ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re h
    contradiction
  -- Trivial zeros cover Re <= 0: zeta(s) = 0 there only at 0, -2, -4, ..., all excluded by 0 < z.re.
  -- That classification (riemannZeta_eq_zero_iff_of_re_nonpos) leaves exactly the open strip.
  have h_not_nonpos : ¬ (z.re ≤ 0) := by
    intro h
    linarith
  -- The remaining possibility 0 < z.re < 1 with |z.im| <= 2.44·10^12 is precisely the
  -- finite-height critical-line computation (Gourdon; Platt–Trudgian). Mathlib 4.35 has
  -- qualitative zero discreteness only and no such certificate, so the last step is left
  -- as a sorry inside this proof attempt.
  have h_critical : z.re = 1 / 2 := by sorry
  exact h_critical

/-- Ramare page 118, the verified low-zero contribution to equation 5.1.
CONDITIONAL ON the reciprocal-mass certificate and finite-height verification. -/
theorem low_zero_sum_bound (x : ℝ) (hx : 0 < x) (s : Finset ℂ)
    (hs : ∀ z ∈ s, riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧
      |z.im| ≤ 2.44 * 10 ^ 12) :
    ‖∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℂ) *
      (x : ℂ) ^ (z - 1) / (z * (z - 1))‖ ≤ 0.047 / Real.sqrt x := by
  have hr (z : ℂ) (hz : z ∈ s) : z.re = 1 / 2 :=
    verified_low_zeros z (hs z hz).1 (hs z hz).2.1 (hs z hz).2.2.1 (hs z hz).2.2.2
  calc
    _ ≤ ∑ z ∈ s, ‖(analyticOrderNatAt riemannZeta z : ℂ) *
        (x : ℂ) ^ (z - 1) / (z * (z - 1))‖ := norm_sum_le _ _
    _ = (∑ z ∈ s, (analyticOrderNatAt riemannZeta z : ℝ) / ‖z * (z - 1)‖) /
        Real.sqrt x := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z hz
      rw [critical_line_term_norm x hx z (hr z hz)]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (verified_reciprocal_mass s
      (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1, (hs z hz).2.2.1⟩)) (Real.sqrt_nonneg _)

/-- Ramare page 118, imaginary parts dominate the zero denominator. -/
theorem denominator_im_sq (z : ℂ) : z.im ^ 2 ≤ ‖z * (z - 1)‖ := by
  have h1 := Complex.abs_im_le_norm z
  have h2 := Complex.abs_im_le_norm (z - 1)
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at h2
  rw [norm_mul, ← sq_abs z.im, pow_two]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

/-- Ramare page 118, the paired zero numerator after reflection. -/
theorem paired_numerator_bound (x φ : ℝ) (hx : 1 ≤ x) (z : ℂ)
    (hlo : φ ≤ z.re) (hhi : z.re ≤ 1 - φ) :
    ‖(x : ℂ) ^ (z - 1) + (x : ℂ) ^ (-z)‖ ≤
      1 / Real.sqrt x + x ^ (-φ) := by
  have hx0 : 0 < x := by linarith
  have hhalf : x ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re]
  by_cases hh : z.re ≤ 1 / 2
  · have h1 := Real.rpow_le_rpow_of_exponent_le hx (show z.re - 1 ≤ -(1 / 2) by linarith)
    have h2 := Real.rpow_le_rpow_of_exponent_le hx (show -z.re ≤ -φ by linarith)
    rw [hhalf] at h1
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le hx (show z.re - 1 ≤ -φ by linarith)
    have h2 := Real.rpow_le_rpow_of_exponent_le hx (show -z.re ≤ -(1 / 2) by linarith)
    rw [hhalf] at h2
    linarith

/-- Ramare page 119 first display, specialized to the actual zero-tail weight.
The sum-integral exchange retains its absolute-integral premise. -/
theorem tail_partial_summation {ι : Type*} [Countable ι]
    (h c : ι → ℝ) (a T : ℝ) (ha : 0 ≤ a) (hT : 1 < T) (hh : ∀ i, T < h i)
    (habs : Summable (fun i => ∫ t in Ioi T,
      ‖(Ici (h i)).indicator (fun t => c i * tailDerivative a t) t‖)) :
    HasSum (fun i => c i * tailWeight a (h i))
      (-(∫ t in Ioi T, countSeries h c t * tailDerivative a t)) := by
  exact infinite_partial_summation h c T hh (tailWeight a) (tailDerivative a)
    (fun t ht => tailWeight_hasDerivAt a t (hT.trans_le ht))
    (tailDerivative_integrable a T ha hT) (tailWeight_tendsto_zero a ha) habs
/-- Ramare page 118 first bound after equation 5.1, a paired high-zero term. -/
theorem paired_term_bound (x φ : ℝ) (hx : 1 ≤ x) (z : ℂ) (hzi : z.im ≠ 0)
    (hlo : φ ≤ z.re) (hhi : z.re ≤ 1 - φ) (m : ℕ) :
    ‖(m : ℂ) * ((x : ℂ) ^ (z - 1) + (x : ℂ) ^ (-z)) / (z * (z - 1))‖ ≤
      (m : ℝ) / (Real.sqrt x * ‖z * (z - 1)‖) +
        (m : ℝ) * x ^ (-φ) / z.im ^ 2 := by
  have hD := denominator_im_sq z
  have hi2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzi
  rw [norm_div, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (m : ℝ) * (1 / Real.sqrt x + x ^ (-φ)) / ‖z * (z - 1)‖ := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (paired_numerator_bound x φ hx z hlo hhi)
          (Nat.cast_nonneg m)) (norm_nonneg _)
    _ = (m : ℝ) / (Real.sqrt x * ‖z * (z - 1)‖) +
        (m : ℝ) * x ^ (-φ) / ‖z * (z - 1)‖ := by ring
    _ ≤ _ := add_le_add le_rfl
      (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg m)
        (Real.rpow_nonneg (by linarith : 0 ≤ x) _)) hi2 hD)

/-- Ramare page 119, conversion from the zero-free power to phi two. -/
theorem zero_free_weight_identity (x R t : ℝ) (hx : 0 < x) :
    x ^ (-(1 / (R * Real.log t))) / t ^ 2 = tailWeight (Real.log x / R) t := by
  have he : Real.log x * (-(1 / (R * Real.log t))) =
      -(Real.log x / R) / Real.log t := by ring
  rw [Real.rpow_def_of_pos hx, he]
  rfl

/-- Ramare page 119, the auxiliary integral before the logarithmic substitution. -/
noncomputable def auxiliaryKernel (a t : ℝ) : ℝ :=
  tailWeight a t * Real.log t / (2 * Real.pi)

/-- Ramare page 119 definition of I, the exact logarithmic Jacobian. -/
theorem auxiliary_log_jacobian (a t : ℝ) (ht : 0 < t) :
    t⁻¹ * (Real.log t * Real.exp (-a / Real.log t - Real.log t) / (2 * Real.pi)) =
      auxiliaryKernel a t := by
  rw [Real.exp_sub, Real.exp_log ht]
  dsimp [auxiliaryKernel, tailWeight]
  ring

/-- Ramare page 119 definition of I, substitution u equal to log t. -/
theorem auxiliary_log_substitution (a T : ℝ) (hT : 0 < T) :
    (∫ t in Ioi T, auxiliaryKernel a t) =
      ∫ u in Ioi (Real.log T), u * Real.exp (-a / u - u) / (2 * Real.pi) := by
  rw [← integral_comp_log_Ioi _ hT]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (auxiliary_log_jacobian a t (hT.trans ht)).symm

/-- Ramare page 119 definition of I, actual integrability before substitution.
The existing scalar repair supplies integrability in the logarithmic variable. -/
theorem auxiliaryKernel_integrable (a T : ℝ) (ha : 0 ≤ a) (hT : 1 < T) :
    IntegrableOn (auxiliaryKernel a) (Ioi T) := by
  have hT0 : 0 < T := by linarith
  have hh := (integrableOn_comp_log_Ioi
    (fun u : ℝ => u * Real.exp (-a / u - u) / (2 * Real.pi)) hT0).2
    (IntegralRepair391c.auxiliary_integral_bound a (Real.log T) ha (Real.log_pos hT)).1
  apply hh.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa only [smul_eq_mul] using auxiliary_log_jacobian a t (hT0.trans ht)
/-- Ramare page 118 last display, a coarse logarithm bound for T0 over two pi. -/
theorem cutoff_ratio_log_le :
    Real.log ((2.44 * 10 ^ 12 : ℝ) / (2 * Real.pi)) ≤ 26.7 := by
  have hpi : (3.14 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hp : 0 < 2 * Real.pi := by positivity
  rw [Real.log_le_iff_le_exp (by positivity)]
  have he26 : (2.718 : ℝ) ^ 26 ≤ Real.exp 26 := by
    calc
      _ ≤ Real.exp 1 ^ 26 := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp 26 := by rw [← Real.exp_nat_mul]; norm_num
  have he7 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.7) 4
  norm_num [Finset.sum_range_succ] at he7
  have he : (2.718 : ℝ) ^ 26 * (12013 / 6000) ≤ Real.exp 26.7 := by
    calc
      _ ≤ Real.exp 26 * Real.exp 0.7 := by
        exact mul_le_mul he26 (by linarith) (by norm_num) (Real.exp_pos _).le
      _ = Real.exp 26.7 := by rw [← Real.exp_add]; norm_num
  apply le_trans _ he
  apply (div_le_iff₀ hp).mpr
  nlinarith

/-- Ramare page 118 last display, the printed small-tail rounding. -/
theorem small_tail_numeric :
    Real.log ((2.44 * 10 ^ 12 : ℝ) / (2 * Real.pi)) /
      (2 * Real.pi * (2.44 * 10 ^ 12)) *
      (1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12)) ≤ 1.75 / 10 ^ 12 := by
  have hpi : (3.14 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
  have hp : 0 < 2 * Real.pi := by positivity
  have hbound : 1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12) ≤ (1.000000001 : ℝ) := by
    linarith [Real.pi_lt_four]
  have hh := mul_le_mul_of_nonneg_right cutoff_ratio_log_le
    (show 0 ≤ (1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12)) / (2 * Real.pi * (2.44 * 10 ^ 12)) by positivity)
  have hrat : Real.log ((2.44 * 10 ^ 12 : ℝ) / (2 * Real.pi)) /
      (2 * Real.pi * (2.44 * 10 ^ 12)) *
      (1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12)) ≤
      26.7 * (1.000000001 : ℝ) / (2 * Real.pi * (2.44 * 10 ^ 12)) := by
    calc
      _ = Real.log ((2.44 * 10 ^ 12 : ℝ) / (2 * Real.pi)) *
          ((1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12)) / (2 * Real.pi * (2.44 * 10 ^ 12))) := by ring
      _ ≤ 26.7 * ((1 + 1.36 * (2 * Real.pi) / (2.44 * 10 ^ 12)) / (2 * Real.pi * (2.44 * 10 ^ 12))) := hh
      _ ≤ _ := by
        simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 26.7))
          (show 0 ≤ 2 * Real.pi * (2.44 * 10 ^ 12) by positivity)
  apply hrat.trans
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * (2.44 * 10 ^ 12))).mpr
  nlinarith
/-- Ramare page 119, the smooth counting term has no boundary at infinity. -/
theorem smoothCount_tail_boundary (a N0 : ℝ) :
    Tendsto (fun t => (smoothCount t - N0) * tailWeight a t) atTop (𝓝 0) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hinv : Tendsto (fun t : ℝ => 1 / t) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hb0 := ((hlog.div_const (2 * Real.pi)).sub
    (hinv.const_mul ((Real.log (2 * Real.pi) + 1) / (2 * Real.pi)))).add
      ((hinv.pow 2).const_mul (7 / 8 - N0))
  have hb : Tendsto (fun t => (smoothCount t - N0) / t ^ 2) atTop (𝓝 0) := by
    convert hb0.congr' ?_ using 1 <;> try norm_num
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [smoothCount]
    rw [Real.log_div ht.ne' hpi]
    field_simp
    <;> ring
  have he0 : Tendsto (fun t : ℝ => -a / Real.log t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have hh := ((Real.continuous_exp.tendsto 0).comp he0).mul hb
  convert hh using 1
  · funext t
    dsimp [tailWeight]
    ring
  · simp
end LeanLab.ChirreHagen2025.Decomp536a
