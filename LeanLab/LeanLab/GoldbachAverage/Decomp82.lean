import LeanLab.GoldbachAverage.GallagherConsequence82
import LeanLab.GoldbachAverage.GallagherReduction124

/-!
Decomposition of P0051 Corollary 2, arXiv 2110.14250v2 pages 19 and 20.
The final assembly has exactly the cited proposition. Its cited leaves remain explicit.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp82
open Complex Finset MeasureTheory
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap Topology ContDiff ENNReal
open WeightedPrefix82 WeightedIncrement124 I2Bound124 GallagherReduction124
open GSInputs

/-- LEAF. P0051 page 19 eq. 82. External input: Grosswald 1965,
Sur l'ordre de grandeur des differences psi x minus x et pi x minus li x.
This leaf asserts the published bound and remains cited. -/
theorem grosswald_82 : GrosswaldPsiTheta := by
  sorry

/-- LEAF. P0051 page 20 eq. 84. External input: BHMS19 Lemma 8,
Bhowmik, Halupczok, Matsumoto and Suzuki, Mathematika 65, q equal to one.
This leaf asserts the published dyadic variance bound and remains cited. -/
theorem bhms_84 : BHMSShortIntervalVariance := by
  sorry

/-- LEAF. P0051 page 20 eqs. 83 to 85. The edge bound and dyadic summation
extend the cited short interval estimate to the full interval from zero. -/
theorem full_variance_85 (hG : GrosswaldPsiTheta)
    (hD : BHMSShortIntervalVariance) : GSFullVariance := by
  exact full_variance_of_inputs hG hD

/-- LEAF. P0051 page 4 Theorem 2 eq. 19, proved on pages 8 to 10.
Gallagher's lemma bounds the local Fourier mean square by H and J. -/
theorem gallagher_19 : GSGallagherVarianceBound := by
  let fseries : (ℕ → ℂ) → ℝ → ℂ := fun a α => ∑' n : ℕ, a n * eAdd (α * n)
  let msum : (ℕ → ℂ) → ℝ → ℝ → ℂ :=
    fun a x h => ∑' n : ℕ, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
  let coeffs : ℕ → ℕ → ℂ :=
    fun N n => cf n * (Real.exp (-(1 / (N : ℝ))) : ℂ) ^ n
  have h_fourier_pairing (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2)
      (g : 𝓢(ℝ, ℂ)) :
      ∫ x : ℝ, g x * 𝓕 f x =
        ∫ x : ℝ, g x * (𝓕 (h₂.toLp f) : Lp ℂ 2) x := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume)
      Real.continuous_fourierChar (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      (by fun_prop) g.integrable h₁
    have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
      exact flip_innerₗ ℝ
    rw [hflip] at hswap
    have hd := congrArg (fun d : 𝓢'(ℝ, ℂ) => d g)
      (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
    calc
      _ = ∫ x : ℝ, (𝓕 g) x * f x := by
        simpa only [SchwartzMap.fourier_coe, Real.fourier_eq,
          VectorFourier.fourierIntegral, innerₗ_apply_apply, smul_eq_mul] using hswap.symm
      _ = ∫ x : ℝ, (𝓕 g) x * (h₂.toLp f) x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := by simpa only [smul_eq_mul] using hd
  have h_fourierIntegral_ae_eq (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2) := by
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h₁
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      ((Lp.memLp (𝓕 (h₂.toLp f))).locallyIntegrable (by norm_num))
    intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa using h_fourier_pairing f h₁ h₂ (hc'.toSchwartzMap hg')
  have h_integral_norm_sq_coe (u : Lp (α := ℝ) ℂ 2) :
      ∫ x : ℝ, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
    have hi := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def (𝕜 := ℂ) u u)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)] at hi
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      using hi.symm
  have h_integral_norm_sq_fourier (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      ∫ t : ℝ, ‖𝓕 f t‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    calc
      _ = ∫ t : ℝ, ‖(𝓕 (h₂.toLp f) : Lp ℂ 2 volume) t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [h_fourierIntegral_ae_eq f h₁ h₂] with t ht
        rw [ht]
      _ = ‖𝓕 (h₂.toLp f)‖ ^ 2 := h_integral_norm_sq_coe _
      _ = ‖h₂.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
      _ = ∫ x : ℝ, ‖f x‖ ^ 2 := by
        rw [← h_integral_norm_sq_coe]
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
  have h_fourierIntegral_memLp (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      MemLp (𝓕 f) 2 :=
    (memLp_congr_ae (h_fourierIntegral_ae_eq f h₁ h₂)).mpr (Lp.memLp _)
  have h_fourier_interval (b c : ℝ) (hbc : b ≤ c) (z : ℂ) (t : ℝ) :
      𝓕 ((Set.Ico b c).indicator (fun _ : ℝ => z)) t =
        (∫ x in b..c, Complex.exp ((-2 * Real.pi * t * Complex.I) * x)) * z := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have he (x : ℝ) : Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) =
        Complex.exp ((-2 * Real.pi * t * Complex.I) * x) := by
      congr 1
      push_cast
      ring
    simp_rw [he]
    have hind : (fun x : ℝ => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) *
        (Set.Ico b c).indicator (fun _ => z) x) =
        (Set.Ico b c).indicator (fun x => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) * z) := by
      funext x
      by_cases hx : x ∈ Set.Ico b c <;> simp [Set.indicator, hx]
    rw [hind]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hbc, intervalIntegral.integral_mul_const]
  have h_kernel_norm (h t : ℝ) :
      ‖(1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
        (-2 * Real.pi * t * Complex.I)‖ =
        |Real.sin (Real.pi * t * h)| / (Real.pi * |t|) := by
    rw [norm_div, norm_sub_rev]
    have he : ((2 * Real.pi * t * h : ℝ) : ℂ) * Complex.I =
        Complex.I * ((2 * Real.pi * t * h : ℝ) : ℂ) := mul_comm _ _
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
    have ha : 2 * Real.pi * t * h / 2 = Real.pi * t * h := by ring
    rw [ha]
    simp only [Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have h_fseries_continuous (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) : Continuous (fseries a) := by
    change Continuous (fun α : ℝ => ∑' n : ℕ, a n * eAdd (α * n))
    apply continuous_tsum (fun n : ℕ => (continuous_const : Continuous (fun _ : ℝ => a n)).mul
      (continuous_eAdd_mul (n : ℝ))) ha
    intro n α
    change ‖a n * eAdd (α * (n : ℝ))‖ ≤ ‖a n‖
    simp only [norm_mul, norm_eAdd, mul_one, le_refl]
  have h_sinc_lower {u : ℝ} (hu : 0 ≤ u) (huπ : u ≤ Real.pi / 2) :
      2 / Real.pi ≤ Real.sinc u := by
    by_cases hu0 : u = 0
    · subst u
      rw [Real.sinc_zero]
      exact (div_le_one Real.pi_pos).mpr Real.two_le_pi
    · rw [Real.sinc_of_ne_zero hu0, le_div_iff₀ (lt_of_le_of_ne hu (Ne.symm hu0))]
      exact Real.mul_le_sin hu huπ
  have h_sinc_square_comparison {h α : ℝ} (hh : 0 < h)
      (hα : α ∈ Icc 0 (1 / (2 * h))) :
      1 ≤ (Real.pi ^ 2 / 4) * Real.sinc (Real.pi * h * α) ^ 2 := by
    have ha0 : 0 ≤ α := hα.1
    have hu : 0 ≤ Real.pi * h * α := by positivity
    have hup : Real.pi * h * α ≤ Real.pi / 2 := by
      have ht := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp hα.2
      nlinarith [Real.pi_pos]
    have hl := h_sinc_lower hu hup
    have hr : 0 ≤ 2 / Real.pi := by positivity
    have hs := pow_le_pow_left₀ hr hl 2
    have he : (Real.pi ^ 2 / 4) * (2 / Real.pi) ^ 2 = 1 := by
      field_simp
      norm_num
    have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.pi ^ 2 / 4 by positivity)
    rw [he] at hc
    exact hc
  have h_msum_eq_indicators (a : ℕ → ℂ) (h x : ℝ) :
      msum a x h = ∑' n : ℕ,
        (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n) x := by
    dsimp only [msum]
    apply tsum_congr
    intro n
    have hw : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔ x ∈ Set.Ico ((n : ℝ) - h) n := by
      simp only [Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Set.Ico ((n : ℝ) - h) n
    · rw [if_pos (hw.mpr hx), Set.indicator_of_mem hx]
    · rw [if_neg (hw.not.mpr hx), Set.indicator_of_notMem hx]
  have h_msum_measurable (a : ℕ → ℂ) (h : ℝ) :
      Measurable (fun x : ℝ => msum a x h) := by
    classical
    have he : (fun x : ℝ => msum a x h) = fun x : ℝ => ∑' n : ℕ,
        (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x := by
      funext x
      exact h_msum_eq_indicators a h x
    rw [he]
    exact Measurable.tsum (fun n => measurable_const.indicator measurableSet_Ico)
  have h_msum_bound (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (h : ℝ) :
      ∀ x : ℝ, ‖msum a x h‖ ≤ ∑' n : ℕ, ‖a n‖ := by
    intro x
    have hs : Summable (fun n : ℕ =>
        ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ha
      split_ifs <;> simp
    calc ‖∑' n : ℕ, (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0)‖
        ≤ ∑' n : ℕ, ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖a n‖ :=
          hs.tsum_le_tsum (fun n => by split_ifs <;> simp [norm_nonneg]) ha
  have h_msum_integrable (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => msum a x h) := by
    classical
    let u : ℕ → ℝ → ℝ := fun n => (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => ‖a n‖)
    let v : ℕ → ℝ → ℂ := fun n => (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n)
    let M : ℝ → ℝ := fun x => ∑' n, u n x
    let A : ℝ := ∑' n, ‖a n‖
    have hu0 (n : ℕ) (x : ℝ) : 0 ≤ u n x := by
      simp only [u, Set.indicator_apply]
      split_ifs <;> positivity
    have hub (n : ℕ) (x : ℝ) : u n x ≤ ‖a n‖ := by
      simp only [u, Set.indicator_apply]
      split_ifs <;> simp
    have hus (x : ℝ) : Summable (fun n => u n x) :=
      Summable.of_nonneg_of_le (fun n => hu0 n x) (fun n => hub n x) ha
    have hum (n : ℕ) : Measurable (u n) := measurable_const.indicator measurableSet_Ico
    have hM : Measurable M := Measurable.tsum hum
    have hM0 (x : ℝ) : 0 ≤ M x := tsum_nonneg (fun n => hu0 n x)
    have hMA (x : ℝ) : M x ≤ A := (hus x).tsum_le_tsum (fun n => hub n x) ha
    have hiM : Integrable M := by
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hM0)]
      have hconv (x : ℝ) : ENNReal.ofReal (M x) = ∑' n, ENNReal.ofReal (u n x) :=
        ENNReal.ofReal_tsum_of_nonneg (fun n => hu0 n x) (hus x)
      simp_rw [hconv]
      rw [lintegral_tsum (fun n => ((hum n).ennreal_ofReal).aemeasurable)]
      have hterm (n : ℕ) : (∫⁻ x : ℝ, ENNReal.ofReal (u n x)) =
          ENNReal.ofReal ‖a n‖ * ENNReal.ofReal h := by
        have he : (fun x => ENNReal.ofReal (u n x)) =
            (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => ENNReal.ofReal ‖a n‖) := by
          funext x
          simp only [u, Set.indicator_apply]
          split_ifs <;> simp_all
        rw [he, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
        congr 2
        ring
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (a n)) ha]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hvnorm (n : ℕ) (x : ℝ) : ‖v n x‖ = u n x := by
      simp only [u, v, Set.indicator_apply]
      split_ifs <;> simp_all
    have hvm (n : ℕ) : Measurable (v n) := measurable_const.indicator measurableSet_Ico
    have hv : Measurable (fun x => ∑' n, v n x) := Measurable.tsum hvm
    have heq (x : ℝ) : msum a x h = ∑' n, v n x := by
      apply tsum_congr
      intro n
      have hw : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔
          x ∈ Set.Ico ((n : ℝ) - h) n := by
        simp only [Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      dsimp only [v]
      by_cases hx : x ∈ Set.Ico ((n : ℝ) - h) n
      · rw [if_pos (hw.mpr hx), Set.indicator_of_mem hx]
      · rw [if_neg (hw.not.mpr hx), Set.indicator_of_notMem hx]
    have hms : Measurable (msum a · h) := by
      convert hv using 1
      funext x
      exact heq x
    have hn (x : ℝ) : ‖msum a x h‖ ≤ M x := by
      rw [heq]
      have hs : Summable (fun n => ‖v n x‖) := by simpa only [hvnorm] using hus x
      simpa only [hvnorm] using norm_tsum_le_tsum_norm hs
    exact hiM.mono' hms.aestronglyMeasurable (Eventually.of_forall hn)
  have h_msum_square_integrable (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2) := by
    have hI := h_msum_integrable a ha h hh
    have hb := h_msum_bound a ha h
    have hA0 : 0 ≤ ∑' n : ℕ, ‖a n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    refine (hI.norm.const_mul (∑' n : ℕ, ‖a n‖)).mono' ?_ ?_
    · exact ((h_msum_measurable a h).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbx := hb x
      have hn0 : 0 ≤ ‖msum a x h‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hbx hn0]
  have h_msum_memLp (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) : MemLp (fun x : ℝ => msum a x h) 2 :=
    (memLp_two_iff_integrable_sq_norm (h_msum_measurable a h).aestronglyMeasurable).mpr
      (h_msum_square_integrable a ha h hh)
  have h_indicator_norm_integral (n : ℕ) (z : ℂ) (h : ℝ) (hh : 0 ≤ h) :
      (∫ x : ℝ, ‖(Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => z) x‖) = h * ‖z‖ := by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ico]
    simp [measureReal_def, Real.volume_Ico, hh, mul_comm]
  have h_msum_fourier (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) (t : ℝ) (ht : t ≠ 0) :
      𝓕 (fun x : ℝ => msum a x h) t =
        ((1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
          (-2 * Real.pi * t * Complex.I)) * fseries a (-t) := by
    classical
    let v : ℕ → ℝ → ℂ := fun n =>
      (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n)
    let E : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I)
    let F : ℕ → ℝ → ℂ := fun n x => E x * v n x
    have hE (x : ℝ) : ‖E x‖ = 1 := by
      simp [E, Complex.norm_exp]
    have hv (n : ℕ) : Integrable (v n) :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 measurableSet_Ico.nullMeasurableSet
        (a n) (Or.inr (by simp)))
    have hFn (n : ℕ) (x : ℝ) : ‖F n x‖ = ‖v n x‖ := by
      simp only [F, norm_mul, hE, one_mul]
    have hF (n : ℕ) : Integrable (F n) := by
      apply (hv n).norm.mono'
      · exact ((by fun_prop : Continuous E).measurable.mul
          (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable
      · exact Eventually.of_forall (fun x => (hFn n x).le)
    have hmass (n : ℕ) : (∫ x : ℝ, ‖F n x‖) = h * ‖a n‖ := by
      simp_rw [hFn]
      exact h_indicator_norm_integral n (a n) h hh.le
    have hsum : Summable (fun n => ∫ x : ℝ, ‖F n x‖) := by
      simp_rw [hmass]
      exact ha.mul_left h
    have hinter : 𝓕 (fun x : ℝ => msum a x h) t =
        ∑' n : ℕ, 𝓕 (v n) t := by
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      change (∫ x : ℝ, E x * msum a x h) = ∑' n : ℕ, ∫ x : ℝ, F n x
      simp_rw [show ∀ x : ℝ, E x * msum a x h =
          E x * (∑' n : ℕ, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n) x) from
          fun x => by rw [h_msum_eq_indicators a h x]]
      simp_rw [← tsum_mul_left]
      exact (integral_tsum_of_summable_integral_norm hF hsum).symm
    have hterm (n : ℕ) : 𝓕 (v n) t =
        ((1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
          (-2 * Real.pi * t * Complex.I)) * (a n * eAdd (-t * n)) := by
      have hc : (-2 * Real.pi * t * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast ht)) Complex.I_ne_zero
      have hfi := h_fourier_interval ((n : ℝ) - h) (n : ℝ)
        (by linarith : (n : ℝ) - h ≤ n) (a n) t
      have hv' : v n = (Set.Ico ((n : ℝ) - h) (n : ℝ)).indicator (fun _ : ℝ => a n) := rfl
      rw [hv', hfi]
      change (∫ x in (n : ℝ) - h..(n : ℝ),
          Complex.exp ((-2 * Real.pi * t * Complex.I) * x)) * a n = _
      rw [integral_exp_mul_complex hc]
      have he : Complex.exp ((-2 * Real.pi * t * Complex.I) * ((n : ℝ) - h)) =
          Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ)) *
            Complex.exp ((-(-2 * Real.pi * t * Complex.I)) * h) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have he' : (-(-2 * Real.pi * t * Complex.I)) * (h : ℂ) =
          ((2 * Real.pi * t * h : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [Complex.ofReal_sub, he, he']
      have hp : Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ)) = eAdd (-t * n) := by
        unfold eAdd
        congr 1
        push_cast
        ring
      simp only [hp]
      ring
    rw [hinter]
    simp_rw [hterm]
    rw [tsum_mul_left]
  have h_msum_parseval (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) :
      Integrable (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2) ∧
      (∫ t : ℝ, ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2) =
        ∫ x : ℝ, ‖msum a x h‖ ^ 2 := by
    have h1 := h_msum_integrable a ha h hh
    have h2 := h_msum_memLp a ha h hh
    have hf := h_fourierIntegral_memLp _ h1 h2
    exact ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf,
      h_integral_norm_sq_fourier _ h1 h2⟩
  have h_kernel_sinc_square (h t : ℝ) (ht : t ≠ 0) :
      ‖(1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
        (-2 * Real.pi * t * Complex.I)‖ ^ 2 = h ^ 2 * Real.sinc (Real.pi * t * h) ^ 2 := by
    rw [h_kernel_norm]
    by_cases hh : h = 0
    · simp [hh]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ht) hh),
      div_pow, sq_abs, mul_pow, sq_abs]
    field_simp
    <;> ring
  have h_moving_plancherel (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h)
      (hi : Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2)) :
      Integrable (fun α : ℝ => Real.sinc (Real.pi * h * α) ^ 2 *
        ‖fseries a α‖ ^ 2) ∧
      (∫ α : ℝ, Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) =
        (∫ x : ℝ, ‖msum a x h‖ ^ 2) / h ^ 2 := by
    obtain ⟨hF, he⟩ := h_msum_parseval a ha h hh
    have heval : (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) (-t)‖ ^ 2 / h ^ 2) =ᵐ[volume]
        (fun t : ℝ => Real.sinc (Real.pi * h * t) ^ 2 * ‖fseries a t‖ ^ 2) := by
      have hn : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with t ht
      rw [h_msum_fourier a ha h hh (-t) (neg_ne_zero.mpr ht), norm_mul, mul_pow,
        h_kernel_sinc_square h (-t) (neg_ne_zero.mpr ht), neg_neg]
      have hs : Real.pi * (-t) * h = -(Real.pi * h * t) := by ring
      rw [hs, Real.sinc_neg]
      field_simp
    refine ⟨(hF.comp_neg.div_const (h ^ 2)).congr heval, ?_⟩
    rw [← integral_congr_ae heval, integral_div]
    have href := integral_neg_eq_self (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2)
    rw [href, he]
  have h_continuous_gallagher (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2) ∧
        (∫ α in (0 : ℝ)..(1 / (2 * h)), ‖fseries a α‖ ^ 2) ≤
          (Real.pi ^ 2 / 4) * ((∫ x : ℝ, ‖msum a x h‖ ^ 2) / h ^ 2) := by
    have hi := h_msum_square_integrable a ha h hh
    refine ⟨hi, ?_⟩
    obtain ⟨hw, he⟩ := h_moving_plancherel a ha h hh hi
    have hc := (h_fseries_continuous a ha).norm.pow 2
    have hsc : Continuous (fun α : ℝ =>
        Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) :=
      ((Real.continuous_sinc.comp (by fun_prop)).pow 2).mul hc
    have hb : (0 : ℝ) ≤ 1 / (2 * h) := by positivity
    have hpt (α : ℝ) (hα : α ∈ Icc 0 (1 / (2 * h))) :
        ‖fseries a α‖ ^ 2 ≤ (Real.pi ^ 2 / 4) *
          (Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) := by
      have hs := mul_le_mul_of_nonneg_right (h_sinc_square_comparison hh hα)
        (sq_nonneg ‖fseries a α‖)
      simpa only [one_mul, mul_assoc] using hs
    have hl := intervalIntegral.integral_mono_on hb
      (hc.intervalIntegrable (μ := volume) _ _)
      ((hsc.const_mul (Real.pi ^ 2 / 4)).intervalIntegrable (μ := volume) _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hl
    have hall := setIntegral_le_integral hw (Eventually.of_forall fun α =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)) (s := Ioc 0 (1 / (2 * h)))
    rw [← intervalIntegral.integral_of_le hb] at hall
    exact hl.trans (by rw [← he]; exact mul_le_mul_of_nonneg_left hall (by positivity))
  have h_coeffs_summable (N : ℕ) (hN : 2 ≤ N) :
      Summable (fun n => ‖coeffs N n‖) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hr : Real.exp (-(1 / (N : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hN0))
    simpa [coeffs, tm, eAdd] using summable_norm_tm (Real.exp_pos _).le hr 0
  have h_fseries_eq (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
      fseries (coeffs N) α =
        PsiGen (Real.exp (-(1 / (N : ℝ)))) α -
          IGen (Real.exp (-(1 / (N : ℝ)))) α := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simpa only [fseries, coeffs, tm] using (psi_sub_I (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hN0))) α).symm
  have h_coefficients_eq_real (N n : ℕ) :
      coeffs N n = ((Real.exp (-(n : ℝ) / N) * cfr n : ℝ) : ℂ) := by
    have he : Real.exp (-(n : ℝ) / N) = Real.exp (-(1 / (N : ℝ))) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hc : cf n = (cfr n : ℂ) := by
      unfold cf cfr
      push_cast
      split_ifs <;> simp
    dsimp only [coeffs]
    rw [hc, he]
    push_cast
    ring
  have h_weighted_prefix_nonpos (N : ℕ) {u : ℝ} (hu : u ≤ 0) :
      weightedPrefix N u = 0 := by
    simp [weightedPrefix, Nat.floor_of_nonpos hu, cfr]
  have h_msum_eq_increment (N : ℕ) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
      msum (coeffs N) x h = (weightedIncrement N x h : ℂ) := by
    classical
    rw [weighted_increment_eq_sum N hh]
    push_cast
    have he (n : ℕ) : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔
        n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
      rw [Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith : 0 ≤ x + h)]
    dsimp only [msum]
    rw [tsum_eq_sum (s := Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) (fun n hn => by
      rw [if_neg (by simpa only [he] using hn)] )]
    apply sum_congr rfl
    intro n hn
    rw [if_pos ((he n).mpr hn), h_coefficients_eq_real]
    push_cast
    rfl
  have h_positive_mass_eq_I2 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
      (∫ x : ℝ in Set.Ioi 0, ‖msum (coeffs N) x h‖ ^ 2) = I2 N h := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ‖msum (coeffs N) x h‖ ^ 2 = weightedIncrement N x h ^ 2
    rw [h_msum_eq_increment N hx.le hh, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h_msum_eq_prefix_nonpos (N : ℕ) {x h : ℝ} (hx : x ≤ 0) :
      msum (coeffs N) x h = (weightedPrefix N (x + h) : ℂ) := by
    classical
    dsimp only [msum]
    unfold weightedPrefix
    push_cast
    rw [tsum_eq_sum (s := Finset.Icc 0 ⌊x + h⌋₊) (fun n hn => by
      by_cases hn0 : n = 0
      · subst n
        simp [coeffs, cf]
      · have hu : ¬(n : ℝ) ≤ x + h := by
          intro hu
          apply hn
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff' hn0).mpr hu⟩
        exact if_neg (fun hw => hu hw.2))]
    apply sum_congr rfl
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [coeffs, cf, cfr]
    · have hlo : x < (n : ℝ) :=
        lt_of_le_of_lt hx (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      have hup : (n : ℝ) ≤ x + h := (Nat.le_floor_iff' hn0).mp (Finset.mem_Icc.mp hn).2
      rw [if_pos ⟨hlo, hup⟩, h_coefficients_eq_real]
      push_cast
      rfl
  have h_negative_mass_eq_I1 (N : ℕ) (hN : 2 ≤ N) (h : ℝ)
      (hh : 1 ≤ h) (hhN : h ≤ N) :
      (∫ x : ℝ in Set.Iic 0, ‖msum (coeffs N) x h‖ ^ 2) = I1 N h := by
    have hs : Set.Icc (-h) 0 ⊆ Set.Iic (0 : ℝ) := fun _ hx => hx.2
    have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x : ℝ => ‖msum (coeffs N) x h‖ ^ 2) measurableSet_Iic hs (by
        intro x hx
        have hx0 : x ≤ 0 := hx.1
        have hxu : x + h ≤ 0 := by
          have hxnot := hx.2
          simp only [Set.mem_Icc, not_and_or, not_le] at hxnot
          rcases hxnot with hxlo | hxhi <;> linarith
        change ‖msum (coeffs N) x h‖ ^ 2 = 0
        rw [h_msum_eq_prefix_nonpos N hx0, h_weighted_prefix_nonpos N hxu]
        simp)
    calc (∫ x : ℝ in Set.Iic 0, ‖msum (coeffs N) x h‖ ^ 2)
        = ∫ x : ℝ in Set.Icc (-h) 0, ‖msum (coeffs N) x h‖ ^ 2 := he
      _ = ∫ x : ℝ in Set.Icc (-h) 0, weightedPrefix N (x + h) ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change ‖msum (coeffs N) x h‖ ^ 2 = weightedPrefix N (x + h) ^ 2
        rw [h_msum_eq_prefix_nonpos N hx.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = ∫ x in (-h)..(0 : ℝ), weightedPrefix N (x + h) ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith : -h ≤ 0)]
      _ = I1 N h := by
        have hc := intervalIntegral.integral_comp_add_right
          (f := fun t : ℝ => weightedPrefix N t ^ 2) (a := -h) (b := 0) h
        simpa only [neg_add_cancel, zero_add, I1] using hc
  have h_moving_mass_split (N : ℕ) (hN : 2 ≤ N) (h : ℝ)
      (hh : 1 ≤ h) (hhN : h ≤ N) :
      (∫ x : ℝ, ‖msum (coeffs N) x h‖ ^ 2) = I1 N h + I2 N h := by
    have hi := h_msum_square_integrable (coeffs N) (h_coeffs_summable N hN) h (by linarith)
    have hs := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hi
    rw [Set.compl_Iic, h_negative_mass_eq_I1 N hN h hh hhN,
      h_positive_mass_eq_I2 N (by linarith)] at hs
    exact hs.symm
  apply GallagherReduction124.gallagher_of_fourier
  refine ⟨Real.pi ^ 2 / 4, by positivity, ?_⟩
  intro N hN h hh hhN
  have hb := (h_continuous_gallagher (coeffs N) (h_coeffs_summable N hN) h (by linarith)).2
  rw [h_moving_mass_split N hN h hh hhN] at hb
  have hfun : fseries (coeffs N) =
      fun α => PsiGen (Real.exp (-(1 / (N : ℝ)))) α -
        IGen (Real.exp (-(1 / (N : ℝ)))) α := by
    funext α
    exact h_fseries_eq N hN α
  rw [hfun] at hb
  simpa only [GSInputs.W] using hb

/-- LEAF. P0051 page 20, last line of the proof of Theorem 6.
Insert eqs. 83 and 85 in Theorem 2 and sum the geometric tails and Fourier layers.
The existing BHMSTheorem6E records the norm consequence of the majorant bound. -/
theorem error_from_variances (hG : GrosswaldPsiTheta) (hJ : GSFullVariance)
    (hW : GSGallagherVarianceBound) : GSCor2.BHMSTheorem6E := by
  exact error_of_variance_inputs hG hJ hW

/-- Corollary 2 eq. 34, page 6, assembled from its leaves with no sorry here.
CONDITIONAL ON the cited analytic leaves. This is not an unconditional proof. -/
theorem gs_corollary2_assembled : 1 / 2 ≤ Theta → Theta < 3 / 4 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → ‖((∑ n ∈ range (N + 1), G n : ℝ) : ℂ) - (N : ℂ) ^ 2 / 2
      + 2 * zeroSum (fun ρ => if 1 / 2 ≤ ρ.re then (N : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) else 0)‖
      ≤ ε * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  exact GSCor2.gs_corollary2_of_bhms
    (error_from_variances grosswald_82 (full_variance_85 grosswald_82 bhms_84) gallagher_19)

example : type_of% gs_corollary2 := gs_corollary2_assembled

end LeanLab.GoldbachAverage.Decomp82
