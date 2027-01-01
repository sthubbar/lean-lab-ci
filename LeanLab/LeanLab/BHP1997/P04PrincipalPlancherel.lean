/-
P0069 page 44. The logarithmic Fourier proof of the principal Perron window bound.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ExceptionalSet.WindowParseval264
import LeanLab.BHP1997.Fable1129M1CutCore

namespace LeanLab.BHP1997.DecompC165d
open Complex MeasureTheory FourierTransform RealInnerProductSpace
open scoped SchwartzMap ContDiff ENNReal

/-- P0069 page 44, the Fourier transform of the logarithmic window in the
proof of Lemma 29. Its value is the polynomial on the half line times the Perron kernel. -/
theorem p04_518_window_fourier_task976 {ι : Type*} (J : Finset ι)
    (l : ι → ℝ) (c : ι → ℂ) {h : ℝ} (hh : 0 ≤ h) :
    let f := fun u : ℝ => ∑ m ∈ J,
      (Set.Icc (l m - h) (l m)).indicator (fun x : ℝ => c m * exp (-((x : ℂ) / 2))) u
    Integrable f ∧ MemLp f 2 ∧ ∀ t : ℝ,
      let s : ℂ := 1 / 2 + ((2 * Real.pi * t : ℝ) : ℂ) * I
      FourierTransform.fourier f t = ((exp (s * h) - 1) / s) *
        ∑ m ∈ J, c m * exp (-s * l m) := by
  let F := fun m : ι => (Set.Icc (l m - h) (l m)).indicator
    (fun x : ℝ => c m * exp (-((x : ℂ) / 2)))
  let f := fun u : ℝ => ∑ m ∈ J, F m u
  have hFcont (m : ι) : Continuous (fun x : ℝ => c m * exp (-((x : ℂ) / 2))) := by fun_prop
  have hFi (m : ι) : Integrable (F m) :=
    ((hFcont m).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hF2 (m : ι) : MemLp (F m) 2 := by
    apply (memLp_two_iff_integrable_sq_norm
      ((hFcont m).aestronglyMeasurable.indicator measurableSet_Icc)).2
    have he : (fun u => ‖F m u‖ ^ 2) =
        (Set.Icc (l m - h) (l m)).indicator
          (fun u : ℝ => ‖c m * exp (-((u : ℂ) / 2))‖ ^ 2) := by
      funext u
      by_cases hu : u ∈ Set.Icc (l m - h) (l m) <;> simp [F, hu]
    change Integrable (fun u => ‖F m u‖ ^ 2)
    rw [he]
    exact (((hFcont m).norm.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ⟨integrable_finsetSum J (fun m _ => hFi m), memLp_finsetSum J (fun m _ => hF2 m), ?_⟩
  intro t
  let s : ℂ := 1 / 2 + ((2 * Real.pi * t : ℝ) : ℂ) * I
  have hs : s ≠ 0 := by
    intro he
    have hr := congrArg re he
    simp [s] at hr
  have hsum : FourierTransform.fourier f t =
      ∑ m ∈ J, FourierTransform.fourier (F m) t := by
    rw [Real.fourier_eq]
    simp only [f, Finset.smul_sum]
    rw [integral_finsetSum]
    · rfl
    · intro m _
      exact (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
        (L := innerₗ ℝ) (by fun_prop) t).2 (hFi m)
  change FourierTransform.fourier f t = _
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have he : (fun u : ℝ => exp (↑(-2 * Real.pi * u * t) * I) * F m u) =
      (Set.Icc (l m - h) (l m)).indicator (fun u : ℝ => exp (-s * u) * c m) := by
    funext u
    by_cases hu : u ∈ Set.Icc (l m - h) (l m)
    · simp only [F, Set.indicator_of_mem hu]
      rw [mul_comm (c m), ← mul_assoc, ← exp_add]
      congr 2
      dsimp [s]
      push_cast
      ring
    · simp only [F, Set.indicator_of_notMem hu, mul_zero]
  rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_mul_const,
    integral_exp_mul_complex (neg_ne_zero.mpr hs)]
  have hz : exp (-s * ((l m - h : ℝ) : ℂ)) = exp (-s * l m) * exp (s * h) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [hz]
  change (exp (-s * l m) - exp (-s * l m) * exp (s * h)) / -s * c m =
    ((exp (s * h) - 1) / s) * (c m * exp (-s * l m))
  field_simp
  ring

/-- The inverse Fourier integral represents the inverse of the L2 Fourier isometry
for a function that is integrable and square integrable. -/
private theorem p04_518_inverseFourier_ae_task976 (g : ℝ → ℂ) (h₁ : Integrable g) (h₂ : MemLp g 2) :
    𝓕⁻ g =ᵐ[volume] (𝓕⁻ (h₂.toLp g) : Lp (α := ℝ) ℂ 2 volume) := by
  have hcont : Continuous (𝓕⁻ g) := by
    rw [show (𝓕⁻ g) = (fun x => 𝓕 g (-x)) from funext (Real.fourierInv_eq_fourier_neg g)]
    exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁).comp continuous_neg
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕⁻ (h₂.toLp g))).locallyIntegrable (by norm_num))
  intro φ hφ hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hc.comp_left rfl
  have hφ' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := by fun_prop
  let ψ := hc'.toSchwartzMap hφ'
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar (L := -(innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
    (by fun_prop) ψ.integrable h₁
  have hflip : (-(innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)).flip = -innerₗ ℝ := by
    ext
    simp
  rw [hflip] at hswap
  have hd := congrArg (fun d : 𝓢'(ℝ, ℂ) => d ψ)
    (Lp.fourierInv_toTemperedDistribution_eq (h₂.toLp g))
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hd
  change ∫ x : ℝ, ψ x * 𝓕⁻ g x = ∫ x : ℝ, ψ x * (𝓕⁻ (h₂.toLp g) : Lp (α := ℝ) ℂ 2 volume) x
  calc
    _ = ∫ x : ℝ, (𝓕⁻ ψ) x * g x := by
      simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
        VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg,
        innerₗ_apply_apply, smul_eq_mul] using hswap.symm
    _ = ∫ x : ℝ, (𝓕⁻ ψ) x * (h₂.toLp g) x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by simpa only [smul_eq_mul] using hd

/-- P0069 page 44, proof of Lemma 29. Removing the inverse Fourier integral
of a frequency band leaves exactly the L2 energy outside that band. -/
theorem p04_518_fourier_cut_energy_task976 (f : ℝ → ℂ) (hf₁ : Integrable f) (hf₂ : MemLp f 2)
    (a b : ℝ) :
    let G := (Set.Icc a b).indicator (𝓕 f)
    Integrable (fun u => ‖f u - 𝓕⁻ G u‖ ^ 2) ∧
      (∫ u, ‖f u - 𝓕⁻ G u‖ ^ 2) = ∫ t in (Set.Icc a b)ᶜ, ‖𝓕 f t‖ ^ 2 := by
  let G := (Set.Icc a b).indicator (𝓕 f)
  have hFc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf₁
  have hG₁ : Integrable G := hFc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hF₂ : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 (hf₂.toLp f))).ae_eq
    (LeanLab.ExceptionalSet.WindowParseval264.fourierIntegral_ae_eq f hf₁ hf₂).symm
  have hG₂ : MemLp G 2 := hF₂.indicator (measurableSet_Icc (a := a) (b := b)).nullMeasurableSet
  let U : Lp (α := ℝ) ℂ 2 volume := hf₂.toLp f - 𝓕⁻ (hG₂.toLp G)
  have hU : (fun u => f u - 𝓕⁻ G u) =ᵐ[volume] U := by
    filter_upwards [hf₂.coeFn_toLp, p04_518_inverseFourier_ae_task976 G hG₁ hG₂,
      Lp.coeFn_sub (hf₂.toLp f) (𝓕⁻ (hG₂.toLp G))] with u hf hg hu
    change f u - 𝓕⁻ G u = (hf₂.toLp f - 𝓕⁻ (hG₂.toLp G) : Lp (α := ℝ) ℂ 2 volume) u
    rw [hu]
    change f u - 𝓕⁻ G u = hf₂.toLp f u - (𝓕⁻ (hG₂.toLp G) : Lp (α := ℝ) ℂ 2 volume) u
    rw [hf, hg]
  have hUF : (fun t => 𝓕 f t - G t) =ᵐ[volume] (𝓕 U : Lp (α := ℝ) ℂ 2 volume) := by
    have he : (𝓕 U : Lp (α := ℝ) ℂ 2 volume) = 𝓕 (hf₂.toLp f) - hG₂.toLp G := by
      change (Lp.fourierTransformₗᵢ ℝ ℂ) (hf₂.toLp f - _) = _
      rw [map_sub]
      congr 1
      change 𝓕 (𝓕⁻ (hG₂.toLp G)) = hG₂.toLp G
      exact fourier_fourierInv_eq _
    rw [he]
    filter_upwards [LeanLab.ExceptionalSet.WindowParseval264.fourierIntegral_ae_eq f hf₁ hf₂,
      hG₂.coeFn_toLp, Lp.coeFn_sub (𝓕 (hf₂.toLp f)) (hG₂.toLp G)] with t hf hg ht
    rw [hf, ← hg, ht]
    rfl
  refine ⟨(memLp_two_iff_integrable_sq_norm
    ((Lp.memLp U).ae_eq hU.symm).aestronglyMeasurable).mp ((Lp.memLp U).ae_eq hU.symm), ?_⟩
  calc
    _ = ∫ u, ‖U u‖ ^ 2 := integral_congr_ae (hU.mono (fun _ hu => congrArg (fun z : ℂ => ‖z‖ ^ 2) hu))
    _ = ‖U‖ ^ 2 := LeanLab.ExceptionalSet.WindowParseval264.integral_norm_sq_coe _
    _ = ‖𝓕 U‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ t, ‖(𝓕 U : Lp (α := ℝ) ℂ 2 volume) t‖ ^ 2 :=
      (LeanLab.ExceptionalSet.WindowParseval264.integral_norm_sq_coe _).symm
    _ = ∫ t, ‖𝓕 f t - G t‖ ^ 2 := integral_congr_ae (hUF.symm.mono (fun _ ht => congrArg (fun z : ℂ => ‖z‖ ^ 2) ht))
    _ = _ := by
      rw [← integral_indicator measurableSet_Icc.compl]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Set.Icc a b <;> simp [G, ht]

/-- P0069 page 44, the logarithmic change of variable in the mean square of
a Perron window. The weight from the change of variable is at most nine Y squared. -/
theorem p04_518_log_window_energy_task976 (E : ℝ → ℂ) (hE : Integrable (fun u => ‖E u‖ ^ 2))
    {Y : ℝ} (hY : 0 < Y) :
    (∫ y in (Y / 2)..(3 * Y), ‖exp (((Real.log y / 2 : ℝ) : ℂ)) * E (Real.log y)‖ ^ 2) ≤
      (3 * Y) ^ 2 * ∫ u, ‖E u‖ ^ 2 := by
  let a := Real.log (Y / 2)
  let b := Real.log (3 * Y)
  have ha : Real.exp a = Y / 2 := Real.exp_log (by positivity)
  have hb : Real.exp b = 3 * Y := Real.exp_log (by positivity)
  have hab : a ≤ b := Real.log_le_log (by positivity) (by linarith)
  have hChange :
      (∫ y in (Y / 2)..(3 * Y), ‖exp (((Real.log y / 2 : ℝ) : ℂ)) * E (Real.log y)‖ ^ 2) =
      ∫ u in Set.Ioc a b, Real.exp u ^ 2 * ‖E u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← ha, ← hb, ← Real.image_exp_Ioc,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
        (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioc (fun u _ => ?_)
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp, norm_mul, mul_pow, Complex.norm_exp,
      Complex.ofReal_re, pow_two (Real.exp (u / 2)), ← Real.exp_add,
      show u / 2 + u / 2 = u by ring]
    simp only [smul_eq_mul]
    ring
  rw [hChange, ← MeasureTheory.integral_const_mul]
  have hDom : IntegrableOn (fun u => (3 * Y) ^ 2 * ‖E u‖ ^ 2) (Set.Ioc a b) :=
    (hE.const_mul _).integrableOn
  have hLe (u : ℝ) (hu : u ∈ Set.Ioc a b) : Real.exp u ^ 2 * ‖E u‖ ^ 2 ≤
      (3 * Y) ^ 2 * ‖E u‖ ^ 2 := by
    have hu' := Real.exp_le_exp.mpr hu.2
    rw [hb] at hu'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hu' 2) (sq_nonneg _)
  have hInt : IntegrableOn (fun u => Real.exp u ^ 2 * ‖E u‖ ^ 2) (Set.Ioc a b) := by
    refine hDom.mono' ((Real.continuous_exp.pow 2).aestronglyMeasurable.mul
        hE.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (by positivity)]
    exact hLe u hu
  exact (setIntegral_mono_on hInt hDom measurableSet_Ioc hLe).trans
    (setIntegral_le_integral (hE.const_mul _) (Filter.Eventually.of_forall fun _ => by positivity))

set_option maxHeartbeats 1600000 in
/-- P0069 page 44, the principal transfer from a finite logarithmic window
to the frequency energy above the Perron cutoff. -/
theorem p04_518_perron_window_energy_task976 (J : Finset ℕ) (c : ℕ → ℂ)
    (hm : ∀ m ∈ J, 0 < m) {Y z T : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hT : 0 ≤ T) :
    let G := fun s : ℂ => ∑ m ∈ J, c m / (m : ℂ) ^ s
    let P := fun t : ℝ =>
      let s : ℂ := 1 / 2 + (t : ℂ) * I
      G s * ((exp (s * (Real.log (1 + z) : ℝ)) - 1) / s)
    let W := fun y : ℝ =>
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        let s : ℂ := 1 / 2 + (t : ℂ) * I
        G s * ((((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s)) / s
    Integrable (fun t => ‖P t‖ ^ 2) ∧
      (∫ y in (Y / 2)..(3 * Y),
        ‖(∑ m ∈ J.filter (fun (m : ℕ) => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) - W y‖ ^ 2) ≤
        (9 * Y ^ 2 / (2 * Real.pi)) * ∫ t in (Set.Icc (-T) T)ᶜ, ‖P t‖ ^ 2 := by
  let h := Real.log (1 + z)
  let B := 2 * Real.pi
  let S := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I
  let G := fun s : ℂ => ∑ m ∈ J, c m / (m : ℂ) ^ s
  let P := fun t : ℝ => G (S t) * ((exp (S t * (h : ℂ)) - 1) / S t)
  let W := fun y : ℝ => (B : ℂ)⁻¹ * ∫ t in (-T)..T,
    G (S t) * (((y + y * z : ℝ) : ℂ) ^ S t - (y : ℂ) ^ S t) / S t
  let f := fun u : ℝ => ∑ m ∈ J,
    (Set.Icc (Real.log (m : ℝ) - h) (Real.log (m : ℝ))).indicator
      (fun x : ℝ => c m * exp (-((x : ℂ) / 2))) u
  let g := (Set.Icc (-T / B) (T / B)).indicator (𝓕 f)
  let E := fun u => f u - 𝓕⁻ g u
  have hB : 0 < B := by dsimp [B]; positivity
  have h1z : 0 < 1 + z := by linarith
  have hh : 0 ≤ h := Real.log_nonneg (by linarith)
  have hT' : -T / B ≤ T / B := div_le_div_of_nonneg_right (by linarith) hB.le
  obtain ⟨hf₁, hf₂, hfHat⟩ := p04_518_window_fourier_task976 J (fun m => Real.log (m : ℝ)) c hh
  have hCpow {r : ℝ} (hr : 0 < r) (s : ℂ) :
      (r : ℂ) ^ s = exp (s * (Real.log r : ℂ)) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hr.ne'), ofReal_log hr.le, mul_comm]
  have hFT (t : ℝ) : 𝓕 f t = P (B * t) := by
    rw [hfHat]
    dsimp only [P, S]
    rw [mul_comm]
    congr 1
    unfold G
    refine Finset.sum_congr rfl (fun m hm' => ?_)
    rw [← ofReal_natCast, hCpow (by exact_mod_cast hm m hm')]
    change c m * exp (-S (B * t) * (Real.log (m : ℝ) : ℂ)) =
      c m * (exp (S (B * t) * (Real.log (m : ℝ) : ℂ)))⁻¹
    rw [← exp_neg, neg_mul]
  have hPi : Integrable (fun t => ‖P t‖ ^ 2) := by
    have hFLp : MemLp (𝓕 f) 2 := (Lp.memLp (𝓕 (hf₂.toLp f))).ae_eq
      (LeanLab.ExceptionalSet.WindowParseval264.fourierIntegral_ae_eq f hf₁ hf₂).symm
    have hfSq := (memLp_two_iff_integrable_sq_norm hFLp.aestronglyMeasurable).mp hFLp
    have hgSq := hfSq.comp_mul_left' (inv_ne_zero hB.ne')
    refine hgSq.congr (Filter.Eventually.of_forall fun t => ?_)
    change ‖𝓕 f (B⁻¹ * t)‖ ^ 2 = ‖P t‖ ^ 2
    rw [hFT, mul_inv_cancel_left₀ hB.ne']
  have hE := p04_518_fourier_cut_energy_task976 f hf₁ hf₂ (-T / B) (T / B)
  have hESq : Integrable (fun u => ‖E u‖ ^ 2) := hE.1
  have hOutside : ∫ u, ‖E u‖ ^ 2 =
      B⁻¹ * ∫ t in (Set.Icc (-T) T)ᶜ, ‖P t‖ ^ 2 := by
    rw [hE.2, ← integral_indicator measurableSet_Icc.compl, ← integral_indicator measurableSet_Icc.compl]
    have he : (fun t => (Set.Icc (-T / B) (T / B))ᶜ.indicator (fun t => ‖𝓕 f t‖ ^ 2) t) =
        (fun t => (Set.Icc (-T) T)ᶜ.indicator (fun t => ‖P t‖ ^ 2) (B * t)) := by
      funext t
      have ht : t ∈ Set.Icc (-T / B) (T / B) ↔ B * t ∈ Set.Icc (-T) T := by
        simp only [Set.mem_Icc, div_le_iff₀ hB, le_div_iff₀ hB, mul_comm t]
      by_cases h' : t ∈ Set.Icc (-T / B) (T / B)
      · simp [h', ht.mp h']
      · have h'' : B * t ∉ Set.Icc (-T) T := fun H => h' (ht.mpr H)
        simp [h', h'', hFT]
    rw [he, Measure.integral_comp_mul_left, abs_of_nonneg (inv_nonneg.mpr hB.le), smul_eq_mul]
  have hWin (y : ℝ) (hy : 0 < y) :
      (∑ m ∈ J.filter (fun (m : ℕ) => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) =
        exp (((Real.log y / 2 : ℝ) : ℂ)) * f (Real.log y) := by
    rw [Finset.sum_filter]
    change _ = _ * ∑ m ∈ J, _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm' => ?_)
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm m hm'
    have hyz : y + y * z = y * (1 + z) := by ring
    have he : Real.log y ∈ Set.Icc (Real.log (m : ℝ) - h) (Real.log (m : ℝ)) ↔
        y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z := by
      simp only [Set.mem_Icc, sub_le_iff_le_add, ← Real.log_mul hy.ne' h1z.ne',
        Real.log_le_log_iff hm0 (mul_pos hy h1z), Real.log_le_log_iff hy hm0, hyz, h, and_comm]
    by_cases hp : y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z
    · rw [ite_eq_left hp, Set.indicator_of_mem (he.mpr hp), mul_comm (c m), ← mul_assoc, ← exp_add]
      simp
    · rw [ite_eq_right hp, Set.indicator_of_notMem (he.not.mpr hp), mul_zero]
  have hInverse (u : ℝ) : 𝓕⁻ g u =
      (B : ℂ)⁻¹ * ∫ t in (-T)..T, P t * exp ((t : ℂ) * (u : ℂ) * I) := by
    rw [Real.fourierInv_eq']
    simp only [smul_eq_mul]
    have he : (fun t => exp (↑(2 * Real.pi * inner ℝ t u) * I) * g t) =
        (Set.Icc (-T / B) (T / B)).indicator
          (fun t => P (B * t) * exp (((B * t : ℝ) : ℂ) * (u : ℂ) * I)) := by
      funext t
      by_cases ht : t ∈ Set.Icc (-T / B) (T / B)
      · simp only [g, Set.indicator_of_mem ht, hFT, Real.inner_apply]
        rw [mul_comm]
        congr 2
        dsimp [B]
        push_cast
        ring
      · simp only [g, Set.indicator_of_notMem ht, mul_zero]
    rw [he, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hT']
    rw [intervalIntegral.integral_comp_mul_left (f := fun t : ℝ =>
      P t * exp ((t : ℂ) * (u : ℂ) * I)) hB.ne']
    rw [mul_div_cancel₀ _ hB.ne', mul_div_cancel₀ _ hB.ne']
    simp
  have hW (y : ℝ) (hy : 0 < y) : W y = exp (((Real.log y / 2 : ℝ) : ℂ)) * 𝓕⁻ g (Real.log y) := by
    rw [hInverse]
    change (B : ℂ)⁻¹ * (∫ t in (-T)..T,
      G (S t) * (((y + y * z : ℝ) : ℂ) ^ S t - (y : ℂ) ^ S t) / S t) = _
    rw [mul_left_comm]
    refine congrArg ((B : ℂ)⁻¹ * ·) ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hmul : y + y * z = y * (1 + z) := by ring
    have he : (y : ℂ) ^ S t =
        exp (((Real.log y / 2 : ℝ) : ℂ)) * exp ((t : ℂ) * (Real.log y : ℂ) * I) := by
      rw [hCpow hy, ← exp_add]
      congr 1
      dsimp [S]
      push_cast
      ring
    rw [hCpow (by rw [hmul]; positivity), hmul, Real.log_mul hy.ne' h1z.ne', ofReal_add,
      mul_add, exp_add, ← hCpow hy, he]
    dsimp only [P]
    ring
  refine ⟨hPi, ?_⟩
  change (∫ y in (Y / 2)..(3 * Y), ‖(∑ m ∈ J.filter
    (fun (m : ℕ) => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) - W y‖ ^ 2) ≤ _
  have hIntegral : (∫ y in (Y / 2)..(3 * Y), ‖(∑ m ∈ J.filter
    (fun (m : ℕ) => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) - W y‖ ^ 2) =
      ∫ y in (Y / 2)..(3 * Y), ‖exp (((Real.log y / 2 : ℝ) : ℂ)) * E (Real.log y)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    dsimp only
    rw [hWin y hy0, hW y hy0, ← mul_sub]
  rw [hIntegral]
  refine (p04_518_log_window_energy_task976 E hESq hY).trans_eq ?_
  rw [hOutside]
  change (3 * Y) ^ 2 * (B⁻¹ * _) = 9 * Y ^ 2 / B * _
  ring

private theorem p04_518_sin_sq_decay_task976 (x : ℝ) :
    Real.sin x ^ 2 * (1 + x ^ 2 / 4) ≤ x ^ 2 := by
  wlog hx : 0 ≤ x
  · have h := this (-x) (by linarith)
    simpa only [Real.sin_neg, neg_sq] using h
  by_cases hcut : x ≤ 7 / 6
  · have hder (u : ℝ) : HasDerivAt (fun u => u - u ^ 3 / 7 - Real.sin u)
        (1 - 3 * u ^ 2 / 7 - Real.cos u) u := by
      convert (((hasDerivAt_id u).sub (((hasDerivAt_id u).pow 3).div_const 7)).sub
        (Real.hasDerivAt_sin u)) using 1
      · rfl
      · norm_num [id]
    have hmono : MonotoneOn (fun u => u - u ^ 3 / 7 - Real.sin u) (Set.Icc 0 (7 / 6)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop)
        (fun u _ => (hder u).differentiableAt.differentiableWithinAt) ?_
      intro u hu
      rw [(hder u).deriv]
      have hu' := interior_subset (s := Set.Icc (0 : ℝ) (7 / 6)) hu
      have hu0 := hu'.1
      have hu2 : u ^ 2 ≤ 49 / 36 := by
        have h := pow_le_pow_left₀ hu0 hu'.2 2
        norm_num at h
        exact h
      have hlower : (7 / 15 : ℝ) * u ≤ Real.sin (u / 2) := by
        have h := Real.sin_ge_sub_cube (show 0 ≤ u / 2 by linarith)
        nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu2)]
      have hsq := pow_le_pow_left₀ (show 0 ≤ (7 / 15 : ℝ) * u by positivity) hlower 2
      have he : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
        have h := Real.cos_two_mul' (u / 2)
        rw [show 2 * (u / 2) = u by ring] at h
        linarith [Real.sin_sq_add_cos_sq (u / 2)]
      rw [he]
      nlinarith [sq_nonneg u]
    have hsin : Real.sin x ≤ x - x ^ 3 / 7 := by
      have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 (7 / 6) by norm_num)
        ⟨hx, hcut⟩ hx
      simp only [Real.sin_zero, zero_pow (by decide : 3 ≠ 0), zero_div, sub_zero] at h
      linarith
    have hsp : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx
      (hcut.trans (by linarith [Real.pi_gt_three]))
    have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp hsin 2)
      (show 0 ≤ 1 + x ^ 2 / 4 by positivity)
    have hx2 : x ^ 2 ≤ 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hcut)]
    refine hmul.trans ?_
    have hpoly : (x - x ^ 3 / 7) ^ 2 * (1 + x ^ 2 / 4) - x ^ 2 =
        -(x ^ 4 / 28) - x ^ 6 * (10 - x ^ 2) / 196 := by ring
    rw [← sub_nonpos, hpoly]
    have hx6 : 0 ≤ x ^ 6 := by positivity
    have hx4 : 0 ≤ x ^ 4 := by positivity
    nlinarith [mul_nonneg hx6 (show 0 ≤ 10 - x ^ 2 by linarith)]
  · have hx2 : 49 / 36 ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (7 / 6 : ℝ)) (le_of_not_ge hcut) 2
      norm_num at h
      exact h
    exact (mul_le_mul_of_nonneg_right (Real.sin_sq_le_one x) (by positivity)).trans (by linarith)

set_option maxHeartbeats 1500000 in
/-- P0069 page 44, the scalar Perron kernel with the factor six in the window range.
The separate inverse square bound holds away from zero. -/
theorem p04_518_perron_kernel_bounds_task976 (t z T : ℝ) (hz : 0 ≤ z)
    (hT : 1 ≤ T) (hzT : z ≤ 6 / T) :
    let s : ℂ := 1 / 2 + (t : ℂ) * I
    let K := ‖exp (s * (Real.log (1 + z) : ℝ)) - 1‖ ^ 2 / ‖s‖ ^ 2
    K ≤ 36 / (T ^ 2 + t ^ 2) ∧ (t ≠ 0 → K ≤ 16 / t ^ 2) := by
  have hTpos : 0 < T := by linarith
  have hTz : z * T ≤ 6 := (le_div_iff₀ hTpos).mp hzT
  have hz6 : z ≤ 6 := (le_mul_of_one_le_right hz hT).trans hTz
  let a := Real.log (1 + z)
  let b := Real.sqrt (1 + z)
  let s : ℂ := 1 / 2 + (t : ℂ) * I
  let n := ‖exp (s * (a : ℂ)) - 1‖ ^ 2
  let d := 1 / 4 + t ^ 2
  have ha : 0 ≤ a := Real.log_nonneg (by linarith)
  have hb2 : b ^ 2 = 1 + z := Real.sq_sqrt (by linarith)
  have hb1 : 1 ≤ b := by dsimp [b]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hb3 : b ≤ 3 := by
    dsimp [b]
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hb : 0 < b := by linarith
  have hD : 0 < d := by dsimp [d]; positivity
  have hExp : Real.exp (a / 2) = b := by
    rw [show a / 2 = Real.log (1 + z) * (1 / 2) by dsimp [a]; ring,
      ← Real.rpow_def_of_pos (show 0 < 1 + z by linarith), ← Real.sqrt_eq_rpow]
  have hN : n = (b - 1) ^ 2 + 4 * b * Real.sin (t * a / 2) ^ 2 := by
    have he : s * (a : ℂ) = ((a / 2 : ℝ) : ℂ) + (((t * a : ℝ) : ℂ) * I) := by
      dsimp [s]; push_cast; ring
    dsimp only [n]
    rw [he, Complex.exp_add, ← Complex.ofReal_exp, hExp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im, ofReal_re, ofReal_im, mul_re, mul_im,
      add_re, add_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero, I_re, I_im, mul_one]
    have hcos := Real.cos_two_mul' (t * a / 2)
    rw [show 2 * (t * a / 2) = t * a by ring] at hcos
    have ht := Real.sin_sq_add_cos_sq (t * a)
    have ht' := Real.sin_sq_add_cos_sq (t * a / 2)
    nlinarith [congrArg (b * ·) hcos, congrArg (b * ·) ht',
      congrArg (b ^ 2 * ·) ht]
  have hDen : ‖s‖ ^ 2 = d := by
    rw [Complex.sq_norm, normSq_apply]
    norm_num [s, d, mul_re, mul_im, pow_two]
  have hUpper : n ≤ (b + 1) ^ 2 := by
    rw [hN]
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr (Real.sin_sq_le_one (t * a / 2)))]
  have hSinh := Real.self_le_sinh_iff.mpr (show 0 ≤ a / 2 by positivity)
  rw [Real.sinh_eq, hExp, Real.exp_neg, hExp] at hSinh
  have hab : b * a ≤ z := by
    have hh := mul_le_mul_of_nonneg_left hSinh hb.le
    have he : b * ((b - b⁻¹) / 2) = z / 2 := by
      field_simp
      nlinarith
    rw [he] at hh
    linarith
  have hDiag : b * (b - 1) ^ 2 ≤ z ^ 2 / 4 := by
    have he : z = (b - 1) * (b + 1) := by nlinarith
    rw [he, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (b - 1)) (sq_nonneg (b - 1))]
  change n / ‖s‖ ^ 2 ≤ _ ∧ (t ≠ 0 → n / ‖s‖ ^ 2 ≤ _)
  rw [hDen]
  constructor
  · apply (div_le_div_iff₀ hD (by positivity : 0 < T ^ 2 + t ^ 2)).mpr
    by_cases hsmall : z ≤ 1 / 2
    · have haLower := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + z by linarith)
      change 1 - (1 + z)⁻¹ ≤ a at haLower
      have hZa : z ≤ (3 / 2) * a := by
        have he : 1 - (1 + z)⁻¹ = z / (1 + z) := by
          field_simp
          ring
        rw [he] at haLower
        have hz' := (div_le_iff₀ (show 0 < 1 + z by linarith)).mp haLower
        nlinarith [mul_nonneg ha (show 0 ≤ 1 / 2 - z by linarith)]
      let U := 1 + z ^ 2 * t ^ 2 / 36
      have hU : 0 ≤ U := by dsimp [U]; positivity
      have hS (u : ℝ) := p04_518_sin_sq_decay_task976 u
      have hTime : U ≤ 1 + (t * a / 2) ^ 2 / 4 := by
        have hza := pow_le_pow_left₀ hz hZa 2
        dsimp [U]
        nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hza)]
      have hSin : Real.sin (t * a / 2) ^ 2 * U ≤ (t * a / 2) ^ 2 :=
        (mul_le_mul_of_nonneg_left hTime (sq_nonneg _)).trans (hS _)
      have hCross : z ^ 2 / 144 ≤ b - 1 := by
        have hze : z = (b - 1) * (b + 1) := by nlinarith
        have hzLe : z ≤ 4 * (b - 1) := by
          rw [hze]
          exact (mul_le_mul_of_nonneg_left (show b + 1 ≤ 4 by linarith)
            (show 0 ≤ b - 1 by linarith)).trans_eq (by ring)
        nlinarith [mul_nonneg hz (show 0 ≤ 1 / 2 - z by linarith)]
      have hM : b * n * U ≤ b * d * z ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hDiag hU
        have hs := mul_le_mul_of_nonneg_left hSin (show 0 ≤ 4 * b ^ 2 by positivity)
        have he := pow_le_pow_left₀ (mul_nonneg hb.le ha) hab 2
        have hd' : U / 4 + t ^ 2 ≤ b * d := by
          dsimp [U, d]
          nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hCross)]
        rw [hN]
        calc
          _ ≤ z ^ 2 / 4 * U + 4 * b ^ 2 * (t * a / 2) ^ 2 := by
            nlinarith
          _ ≤ z ^ 2 * (U / 4 + t ^ 2) := by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr he)]
          _ ≤ _ := by
            simpa only [mul_comm (b * d)] using mul_le_mul_of_nonneg_left hd' (sq_nonneg z)
      have hM' : n * U ≤ d * z ^ 2 := by
        apply le_of_mul_le_mul_left _ hb
        simpa only [mul_assoc] using hM
      have hzt := pow_le_pow_left₀ (mul_nonneg hz hTpos.le) hTz 2
      have hUpos : 0 < U := by dsimp [U]; positivity
      have hFirst : n / d ≤ z ^ 2 / U :=
        (div_le_div_iff₀ hD hUpos).mpr (by simpa only [mul_comm d] using hM')
      have hSecond : z ^ 2 / U ≤ 36 / (T ^ 2 + t ^ 2) := by
        apply (div_le_div_iff₀ hUpos (by positivity)).mpr
        dsimp [U]
        nlinarith
      exact (div_le_div_iff₀ hD (by positivity)).mp (hFirst.trans hSecond)
    · have hbLower : 6 / 5 ≤ b := by nlinarith [Real.sqrt_nonneg (1 + z)]
      let B := (b + 1) ^ 2
      have hB : 0 < B := by dsimp [B]; positivity
      have hBmin : 121 / 25 ≤ B := by
        have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (11 / 5 : ℝ))
          (show 11 / 5 ≤ b + 1 by linarith) 2
        norm_num at h
        exact h
      have hBmax : B ≤ 16 :=
        (pow_le_pow_left₀ (by positivity) (show b + 1 ≤ 4 by linarith) 2).trans_eq (by norm_num)
      have hBudget : 144 / B + B ≤ 36 := by
        calc
          _ = (144 + B ^ 2) / B := by field_simp
          _ ≤ 36 := (div_le_iff₀ hB).mpr (by
            nlinarith [mul_nonneg (sub_nonneg.mpr hBmax) (sub_nonneg.mpr hBmin)])
      let g := Real.exp (a / 4)
      have hg : 0 < g := Real.exp_pos _
      have hg2 : g ^ 2 = b := by
        rw [pow_two, ← Real.exp_add, ← hExp]
        congr 1
        ring
      have hLog := Real.self_le_sinh_iff.mpr (show 0 ≤ a / 4 by positivity)
      rw [Real.sinh_eq, Real.exp_neg] at hLog
      change a / 4 ≤ (g - g⁻¹) / 2 at hLog
      have hGLog : g * a ≤ 2 * (b - 1) := by
        have hh := mul_le_mul_of_nonneg_left hLog hg.le
        have he : g * ((g - g⁻¹) / 2) = (b - 1) / 2 := by
          field_simp
          nlinarith
        rw [he] at hh
        linarith
      have hQuad : b * a ^ 2 ≤ 4 * (b - 1) ^ 2 := by
        have hh := pow_le_pow_left₀ (mul_nonneg hg.le ha) hGLog 2
        rw [mul_pow, hg2] at hh
        nlinarith
      have hSmallN : n ≤ d * (4 * z ^ 2 / B) := by
        have he : 4 * z ^ 2 / B = 4 * (b - 1) ^ 2 := by
          dsimp [B]
          rw [show z = (b - 1) * (b + 1) by nlinarith]
          field_simp
        rw [he, hN]
        dsimp [d]
        have hs := Real.sin_sq_le_sq (x := t * a / 2)
        nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hs), sq_nonneg (b - 1),
          mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hQuad)]
      have hTm : z ^ 2 * T ^ 2 ≤ 36 := by
        nlinarith [pow_le_pow_left₀ (mul_nonneg hz hTpos.le) hTz 2]
      calc
        _ = n * T ^ 2 + n * t ^ 2 := by ring
        _ ≤ d * (4 * z ^ 2 / B) * T ^ 2 + B * t ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_right hSmallN (sq_nonneg T))
          (mul_le_mul_of_nonneg_right hUpper (sq_nonneg t))
        _ ≤ d * (144 / B) + B * d := by
          apply add_le_add
          · rw [show d * (4 * z ^ 2 / B) * T ^ 2 = d * ((4 * (z ^ 2 * T ^ 2)) / B) by ring]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hB.le) hD.le
          · exact mul_le_mul_of_nonneg_left (by dsimp [d]; linarith) hB.le
        _ = (144 / B + B) * d := by ring
        _ ≤ 36 * d := mul_le_mul_of_nonneg_right hBudget hD.le
  · intro ht
    apply (div_le_div_iff₀ hD (sq_pos_of_ne_zero ht)).mpr
    have hB : (b + 1) ^ 2 ≤ 16 :=
      (pow_le_pow_left₀ (by positivity) (show b + 1 ≤ 4 by linarith) 2).trans_eq (by norm_num)
    dsimp [d]
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (hUpper.trans hB))]

set_option maxHeartbeats 1000000 in
/-- P0069 page 44. A nonnegative Perron energy bounded on the middle band
and on each tail by the kernel weights is bounded by their four integrals. -/
theorem p04_518_frequency_bands_task976 (f H : ℝ → ℝ)
    (hf : Integrable f) (hH : Continuous H) (hH0 : ∀ t, 0 ≤ H t) {C Y T W : ℝ}
    (hC : ∀ t, H t ≤ C) (hY : 0 < Y) (hT : 0 ≤ T) (hTY : T ≤ Y) (hW : 0 < W)
    (hMid : ∀ t, f t ≤ 36 * (H t / (W ^ 2 + t ^ 2)))
    (hTail : ∀ t, t ≠ 0 → f t ≤ 16 * (H t / t ^ 2)) :
    (∫ t in (Set.Icc (-T) T)ᶜ, f t) ≤
      36 * ((∫ t in (-Y)..(-T), H t / (W ^ 2 + t ^ 2)) +
        (∫ t in T..Y, H t / (W ^ 2 + t ^ 2))) +
      16 * ((∫ t in Set.Ici Y, H t / t ^ 2) + (∫ t in Set.Iic (-Y), H t / t ^ 2)) := by
  let M := fun t => H t / (W ^ 2 + t ^ 2)
  let N := fun t => H t / t ^ 2
  let a := (Set.Ioc (-Y) (-T)).indicator M
  let b := (Set.Ioc T Y).indicator M
  let c := (Set.Ici Y).indicator N
  let d := (Set.Iic (-Y)).indicator N
  have hM : Continuous M := hH.div (continuous_const.add (continuous_pow 2))
    (fun t => (show 0 < W ^ 2 + t ^ 2 by positivity).ne')
  have ha : Integrable a := (hM.intervalIntegrable _ _).1.integrable_indicator measurableSet_Ioc
  have hb : Integrable b := (hM.intervalIntegrable _ _).1.integrable_indicator measurableSet_Ioc
  have hPow : IntegrableOn (fun t => 1 / t ^ 2) (Set.Ici Y) := by
    apply Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    have hh := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hY
    refine hh.congr_fun (fun t ht => ?_) measurableSet_Ioi
    change t ^ (-2 : ℝ) = 1 / t ^ 2
    rw [Real.rpow_neg (show 0 ≤ t from (hY.trans ht).le), Real.rpow_two, one_div]
  have hInvPos : IntegrableOn (fun t => C * (1 / t ^ 2)) (Set.Ici Y) := hPow.const_mul _
  have hInvNeg : IntegrableOn (fun t => C * (1 / t ^ 2)) (Set.Iic (-Y)) := by
    have h' : IntegrableOn (fun t : ℝ => C * (1 / t ^ 2)) (Set.Ici (-(-Y))) := by
      simpa only [neg_neg] using hInvPos
    have h'' := IntegrableOn.comp_neg_Iic h'
    simpa only [Function.comp_def, neg_sq] using h''
  have hN : AEStronglyMeasurable N := (hH.measurable.div (continuous_pow 2).measurable).aestronglyMeasurable
  have hBound (t : ℝ) : ‖N t‖ ≤ C * (1 / t ^ 2) := by
    rw [Real.norm_of_nonneg (div_nonneg (hH0 t) (sq_nonneg _)), mul_one_div]
    exact div_le_div_of_nonneg_right (hC _) (sq_nonneg _)
  have hcI : IntegrableOn N (Set.Ici Y) := hInvPos.mono' hN.restrict (Filter.Eventually.of_forall hBound)
  have hdI : IntegrableOn N (Set.Iic (-Y)) := hInvNeg.mono' hN.restrict (Filter.Eventually.of_forall hBound)
  have hc : Integrable c := hcI.integrable_indicator measurableSet_Ici
  have hd : Integrable d := hdI.integrable_indicator measurableSet_Iic
  have hM0 (t : ℝ) : 0 ≤ M t := div_nonneg (hH0 _) (by positivity)
  have hN0 (t : ℝ) : 0 ≤ N t := div_nonneg (hH0 _) (by positivity)
  have ha0 (t : ℝ) : 0 ≤ a t := Set.indicator_nonneg (fun t _ => hM0 t) t
  have hb0 (t : ℝ) : 0 ≤ b t := Set.indicator_nonneg (fun t _ => hM0 t) t
  have hc0 (t : ℝ) : 0 ≤ c t := Set.indicator_nonneg (fun t _ => hN0 t) t
  have hd0 (t : ℝ) : 0 ≤ d t := Set.indicator_nonneg (fun t _ => hN0 t) t
  rw [← integral_indicator measurableSet_Icc.compl]
  calc
    _ ≤ ∫ t, 36 * (a t + b t) + 16 * (c t + d t) := by
      apply integral_mono (hf.integrableOn.integrable_indicator measurableSet_Icc.compl)
        (((ha.add hb).const_mul 36).add ((hc.add hd).const_mul 16))
      intro t
      change (Set.Icc (-T) T)ᶜ.indicator f t ≤ 36 * (a t + b t) + 16 * (c t + d t)
      by_cases ht : t ∈ Set.Icc (-T) T
      · rw [Set.indicator_of_notMem (not_not_intro ht)]
        linarith [ha0 t, hb0 t, hc0 t, hd0 t]
      · rw [Set.indicator_of_mem ht]
        have ht' : t < -T ∨ T < t := by
          by_contra! h
          exact ht ⟨h.1, h.2⟩
        rcases ht' with h | h
        · by_cases hy : t ≤ -Y
          · have he : d t = N t := Set.indicator_of_mem (show t ∈ Set.Iic (-Y) from hy) _
            rw [he]
            linarith [show f t ≤ 16 * N t from hTail t (by linarith), ha0 t, hb0 t, hc0 t]
          · have he : a t = M t := Set.indicator_of_mem (show t ∈ Set.Ioc (-Y) (-T) from ⟨lt_of_not_ge hy, h.le⟩) _
            rw [he]
            linarith [show f t ≤ 36 * M t from hMid t, hb0 t, hc0 t, hd0 t]
        · by_cases hy : Y ≤ t
          · have he : c t = N t := Set.indicator_of_mem hy _
            rw [he]
            linarith [hTail t (by linarith), ha0 t, hb0 t, hd0 t]
          · have he : b t = M t := Set.indicator_of_mem (show t ∈ Set.Ioc T Y from ⟨h, (lt_of_not_ge hy).le⟩) _
            rw [he]
            linarith [show f t ≤ 36 * M t from hMid t, ha0 t, hc0 t, hd0 t]
    _ = _ := by
      have hSum := integral_add ((ha.add hb).const_mul 36) ((hc.add hd).const_mul 16)
      change (∫ t, 36 * (a t + b t) + 16 * (c t + d t)) = _ at hSum
      have hSumM : (∫ t, (a + b) t) = (∫ t, a t) + (∫ t, b t) := integral_add ha hb
      have hSumN : (∫ t, (c + d) t) = (∫ t, c t) + (∫ t, d t) := integral_add hc hd
      rw [hSum, integral_const_mul, integral_const_mul, hSumM, hSumN]
      simp only [a, b, c, d, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ici,
        integral_indicator measurableSet_Iic, intervalIntegral.integral_of_le (neg_le_neg hTY),
        intervalIntegral.integral_of_le hTY]
      rfl

/-- P0069 page 44, the Plancherel bound with the exact middle band and tail constants
for a finite Perron window. -/
theorem p04_518_plancherel_full_task976 (J : Finset ℕ) (c : ℕ → ℂ)
    (hm : ∀ m ∈ J, 0 < m) {Y z T T2 : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hT : 0 ≤ T)
    (hT0 : T ≤ Y) (hT2 : 1 ≤ T2) (hz2 : z ≤ 6 / T2) :
    let G := fun s : ℂ => ∑ m ∈ J, c m / (m : ℂ) ^ s
    let W := fun y : ℝ => ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
      let s : ℂ := 1 / 2 + (t : ℂ) * I
      G s * ((((y + y * z : ℝ) : ℂ) ^ s - (y : ℂ) ^ s)) / s
    ∫ y in (Y / 2)..(3 * Y),
      ‖(∑ m ∈ J.filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), c m) - W y‖ ^ 2 ≤
      (9 * Y ^ 2 / (2 * Real.pi)) *
        (36 * ((∫ t in (-Y)..(-T), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2)) +
          (∫ t in T..Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / (T2 ^ 2 + t ^ 2))) +
          16 * ((∫ t in Set.Ici Y, ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2) +
            (∫ t in Set.Iic (-Y), ‖G ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 / t ^ 2))) := by
  let S := fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I
  let G := fun s : ℂ => ∑ m ∈ J, c m / (m : ℂ) ^ s
  let P := fun t : ℝ => G (S t) * ((exp (S t * (Real.log (1 + z) : ℝ)) - 1) / S t)
  let H := fun t : ℝ => ‖G (S t)‖ ^ 2
  obtain ⟨hInt, hEnergy⟩ :=
    p04_518_perron_window_energy_task976 J c hm hY hz hT
  have hH : Continuous H := (LeanLab.BHP1997.DQLeaf518Split.dirichlet_poly_continuous J c).norm.pow 2
  let C := ∑ m ∈ J, ‖c m‖ / (m : ℝ) ^ (1 / 2 : ℝ)
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hHBound (t : ℝ) : H t ≤ C ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum (fun m hm' => ?_)
    have hmp : 0 < (m : ℝ) := by exact_mod_cast hm m hm'
    rw [norm_div, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hmp]
    simp [S]
  have hMid (t : ℝ) : ‖P t‖ ^ 2 ≤ 36 * (H t / (T2 ^ 2 + t ^ 2)) := by
    have hK := (p04_518_perron_kernel_bounds_task976 t z T2 hz hT2 hz2).1
    dsimp only [P]
    rw [norm_mul, mul_pow, norm_div, div_pow]
    calc
      _ ≤ ‖G (S t)‖ ^ 2 * (36 / (T2 ^ 2 + t ^ 2)) :=
        mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = _ := by dsimp [H]; ring
  have hTail (t : ℝ) (ht : t ≠ 0) : ‖P t‖ ^ 2 ≤ 16 * (H t / t ^ 2) := by
    have hK := (p04_518_perron_kernel_bounds_task976 t z T2 hz hT2 hz2).2 ht
    dsimp only [P]
    rw [norm_mul, mul_pow, norm_div, div_pow]
    calc
      _ ≤ ‖G (S t)‖ ^ 2 * (16 / t ^ 2) := mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = _ := by dsimp [H]; ring
  have hBound := p04_518_frequency_bands_task976 (fun t => ‖P t‖ ^ 2) H hInt hH
    (fun t => sq_nonneg _) hHBound hY hT hT0 (show 0 < T2 by linarith) hMid hTail
  exact hEnergy.trans (mul_le_mul_of_nonneg_left hBound (by positivity))

end LeanLab.BHP1997.DecompC165d
