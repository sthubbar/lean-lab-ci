/-
P0101 Hu 2019, pages 192 to 194. Elementary steps for the local major arc integral.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajor

open Finset MeasureTheory

namespace LeanLab.Hathi2021.Decomp570aLeavesMajor

open Decomp319a Decomp570a

/-- Hu page 193, the coefficient of the common local phase integral at denominator q. -/
theorem sum_local_phase_eq_singularCoefficient (q : ℕ) (m : ℤ) (J : ℂ) :
    (∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      (residueSum q a 1 * residueSum q a 2 ^ 2 *
        e (-(a : ℝ) * (m : ℝ) / q) / (Nat.totient q : ℂ) ^ 3) * J) =
      singularCoefficient m q * J := by
  rw [← Finset.sum_mul, ← Finset.sum_div, singularCoefficient]

/-- Hu page 192. Major arc radii have sum strictly less than the distance
between any two distinct rational centers after an integer translation. -/
theorem major_arc_radii_lt_center_gap {q q' : ℕ} (a a' z : ℤ) {P Q : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hP : (q : ℝ) ≤ P) (hP' : (q' : ℝ) ≤ P)
    (hQ : 2 * P < Q) (hne : (a : ℝ) / q - (a' : ℝ) / q' - z ≠ 0) :
    1 / ((q : ℝ) * Q) + 1 / ((q' : ℝ) * Q) <
      |(a : ℝ) / q - (a' : ℝ) / q' - z| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hQR : 0 < Q := by linarith
  let d : ℤ := a * q' - a' * q - z * q * q'
  have hcenter : (a : ℝ) / q - (a' : ℝ) / q' - z = (d : ℝ) / (q * q') := by
    unfold d
    push_cast
    field_simp [hqR.ne', hq'R.ne']
  have hd : d ≠ 0 := by
    intro h
    apply hne
    simp [hcenter, h]
  have hadd : (q : ℝ) + q' < Q := by linarith
  have hdabs : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  calc
    _ = (((q : ℝ) + q') / Q) / (q * q') := by
      field_simp [hqR.ne', hq'R.ne', hQR.ne']
      ring
    _ < 1 / (q * q') := by
      apply div_lt_div_of_pos_right _ (mul_pos hqR hq'R)
      exact (div_lt_one hQR).2 hadd
    _ ≤ _ := by
      rw [hcenter, abs_div, abs_of_pos (mul_pos hqR hq'R)]
      exact div_le_div_of_nonneg_right hdabs (mul_pos hqR hq'R).le

/-- Hu pages 192 and 194. The linear cutoff phase has reciprocal frequency decay. -/
theorem norm_linear_cutoff_phase_le {M X β : ℝ} (hMX : M ≤ X) (hβ : β ≠ 0) :
    ‖∫ t in Set.Icc M X, e (β * t)‖ ≤ (Real.pi * |β|)⁻¹ := by
  let c : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ)) Complex.I_ne_zero
  have hform : (fun t : ℝ => e (β * t)) = fun t : ℝ => Complex.exp (c * t) := by
    funext t
    unfold e c
    push_cast
    congr 1
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hMX,
    hform, integral_exp_mul_complex hc, norm_div]
  have hnorm : ‖c‖ = 2 * (Real.pi * |β|) := by
    rw [show c = ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I from rfl, norm_mul,
      Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos Real.pi_pos, mul_assoc]
  have hphase (t : ℝ) : ‖Complex.exp (c * t)‖ = 1 := by
    rw [← congrFun hform t, norm_e]
  have hd : 0 < Real.pi * |β| := mul_pos Real.pi_pos (abs_pos.mpr hβ)
  calc
    _ ≤ (‖Complex.exp (c * X)‖ + ‖Complex.exp (c * M)‖) / ‖c‖ :=
      div_le_div_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
    _ = _ := by
      rw [hphase, hphase, hnorm]
      field_simp [hd.ne']
      ring

/-- Hu pages 192 and 194. The quadratic cutoff phase decays away from zero frequency. -/
theorem norm_quadratic_cutoff_phase_le {A B β : ℝ}
    (hA : 0 < A) (hAB : A ≤ B) (hβ : β ≠ 0) :
    ‖∫ t in Set.Icc A B, e (β * t ^ 2)‖ ≤ (2 * Real.pi * |β| * A)⁻¹ := by
  let c : ℂ := ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I
  let d : ℂ := 2 * c
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hβ)) Complex.I_ne_zero
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) hc
  let u (t : ℝ) : ℂ := ((t⁻¹ : ℝ) : ℂ) / d
  let du (t : ℝ) : ℂ := ((-(t ^ 2)⁻¹ : ℝ) : ℂ) / d
  let v (t : ℝ) : ℂ := Complex.exp (c * ((t ^ 2 : ℝ) : ℂ))
  let dv (t : ℝ) : ℂ := d * t * v t
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc A B) : 0 < t :=
    hA.trans_le ((Set.uIcc_of_le hAB ▸ ht).1)
  have hdu (t : ℝ) (ht : t ∈ Set.uIcc A B) : HasDerivAt u (du t) t :=
    ((hasDerivAt_inv (hpos t ht).ne').ofReal_comp).div_const d
  have hdv (t : ℝ) : HasDerivAt v (dv t) t := by
    have h := (Complex.hasDerivAt_exp _).comp t
      (((hasDerivAt_pow 2 t).ofReal_comp).const_mul c)
    convert h using 1
    · rfl
    · simp [dv, d, v]
      ring
  have hvform (t : ℝ) : v t = e (β * t ^ 2) := by
    unfold v c e
    push_cast
    congr 1
    ring
  have hvnorm (t : ℝ) : ‖v t‖ = 1 := by rw [hvform, norm_e]
  have hucont : ContinuousOn u (Set.uIcc A B) :=
    fun t ht => (hdu t ht).continuousAt.continuousWithinAt
  have hvcont : Continuous v := continuous_iff_continuousAt.mpr fun t => (hdv t).continuousAt
  have hducont : ContinuousOn du (Set.uIcc A B) := by
    have hinv : ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc A B) :=
      (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')
    exact (Complex.continuous_ofReal.comp_continuousOn hinv.neg).div_const d
  have hdvcont : Continuous dv := by unfold dv; fun_prop
  have hparts := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    hucont hvcont.continuousOn
    (fun t ht => hdu t (Set.Ioo_subset_Icc_self ht))
    (fun t _ => hdv t) hducont.intervalIntegrable (hdvcont.intervalIntegrable A B)
  have huv (t : ℝ) (ht : t ∈ Set.uIcc A B) : u t * dv t = v t := by
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos t ht).ne'
    simp only [u, dv, Complex.ofReal_inv]
    field_simp
  have hleft : IntervalIntegrable (fun t => du t * v t) volume A B :=
    (hducont.mul hvcont.continuousOn).intervalIntegrable
  have hright : IntervalIntegrable (fun t => u t * dv t) volume A B :=
    (hucont.mul hdvcont.continuousOn).intervalIntegrable
  rw [intervalIntegral.integral_add hleft hright, intervalIntegral.integral_congr huv] at hparts
  have hformula : (∫ t in A..B, v t) =
      u B * v B - u A * v A - ∫ t in A..B, du t * v t := by
    linear_combination hparts
  have hu_norm (t : ℝ) (ht : 0 < t) : ‖u t * v t‖ = t⁻¹ / ‖d‖ := by
    rw [norm_mul, hvnorm, mul_one]
    simp [u, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hdu_norm (t : ℝ) : ‖du t * v t‖ = (t ^ 2)⁻¹ / ‖d‖ := by
    rw [norm_mul, hvnorm, mul_one]
    simp [du, Complex.norm_real, Real.norm_eq_abs]
  have hprimitive : (∫ t in A..B, (t ^ 2)⁻¹) = A⁻¹ - B⁻¹ := by
    have hdiff : ∀ t ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((t ^ 2)⁻¹) t :=
      fun t ht => by
        change HasDerivAt (-(fun x : ℝ => x⁻¹)) ((t ^ 2)⁻¹) t
        simpa only [neg_neg] using (hasDerivAt_inv (hpos t ht).ne').neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff
      ((continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hpos t ht).ne')).intervalIntegrable]
    ring
  have herr : ‖∫ t in A..B, du t * v t‖ ≤ (A⁻¹ - B⁻¹) / ‖d‖ := by
    calc
      _ ≤ ∫ t in A..B, ‖du t * v t‖ := intervalIntegral.norm_integral_le_integral_norm hAB
      _ = _ := by simp_rw [hdu_norm, intervalIntegral.integral_div, hprimitive]
  have hd_norm : ‖d‖ = 4 * Real.pi * |β| := by
    simp only [d, c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
  simp_rw [← hvform]
  rw [hformula]
  calc
    _ ≤ ‖u B * v B‖ + ‖u A * v A‖ + ‖∫ t in A..B, du t * v t‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ B⁻¹ / ‖d‖ + A⁻¹ / ‖d‖ + (A⁻¹ - B⁻¹) / ‖d‖ := by
      rw [hu_norm B (hA.trans_le hAB), hu_norm A hA]
      exact add_le_add le_rfl herr
    _ = _ := by
      rw [hd_norm]
      field_simp [hA.ne', (abs_pos.mpr hβ).ne', Real.pi_ne_zero, (hA.trans_le hAB).ne']
      ring

/-- Hu pages 192 and 194. Changing variables in the quadratic cutoff phase
gives the linear phase with inverse square root density. -/
theorem quadratic_cutoff_phase_eq_sqrt_density {M X : ℝ} (hM : 0 < M)
    (hMX : M ≤ X) (β : ℝ) :
    (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) =
      ∫ t in Set.Icc M X, (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) * e (β * t) := by
  have hpos (t : ℝ) (ht : t ∈ Set.Icc M X) : 0 < t := hM.trans_le ht.1
  have himage : Real.sqrt '' Set.Icc M X = Set.Icc (Real.sqrt M) (Real.sqrt X) := by
    apply Real.continuous_sqrt.continuousOn.image_Icc_of_monotoneOn hMX
    intro x _ y _ hxy
    exact Real.sqrt_le_sqrt hxy
  have hinj : Set.InjOn Real.sqrt (Set.Icc M X) :=
    Real.strictMonoOn_sqrt.injOn.mono fun t ht => (hpos t ht).le
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun t ht => (Real.hasDerivAt_sqrt (hpos t ht).ne').hasDerivWithinAt) hinj]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [Real.sq_sqrt (hpos t ht).le, abs_of_nonneg (by positivity), one_div,
    Complex.real_smul]

/-- Hu page 194. The product of the three cutoff phases and the residual phase
has cubic reciprocal frequency decay. -/
theorem norm_local_phase_kernel_le {M X β m : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hβ : β ≠ 0) :
    ‖(∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
      e (-(β * m))‖ ≤ (4 * Real.pi ^ 3 * M * |β| ^ 3)⁻¹ := by
  have hs : 0 < Real.sqrt M := Real.sqrt_pos.2 hM
  have hβpos : 0 < |β| := abs_pos.mpr hβ
  have hlin := norm_linear_cutoff_phase_le hMX hβ
  have hquad := norm_quadratic_cutoff_phase_le hs (Real.sqrt_le_sqrt hMX) hβ
  rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
  calc
    _ ≤ (Real.pi * |β|)⁻¹ * ((2 * Real.pi * |β| * Real.sqrt M)⁻¹) ^ 2 := by
      gcongr
    _ = _ := by
      rw [inv_pow, ← mul_inv]
      congr 1
      rw [mul_pow, Real.sq_sqrt hM.le]
      ring

/-- Hu page 194. Each half of the local singular integral has an integrable tail
with inverse square decay in the truncation radius. The sign picks the half. -/
theorem local_phase_kernel_half_tail {M X δ m s : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hδ : 0 < δ) (hs : |s| = 1) :
    let f (β : ℝ) :=
      (∫ t in Set.Icc M X, e (s * β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) ^ 2 *
        e (-(s * β * m))
    Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
  dsimp only
  let f (β : ℝ) :=
    (∫ t in Set.Icc M X, e (s * β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) ^ 2 *
      e (-(s * β * m))
  change Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
    ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹
  have he : Continuous e := by unfold e; fun_prop
  have h₁ : Continuous (fun β : ℝ => ∫ t in Set.Icc M X, e (s * β * t)) :=
    continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
      isCompact_Icc
  have h₂ : Continuous (fun β : ℝ =>
      ∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (s * β * t ^ 2)) :=
    continuous_parametric_integral_of_continuous (by unfold Function.uncurry; fun_prop)
      isCompact_Icc
  have hf : Continuous f := by unfold f; fun_prop
  let K : ℝ := (4 * Real.pi ^ 3 * M)⁻¹
  have hbound (β : ℝ) (hβ : β ∈ Set.Ioi δ) : ‖f β‖ ≤ K * β ^ (-3 : ℝ) := by
    have hβpos : 0 < β := hδ.trans hβ
    have hs0 : s ≠ 0 := by intro hh; simp [hh] at hs
    have h := norm_local_phase_kernel_le (m := m) hM hMX (mul_ne_zero hs0 hβpos.ne')
    have hpow : β ^ (3 : ℝ) = β ^ (3 : ℕ) := Real.rpow_natCast β 3
    simpa only [f, abs_mul, hs, one_mul, abs_of_pos hβpos, mul_inv, K,
      Real.rpow_neg hβpos.le, hpow] using h
  have hg : IntegrableOn (fun β : ℝ => K * β ^ (-3 : ℝ)) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hδ).const_mul K
  have hae : ∀ᵐ β ∂volume.restrict (Set.Ioi δ), ‖f β‖ ≤ K * β ^ (-3 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound)
  have hfi : IntegrableOn f (Set.Ioi δ) := hg.mono' hf.aestronglyMeasurable hae
  refine ⟨hf, hfi, (norm_integral_le_integral_norm f).trans ?_⟩
  calc
    _ ≤ ∫ β in Set.Ioi δ, K * β ^ (-3 : ℝ) := integral_mono_ae hfi.norm hg hae
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ]
      norm_num [K, Real.rpow_neg hδ.le, Real.rpow_natCast]
      field_simp [hM.ne', hδ.ne', Real.pi_ne_zero]
      ring

/-- Hu page 194. Extending the symmetric local integral to the real line
incurs an error bounded by the integrated cubic decay. -/
theorem norm_truncated_local_phase_sub_full_le {M X δ m : ℝ}
    (hM : 0 < M) (hMX : M ≤ X) (hδ : 0 < δ) :
    let f (β : ℝ) :=
      (∫ t in Set.Icc M X, e (β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
        e (-(β * m))
    Integrable f ∧ ‖(∫ β in Set.Icc (-δ) δ, f β) - ∫ β, f β‖ ≤
      (4 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
  let f (β : ℝ) :=
    (∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
      e (-(β * m))
  change Integrable f ∧ ‖(∫ β in Set.Icc (-δ) δ, f β) - ∫ β, f β‖ ≤ _
  obtain ⟨hf, hri, hr⟩ : Continuous f ∧ IntegrableOn f (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    simpa only [f, one_mul] using local_phase_kernel_half_tail (m := m) hM hMX hδ (abs_one)
  obtain ⟨_, hli, hl⟩ : Continuous (f ∘ Neg.neg) ∧ IntegrableOn (f ∘ Neg.neg) (Set.Ioi δ) ∧
      ‖∫ β in Set.Ioi δ, f (-β)‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    simpa only [f, Function.comp_def, neg_one_mul] using
      local_phase_kernel_half_tail (m := m) (s := -1) hM hMX hδ (by norm_num)
  have hpre : (fun x : ℝ => -x) ⁻¹' Set.Iio (-δ) = Set.Ioi δ := by
    ext x
    simp
  have hli' : IntegrableOn f (Set.Iio (-δ)) := by
    apply ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp
    rwa [hpre]
  have hl' : ‖∫ β in Set.Iio (-δ), f β‖ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ := by
    rwa [integral_comp_neg_Ioi, integral_Iic_eq_integral_Iio] at hl
  have hcompl : (Set.Icc (-δ) δ)ᶜ = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi]
    constructor <;> intro h
    · by_cases hx : -δ ≤ x
      · exact Or.inr (lt_of_not_ge fun hy => h ⟨hx, hy⟩)
      · exact Or.inl (lt_of_not_ge hx)
    · rintro ⟨hx, hy⟩
      rcases h with h | h <;> linarith
  have hti : IntegrableOn f (Set.Icc (-δ) δ)ᶜ := by
    rw [hcompl, integrableOn_union]
    exact ⟨hli', hri⟩
  have hfi : Integrable f := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-δ) δ), integrableOn_union]
    exact ⟨hf.continuousOn.integrableOn_compact isCompact_Icc, hti⟩
  refine ⟨hfi, ?_⟩
  rw [← norm_neg, neg_sub, ← setIntegral_compl measurableSet_Icc hfi, hcompl,
    setIntegral_union (by
      rw [Set.disjoint_left]
      intro x hx hy
      exact (not_lt_of_ge (show -δ ≤ δ by linarith)) ((show δ < x from hy).trans hx))
      measurableSet_Ioi hli' hri]
  calc
    _ ≤ ‖∫ β in Set.Iio (-δ), f β‖ + ‖∫ β in Set.Ioi δ, f β‖ := norm_add_le _ _
    _ ≤ (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ + (8 * Real.pi ^ 3 * M * δ ^ 2)⁻¹ :=
      add_le_add hl' hr
    _ = _ := by
      field_simp [hM.ne', hδ.ne', Real.pi_ne_zero]
      ring

open scoped FourierTransform Convolution

/-- Hu page 194. The complete local phase integral is the value of the three
cutoff densities convolved at the residual. -/
theorem full_local_phase_eq_cutoff_convolution {M X : ℝ} (hM : 0 < M) (hMX : M ≤ X)
    (m : ℝ) :
    let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
    let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
    (∫ β : ℝ, (∫ t in Set.Icc M X, e (β * t)) *
        (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2 *
        e (-(β * m))) =
      ((b ⋆[ContinuousLinearMap.mul ℂ ℂ] b) ⋆[ContinuousLinearMap.mul ℂ ℂ] a) m := by
  let a := (Set.Icc M X).indicator (fun _ : ℝ => (1 : ℂ))
  let b := (Set.Icc M X).indicator (fun t : ℝ => (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ))
  let μmul := ContinuousLinearMap.mul ℂ ℂ
  let w := b ⋆[μmul] b
  let F := w ⋆[μmul] a
  let V (β : ℝ) :=
    (∫ t in Set.Icc M X, e (β * t)) *
      (∫ t in Set.Icc (Real.sqrt M) (Real.sqrt X), e (β * t ^ 2)) ^ 2
  change (∫ β : ℝ, V β * e (-(β * m))) = F m
  have ha : Integrable a :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hb : Integrable b := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Icc
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply Complex.continuous_ofReal.comp_continuousOn
    exact (Real.continuous_sqrt.const_mul 2).continuousOn.inv₀ fun t ht =>
      mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hM.trans_le ht.1)).ne'
  have hw : Integrable w := hb.integrable_convolution μmul hb
  have hF : Integrable F := hw.integrable_convolution μmul ha
  have hcont : ContinuousAt F m := by
    change ContinuousAt (fun x : ℝ => ∫ t, w t * a (x - t)) m
    apply continuousAt_of_dominated (bound := fun t : ℝ => ‖w t‖)
    · exact Filter.Eventually.of_forall fun x => by
        have hat : Measurable (fun t : ℝ => a (x - t)) :=
          ((measurable_const.indicator measurableSet_Icc).comp (measurable_const.sub measurable_id))
        exact hw.aestronglyMeasurable.mul hat.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => Filter.Eventually.of_forall fun t => by
        by_cases ht : x - t ∈ Set.Icc M X <;> simp [a, ht]
    · exact hw.norm
    · filter_upwards [(volume : Measure ℝ).ae_ne (m - M),
        (volume : Measure ℝ).ae_ne (m - X)] with t htM htX
      have hmem : m - t ∉ frontier (Set.Icc M X) := by
        rw [frontier_Icc hMX]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        constructor <;> intro h
        · apply htM
          linarith
        · apply htX
          linarith
      have hat : ContinuousAt a (m - t) :=
        (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℂ)) _).continuousAt_indicator hmem
      have hsub : ContinuousAt (fun x : ℝ => x - t) m := continuousAt_id.sub continuousAt_const
      have hcomp : ContinuousAt (fun x : ℝ => a (x - t)) m :=
        hat.comp_of_eq hsub rfl
      exact continuousAt_const.mul hcomp
  have hchar (x y : ℝ) : Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I) = e (-(x * y)) := by
    unfold e
    push_cast
    congr 1
    ring
  have hind (g : ℝ → ℂ) (β : ℝ) :
      𝓕 ((Set.Icc M X).indicator g) β = ∫ t in Set.Icc M X, e (-(t * β)) * g t := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [hchar, smul_eq_mul]
    rw [← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
      (Set.indicator_mul_right (Set.Icc M X) (fun x => e (-(x * β))) g).symm)
  have hFourier (β : ℝ) : 𝓕 F β = V (-β) := by
    change 𝓕 ((b ⋆[μmul] b) ⋆[μmul] a) β = V (-β)
    rw [Real.fourier_mul_convolution_eq hw ha,
      Real.fourier_mul_convolution_eq hb hb]
    unfold a b V
    rw [hind, hind, quadratic_cutoff_phase_eq_sqrt_density hM hMX]
    simp only [mul_one]
    have hphase (t : ℝ) : e (-(t * β)) = e (-β * t) := by congr 1; ring
    simp_rw [hphase]
    have hmul (t : ℝ) : e (-β * t) * (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) =
        (((2 * Real.sqrt t)⁻¹ : ℝ) : ℂ) * e (-β * t) := mul_comm _ _
    simp_rw [hmul]
    ring
  have hV : Integrable V := by
    obtain ⟨h, _⟩ := norm_truncated_local_phase_sub_full_le
      (m := 0) hM hMX (δ := 1) one_pos
    simpa [V, e] using h
  have hFourierI : Integrable (𝓕 F) := by
    have hh := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable hV
    exact hh.congr (Filter.Eventually.of_forall fun β => (hFourier β).symm)
  have hInv (β : ℝ) : 𝓕⁻ F β = V β := by
    rw [Real.fourierInv_eq_fourier_neg, hFourier, neg_neg]
  rw [← hF.fourier_fourierInv_eq hFourierI hcont, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [hInv, hchar, smul_eq_mul, mul_comm (e _)]

/-- Hu page 194. The unrestricted circular cross-section gives the factor pi over four. -/
theorem integral_quarter_circle (R : ℝ) (hR : 0 < R) :
    (∫ t in (0 : ℝ)..R, Real.sqrt (R ^ 2 - t ^ 2)) = Real.pi * R ^ 2 / 4 := by
  let f (x : ℝ) := Real.sqrt (1 - x ^ 2)
  have hf : Continuous f := by unfold f; fun_prop
  have hneg : (∫ x in (-1 : ℝ)..0, f x) = ∫ x in (0 : ℝ)..1, f x := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0) f
    simpa [f, neg_sq] using h
  have hunit : (∫ x in (0 : ℝ)..1, f x) = Real.pi / 4 := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) (-1) 0) (hf.intervalIntegrable (μ := volume) 0 1)
    rw [hneg] at h
    change _ = (∫ x in (-1 : ℝ)..1, Real.sqrt (1 - x ^ 2)) at h
    rw [integral_sqrt_one_sub_sq] at h
    linarith
  let g (t : ℝ) := Real.sqrt (R ^ 2 - t ^ 2)
  have hscale (x : ℝ) : g (R * x) = R * f x := by
    unfold g f
    rw [show R ^ 2 - (R * x) ^ 2 = R ^ 2 * (1 - x ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) g R
  simp_rw [hscale, intervalIntegral.integral_const_mul, hunit, smul_eq_mul, mul_zero, mul_one] at h
  change (∫ t in (0 : ℝ)..R, g t) = _
  rw [← h]
  ring

/-- Hu page 194. The two lower square cutoffs remove at most two strips from
the quarter-circle area. The shift of the radius accounts for the remaining error. -/
theorem truncated_quarter_circle_error {M m : ℝ} (hM : 0 < M) (hm : 3 * M < m) :
    |(∫ t in (Real.sqrt M)..(Real.sqrt (m - M)),
        max (Real.sqrt (m - M - t ^ 2) - Real.sqrt M) 0) -
      Real.pi * m / 4| ≤ 2 * Real.sqrt (M * m) + Real.pi * M / 4 := by
  let A := Real.sqrt M
  let R := Real.sqrt (m - M)
  let g (t : ℝ) := Real.sqrt (m - M - t ^ 2)
  let f (t : ℝ) := max (g t - A) 0
  change |(∫ t in A..R, f t) - Real.pi * m / 4| ≤ _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hR : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hAR : A ≤ R := Real.sqrt_le_sqrt (by linarith)
  have hg : Continuous g := by unfold g; fun_prop
  have hf : Continuous f := (hg.sub continuous_const).max continuous_const
  have harea : (∫ t in (0 : ℝ)..R, g t) = Real.pi * (m - M) / 4 := by
    have hsq : R ^ 2 = m - M := Real.sq_sqrt (by linarith)
    simpa only [hsq, g] using integral_quarter_circle R hR
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) 0 A) (hg.intervalIntegrable (μ := volume) A R)
  have hstrip₁ : (∫ t in (0 : ℝ)..A, g t) ≤ A * R := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..A, R := by
        apply intervalIntegral.integral_mono_on hA (hg.intervalIntegrable (μ := volume) 0 A)
          (continuous_const.intervalIntegrable (μ := volume) 0 A)
        intro t _
        exact Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg t))
      _ = _ := by simp
  have hstrip₂ : (∫ t in A..R, g t) - (∫ t in A..R, f t) ≤ (R - A) * A := by
    rw [← intervalIntegral.integral_sub (hg.intervalIntegrable (μ := volume) A R) (hf.intervalIntegrable (μ := volume) A R)]
    calc
      _ ≤ ∫ _ in A..R, A := by
        apply intervalIntegral.integral_mono_on hAR
          ((hg.sub hf).intervalIntegrable (μ := volume) A R) (continuous_const.intervalIntegrable (μ := volume) A R)
        intro t _
        exact sub_le_iff_le_add.mpr (by linarith [le_max_left (g t - A) 0])
      _ = _ := by simp
  have hle : (∫ t in A..R, f t) ≤ Real.pi * m / 4 := by
    have hfg : (∫ t in A..R, f t) ≤ ∫ t in A..R, g t := by
      apply intervalIntegral.integral_mono_on hAR (hf.intervalIntegrable (μ := volume) A R)
        (hg.intervalIntegrable (μ := volume) A R)
      intro t _
      exact max_le (sub_le_self _ hA) (Real.sqrt_nonneg _)
    have hgpos : 0 ≤ ∫ t in (0 : ℝ)..A, g t :=
      intervalIntegral.integral_nonneg hA fun _ _ => Real.sqrt_nonneg _
    linarith [mul_nonneg Real.pi_pos.le hM.le]
  have hprod : A * R ≤ Real.sqrt (M * m) := by
    rw [Real.sqrt_mul hM.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hA
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  nlinarith [sq_nonneg A]

/-- Hu page 194 and Hu and Yang Lemma 2.2. CONDITIONAL ON a logarithmic
error estimate for the exact periodic major arcs and the full residual range. -/
theorem majorIntegral_asymptotic_residual_of_log_error (C η : ℝ) (hη : 0 < η)
    (hlog : ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ,
      ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
        ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
          ‖majorIntegral n₁ n m - ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
            K * n / Real.log n₁) :
    ∃ N₀ : ℕ, ∀ n₁ n : ℕ, N₀ ≤ n → n ≤ n₁ → (n₁ : ℝ) ≤ C * n →
      ∀ m : ℤ, (n : ℝ) - 82 * ((n₁ : ℝ) / Real.log n₁) ≤ m → m ≤ (n : ℤ) →
        ‖majorIntegral n₁ n m - ((Real.pi / 4 * m * singularSeries m : ℝ) : ℂ)‖ ≤
          η * n / Real.log (Real.log n₁) := by
  obtain ⟨K, hK, N₀, hN₀⟩ := hlog
  have hL : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hε : 0 < η / (K + 1) := div_pos hη (by linarith)
  have hsmall := ((isLittleO_log_rpow_atTop (r := 1) one_pos).comp_tendsto hL).bound hε
  have hpos := (Real.tendsto_log_atTop.comp hL).eventually_gt_atTop (0 : ℝ)
  have hLpos := hL.eventually_gt_atTop (0 : ℝ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsmall.and (hpos.and hLpos))
  refine ⟨max N₀ N, ?_⟩
  intro n₁ n hn hle hC m hlo hhi
  obtain ⟨hbound, hD, hlogpos⟩ := hN n₁ ((le_max_right _ _).trans (hn.trans hle))
  change 0 < Real.log (Real.log n₁) at hD
  have hlogle : Real.log (Real.log n₁) ≤ η / (K + 1) * Real.log n₁ := by
    simpa [Function.comp_def, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hD,
      abs_of_pos hlogpos] using hbound
  have habsorb : K * Real.log (Real.log n₁) ≤ η * Real.log n₁ := by
    have hh := (le_div_iff₀ (show 0 < K + 1 by linarith)).mp
      (show Real.log (Real.log n₁) ≤ (η * Real.log n₁) / (K + 1) by
        simpa only [div_mul_eq_mul_div] using hlogle)
    linarith
  apply (hN₀ n₁ n ((le_max_left _ _).trans hn) hle hC m hlo hhi).trans
  rw [div_le_div_iff₀ hlogpos hD]
  simpa only [mul_right_comm K, mul_right_comm η] using
    mul_le_mul_of_nonneg_right habsorb (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

#print axioms sum_local_phase_eq_singularCoefficient
#print axioms major_arc_radii_lt_center_gap
#print axioms norm_linear_cutoff_phase_le
#print axioms norm_quadratic_cutoff_phase_le
#print axioms quadratic_cutoff_phase_eq_sqrt_density
#print axioms norm_local_phase_kernel_le
#print axioms local_phase_kernel_half_tail
#print axioms norm_truncated_local_phase_sub_full_le
#print axioms full_local_phase_eq_cutoff_convolution
#print axioms integral_quarter_circle
#print axioms truncated_quarter_circle_error
#print axioms majorIntegral_asymptotic_residual_of_log_error

end LeanLab.Hathi2021.Decomp570aLeavesMajor
