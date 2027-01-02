/-
Split of HelfgottArcs.SharpLargeSieve252.sharp_additive_large_sieve252.
The sharp additive large sieve is derived through the Selberg extremal weight:
a nonnegative summable weight on the integers majorizing the interval indicator
whose periodized Fourier series is constant at integers and vanishes at all
well-spaced differences. No new definitions are introduced.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.SharpLargeSieve252

namespace LeanLab.HelfgottArcs.Decomp119
open Finset

/-! ## Selberg weight support lemmas (tag xv3a) -/

private lemma complex_sin_add_mul_I_xv3a (u v : ℝ) :
    Complex.sin ((u : ℂ) + v * Complex.I) =
      (Real.sin u : ℂ) * Real.cosh v + (Real.cos u : ℂ) * (Real.sinh v : ℂ) * Complex.I := by
  rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, Complex.ofReal_cosh,
    Complex.ofReal_sinh]
  push_cast
  ring

private lemma complex_cos_add_mul_I_xv3a (u v : ℝ) :
    Complex.cos ((u : ℂ) + v * Complex.I) =
      (Real.cos u : ℂ) * Real.cosh v - (Real.sin u : ℂ) * (Real.sinh v : ℂ) * Complex.I := by
  rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, Complex.ofReal_cosh,
    Complex.ofReal_sinh]
  push_cast
  ring

private lemma norm_complex_sin_le_exp_xv3a (z : ℂ) :
    ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have hre1 : (-z * Complex.I).re = z.im := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hre2 : (z * Complex.I).re = -z.im := by
    simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have n1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp, hre1]
  have n2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp, hre2]
  have htwo : ‖(2 : ℂ)‖ = 2 := by simp
  have h3 : ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, norm_mul, norm_mul, norm_inv, Complex.norm_I, htwo,
      mul_one]
    gcongr
    exact norm_sub_le _ _
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := h3
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [n1, n2]
    _ ≤ Real.exp |z.im| := by
        rcases lt_or_ge 0 z.im with hi | hi
        · rw [abs_of_nonneg (le_of_lt hi)]
          have e1 : Real.exp (-z.im) ≤ Real.exp z.im := Real.exp_le_exp.2 (by linarith)
          linarith [Real.exp_pos z.im]
        · rw [abs_of_nonpos hi]
          have e1 : Real.exp z.im ≤ Real.exp (-z.im) := Real.exp_le_exp.2 (by linarith)
          linarith [Real.exp_pos (-z.im)]

private lemma exp_mul_sin_hasDerivAt_xv3a (η x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-η * y) * (-η * Real.sin y - Real.cos y) / (1 + η ^ 2))
      (Real.exp (-η * x) * Real.sin x) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-η * y)) (Real.exp (-η * x) * (-η)) x := by
    have hc : HasDerivAt (fun y : ℝ => -η * y) (-η) x := by
      simpa using (hasDerivAt_id x).const_mul (-η)
    have h := (Real.hasDerivAt_exp (-η * x)).comp x hc
    have e : (fun y : ℝ => Real.exp (-η * y)) = Real.exp ∘ (fun y : ℝ => -η * y) := by
      funext y
      rfl
    rw [e]
    exact h
  have h2 : HasDerivAt (fun y : ℝ => -η * Real.sin y - Real.cos y)
      (-η * Real.cos x + Real.sin x) x := by
    have hs : HasDerivAt Real.sin (Real.cos x) x := Real.hasDerivAt_sin x
    have hcos : HasDerivAt Real.cos (-Real.sin x) x := Real.hasDerivAt_cos x
    have h := (hs.const_mul (-η)).sub hcos
    convert h using 1
    ring
  have h3 := (h1.mul h2).div_const (1 + η ^ 2)
  have h4 : Real.exp (-η * x) * (-η) * (-η * Real.sin x - Real.cos x) +
        Real.exp (-η * x) * (-η * Real.cos x + Real.sin x) =
        Real.exp (-η * x) * Real.sin x * (1 + η ^ 2) := by
    ring
  rw [h4] at h3
  have hne : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
  convert h3 using 1
  field_simp

private lemma integrableOn_exp_mul_sin_Ioi_xv3a (η : ℝ) (hη : 0 < η) :
    MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x) (Set.Ioi 0) := by
  have hbound := integrableOn_exp_mul_Ioi (show (-η : ℝ) < 0 by linarith) 0
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => Real.exp (-η * x) * Real.sin x)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun x : ℝ =>
      Real.exp (-η * x) * Real.sin x)).restrict
  refine MeasureTheory.Integrable.mono' hbound hmeas ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-η * x) * |Real.sin x|
      ≤ Real.exp (-η * x) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (Real.exp_nonneg _)
    _ = Real.exp (-η * x) := mul_one _

private lemma tendsto_exp_neg_mul_atTop_zero_xv3a (η : ℝ) (hη : 0 < η) :
    Filter.Tendsto (fun y : ℝ => Real.exp (-η * y)) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (fun y : ℝ => -η * y) Filter.atTop Filter.atBot :=
    (Filter.tendsto_const_mul_atBot_of_neg (show (-η : ℝ) < 0 by linarith)).mpr Filter.tendsto_id
  exact Real.tendsto_exp_atBot.comp h

private lemma integral_exp_mul_sin_Ioi_xv3a (η : ℝ) (hη : 0 < η) :
    ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x = 1 / (1 + η ^ 2) := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => Real.exp (-η * y) * (-η * Real.sin y - Real.cos y) / (1 + η ^ 2))
        (Real.exp (-η * x) * Real.sin x) x := fun x _ => exp_mul_sin_hasDerivAt_xv3a η x
  have hb : Filter.Tendsto
      (fun y : ℝ => Real.exp (-η * y) * (-η * Real.sin y - Real.cos y) / (1 + η ^ 2))
      Filter.atTop (nhds 0) := by
    have hb0 : Filter.Tendsto (fun y : ℝ => Real.exp (-η * y)) Filter.atTop (nhds 0) :=
      tendsto_exp_neg_mul_atTop_zero_xv3a η hη
    have hbound : ∀ y : ℝ,
        ‖Real.exp (-η * y) * (-η * Real.sin y - Real.cos y) / (1 + η ^ 2)‖
          ≤ Real.exp (-η * y) * ((η + 1) / (1 + η ^ 2)) := by
      intro y
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : (0 : ℝ) < 1 + η ^ 2)]
      have e1 : |(-η * Real.sin y - Real.cos y)| ≤ η + 1 := by
        calc |(-η * Real.sin y - Real.cos y)|
            ≤ |(-η * Real.sin y)| + |Real.cos y| := abs_sub _ _
          _ = η * |Real.sin y| + |Real.cos y| := by
              rw [abs_mul, abs_neg, abs_of_pos hη]
          _ ≤ η * 1 + 1 := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact Real.abs_cos_le_one _
          _ = η + 1 := by ring
      rw [div_eq_mul_inv, div_eq_mul_inv]
      calc Real.exp (-η * y) * |-η * Real.sin y - Real.cos y| * (1 + η ^ 2)⁻¹
          ≤ Real.exp (-η * y) * (η + 1) * (1 + η ^ 2)⁻¹ := by
            gcongr
        _ = Real.exp (-η * y) * ((η + 1) * (1 + η ^ 2)⁻¹) := by ring
    have hb0c := hb0.mul_const ((η + 1) / (1 + η ^ 2))
    rw [zero_mul] at hb0c
    exact squeeze_zero_norm hbound hb0c
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x)
      (Set.Ioi 0) := integrableOn_exp_mul_sin_Ioi_xv3a η hη
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hb
  rw [h]
  simp [Real.sin_zero, Real.cos_zero]
  ring

private lemma dirichlet_hasDerivAt_xv3a (η₀ : ℝ) (hη₀ : 0 < η₀) :
    HasDerivAt (fun η : ℝ => ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x)
      (-1 / (1 + η₀ ^ 2)) η₀ := by
  have hs : Set.Ioi (η₀ / 2) ∈ nhds η₀ := Ioi_mem_nhds (by linarith)
  have hF_meas : ∀ᶠ η in nhds η₀,
      MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    filter_upwards with η
    exact (by fun_prop : Measurable fun x : ℝ => Real.exp (-η * x) * Real.sin x / x)
      |>.aestronglyMeasurable.restrict
  have hF_int : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-η₀ * x) * Real.sin x / x)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    have hbound := integrableOn_exp_mul_Ioi (show (-η₀ : ℝ) < 0 by linarith) 0
    have hmeas : MeasureTheory.AEStronglyMeasurable
        (fun x : ℝ => Real.exp (-η₀ * x) * Real.sin x / x)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
      (by fun_prop : Measurable fun x : ℝ => Real.exp (-η₀ * x) * Real.sin x / x)
        |>.aestronglyMeasurable.restrict
    refine MeasureTheory.Integrable.mono' hbound hmeas ?_
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := hx
    have hsin : |Real.sin x| ≤ x := by
      have h := Real.abs_sin_le_abs (x := x)
      rwa [abs_of_pos hx0] at h
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos hx0, mul_div_assoc]
    calc Real.exp (-η₀ * x) * (|Real.sin x| / x) ≤ Real.exp (-η₀ * x) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsin hx0.le) (Real.exp_nonneg _)
      _ = Real.exp (-η₀ * x) := mul_one _
  have hF'_meas : MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ => -Real.exp (-η₀ * x) * Real.sin x)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    (by fun_prop : Measurable fun x : ℝ => -Real.exp (-η₀ * x) * Real.sin x)
      |>.aestronglyMeasurable.restrict
  have h_bound : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), ∀ η ∈ Set.Ioi (η₀ / 2),
      ‖(-Real.exp (-η * x) * Real.sin x)‖ ≤ Real.exp (-(η₀ / 2) * x) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
    intro η hη
    have hx0 : (0:ℝ) < x := hx
    have hηη : η₀ / 2 ≤ η := le_of_lt hη
    have hle : Real.exp (-η * x) ≤ Real.exp (-(η₀ / 2) * x) := by
      apply Real.exp_le_exp.2
      nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-η * x) * |Real.sin x| ≤ Real.exp (-η * x) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (Real.exp_nonneg _)
      _ ≤ Real.exp (-(η₀ / 2) * x) := by rw [mul_one]; exact hle
  have h_bound_int : MeasureTheory.Integrable
      (fun x : ℝ => Real.exp (-(η₀ / 2) * x))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (show -(η₀ / 2) < 0 by linarith) 0
  have h_diff : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), ∀ η ∈ Set.Ioi (η₀ / 2),
      HasDerivAt (fun η : ℝ => Real.exp (-η * x) * Real.sin x / x)
        (-Real.exp (-η * x) * Real.sin x) η := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
    intro η hη
    have hx0 : (0:ℝ) < x := hx
    have h1 : HasDerivAt (fun η : ℝ => Real.exp (-η * x)) (-x * Real.exp (-η * x)) η := by
      have hc : HasDerivAt (fun η : ℝ => -x * η) (-x) η := by
        simpa using (hasDerivAt_id η).const_mul (-x)
      have h := (Real.hasDerivAt_exp (-x * η)).comp η hc
      have e : (fun η : ℝ => Real.exp (-η * x)) = Real.exp ∘ (fun η : ℝ => -x * η) := by
        funext η
        simp [Function.comp_apply, mul_comm]
      rw [e]
      convert h using 1
      ring_nf
    have h2 : HasDerivAt (fun η : ℝ => Real.exp (-η * x) * (Real.sin x / x))
        (-x * Real.exp (-η * x) * (Real.sin x / x)) η := h1.mul_const (Real.sin x / x)
    have h3 : -x * Real.exp (-η * x) * (Real.sin x / x) = -Real.exp (-η * x) * Real.sin x := by
      field_simp
    rw [h3] at h2
    exact h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by ext η; ring))
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound h_bound_int h_diff
  have h4 : (∫ x, (-Real.exp (-η₀ * x) * Real.sin x) ∂(MeasureTheory.volume.restrict (Set.Ioi 0)))
      = -1 / (1 + η₀ ^ 2) := by
    have h := integral_exp_mul_sin_Ioi_xv3a η₀ hη₀
    have h2 : (∫ x, (-Real.exp (-η₀ * x) * Real.sin x)
        ∂(MeasureTheory.volume.restrict (Set.Ioi 0)))
        = -(∫ x, (Real.exp (-η₀ * x) * Real.sin x)
            ∂(MeasureTheory.volume.restrict (Set.Ioi 0))) := by
      rw [← MeasureTheory.integral_neg]
      congr 1
      ext x
      ring
    rw [h2]
    rw [h]
    ring_nf
  rwa [h4] at hder

private lemma dirichlet_Ioi_xv3a (η : ℝ) (hη : 0 < η) :
    ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x = Real.pi / 2 - Real.arctan η := by
  have hderiv : ∀ x ∈ Set.Ici η,
      HasDerivAt (fun t : ℝ => ∫ y in Set.Ioi (0 : ℝ), Real.exp (-t * y) * Real.sin y / y)
        (-1 / (1 + x ^ 2)) x := fun x hx =>
    dirichlet_hasDerivAt_xv3a x (hη.trans_le (Set.mem_Ici.mp hx))
  have hint : MeasureTheory.IntegrableOn (fun x : ℝ => -1 / (1 + x ^ 2)) (Set.Ioi η) := by
    have h := integrable_inv_one_add_sq.integrableOn (s := Set.Ioi η)
    refine h.neg.congr_fun (fun x hx => ?_) measurableSet_Ioi
    show -(1 + x ^ 2)⁻¹ = -1 / (1 + x ^ 2)
    rw [div_eq_inv_mul]
    ring
  have hf : Filter.Tendsto
      (fun t : ℝ => ∫ x in Set.Ioi 0, Real.exp (-t * x) * Real.sin x / x)
      Filter.atTop (nhds 0) := by
    have hb : ∀ t : ℝ, 1 ≤ t →
        ‖∫ x in Set.Ioi 0, Real.exp (-t * x) * Real.sin x / x‖ ≤ 1 / t := by
      intro t ht
      have htpos : (0:ℝ) < t := zero_lt_one.trans_le ht
      have hbound := integrableOn_exp_mul_Ioi (show (-t : ℝ) < 0 by linarith) 0
      have hboundf : MeasureTheory.IntegrableOn
          (fun x : ℝ => |Real.exp (-t * x) * Real.sin x / x|) (Set.Ioi 0) := by
        have hmeas : MeasureTheory.AEStronglyMeasurable
            (fun x : ℝ => |Real.exp (-t * x) * Real.sin x / x|)
            (MeasureTheory.volume.restrict (Set.Ioi 0)) :=
          ((by fun_prop : Measurable fun x : ℝ => Real.exp (-t * x) * Real.sin x / x)
            |>.abs.aestronglyMeasurable).restrict
        refine MeasureTheory.Integrable.mono' hbound hmeas ?_
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
        have hx0 : (0:ℝ) < x := hx
        have hsin : |Real.sin x| ≤ x := by
          have h := Real.abs_sin_le_abs (x := x)
          rwa [abs_of_pos hx0] at h
        rw [Real.norm_eq_abs, abs_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos hx0, mul_div_assoc]
        calc Real.exp (-t * x) * (|Real.sin x| / x) ≤ Real.exp (-t * x) * 1 :=
              mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsin hx0.le) (Real.exp_nonneg _)
          _ = Real.exp (-t * x) := mul_one _
      have h2 : ∀ x : ℝ, |Real.exp (-t * x) * Real.sin x / x| ≤ Real.exp (-t * x) := by
        intro x
        rcases eq_or_ne x 0 with rfl | hx
        · simp [Real.sin_zero]
        · rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), mul_div_assoc]
          have hsin : |Real.sin x| ≤ |x| := Real.abs_sin_le_abs (x := x)
          have hxpos : 0 < |x| := abs_pos.mpr hx
          calc Real.exp (-t * x) * (|Real.sin x| / |x|) ≤ Real.exp (-t * x) * 1 := by
                gcongr
                exact div_le_one_of_le₀ hsin hxpos.le
            _ = Real.exp (-t * x) := mul_one _
      calc ‖∫ x in Set.Ioi 0, Real.exp (-t * x) * Real.sin x / x‖
          ≤ ∫ x in Set.Ioi 0, |Real.exp (-t * x) * Real.sin x / x| :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.Ioi 0, Real.exp (-t * x) := MeasureTheory.setIntegral_mono hboundf hbound h2
        _ = 1 / t := by
            have h4 := integral_exp_mul_Ioi (show (-t : ℝ) < 0 by linarith) 0
            rw [mul_zero, Real.exp_zero] at h4
            rw [h4]
            field_simp [ne_of_gt htpos]
    have hb0 : Filter.Tendsto (fun t : ℝ => 1 / t) Filter.atTop (nhds 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0))
    refine squeeze_zero_norm' ?_ hb0
    filter_upwards [Filter.Ioi_mem_atTop 1] with t ht
    exact hb t (le_of_lt ht)
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hf
  have h3 : (∫ x in Set.Ioi η, -1 / (1 + x ^ 2)) = -(∫ x in Set.Ioi η, 1 / (1 + x ^ 2)) := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    ext x
    ring
  have h2 : ∫ x in Set.Ioi η, -1 / (1 + x ^ 2) = -(Real.pi / 2 - Real.arctan η) := by
    rw [h3, show (∫ x in Set.Ioi η, 1 / (1 + x ^ 2)) = Real.pi / 2 - Real.arctan η from by
      simp only [one_div]; exact integral_Ioi_inv_one_add_sq (i := η)]
  rw [h2] at h
  have hF : ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x = Real.pi / 2 - Real.arctan η := by
    linarith [h]
  exact hF

open intervalIntegral MeasureTheory

theorem sin_int_bound_xv3a {A R : ℝ} (hA : 0 < A) (hAR : A ≤ R) :
    |∫ x in A..R, Real.sin x / x| ≤ 2 / A := by
  have huI : Set.uIcc A R = Set.Icc A R := Set.uIcc_of_le hAR
  have hx0I : ∀ x ∈ Set.Icc A R, x ≠ 0 := by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1)
  have hx0 : ∀ x ∈ Set.uIcc A R, x ≠ 0 := fun x hx => hx0I x (huI ▸ hx)
  have hu : ∀ x ∈ Set.uIcc A R, HasDerivAt (fun x : ℝ => (x : ℝ)⁻¹) (-1 / x ^ 2) x := by
    intro x hx
    exact (hasDerivAt_id x).inv (hx0I x (huI ▸ hx))
  have hv : ∀ x ∈ Set.uIcc A R, HasDerivAt (-Real.cos) (Real.sin x) x := by
    intro x hx
    simpa using (Real.hasDerivAt_cos x).neg
  have hu' : IntervalIntegrable (fun x : ℝ => -1 / x ^ 2) volume A R := by
    have h : ContinuousOn (fun x : ℝ => -1 / x ^ 2) (Set.uIcc A R) := by
      intro x hx
      rw [huI] at hx
      have hxlt := lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1
      have h1 : ContinuousAt (fun x : ℝ => -(1:ℝ) / x ^ 2) x :=
        continuousAt_const.neg.div (ContinuousAt.pow (continuousAt_id' x) 2) (pow_ne_zero 2 (ne_of_gt hxlt))
      exact h1.continuousWithinAt
    exact h.intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => Real.sin x) volume A R :=
    ContinuousOn.intervalIntegrable (Real.continuous_sin.continuousOn.mono (Set.subset_univ _))
  have hbp : ∫ x in A..R, (x : ℝ)⁻¹ * Real.sin x
      = R⁻¹ * -Real.cos R - A⁻¹ * -Real.cos A - ∫ x in A..R, (-1 / x ^ 2) * -Real.cos x :=
    integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have e3 : ∫ x in A..R, Real.sin x / x = ∫ x in A..R, (x : ℝ)⁻¹ * Real.sin x := by
    have he : (fun x : ℝ => Real.sin x / x) = fun x => (x : ℝ)⁻¹ * Real.sin x := by
      funext x
      rw [div_eq_mul_inv, mul_comm]
    rw [he]
  have hmain : ∫ x in A..R, Real.sin x / x
      = -R⁻¹ * Real.cos R + A⁻¹ * Real.cos A - ∫ x in A..R, -1 / x ^ 2 * -Real.cos x := by
    rw [e3, hbp]
    ring
  have hint1 : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) volume A R := by
    have h : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.uIcc A R) := by
      intro x hx
      rw [huI] at hx
      have hxlt := lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1
      have h1 : ContinuousAt (fun x : ℝ => (1:ℝ) / x ^ 2) x :=
        continuousAt_const.div (ContinuousAt.pow (continuousAt_id' x) 2) (pow_ne_zero 2 (ne_of_gt hxlt))
      exact h1.continuousWithinAt
    exact h.intervalIntegrable
  have hpow : ∫ x in A..R, (1 / x ^ 2) = 1 / A - 1 / R := by
    have h3 : ∀ x ∈ Set.uIcc A R, HasDerivAt (fun x : ℝ => -(x : ℝ)⁻¹) (1 / x ^ 2) x := by
      intro x hx
      have h2 : HasDerivAt (fun x : ℝ => (x : ℝ)) 1 x := hasDerivAt_id x
      have h3' : HasDerivAt (fun x : ℝ => (x : ℝ)⁻¹) (-1 / x ^ 2) x := h2.inv (hx0I x (huI ▸ hx))
      have h4 : HasDerivAt (fun x : ℝ => -(x : ℝ)⁻¹) (-(-1 / x ^ 2)) x := h3'.neg
      have e : (-(-1 / x ^ 2)) = 1 / x ^ 2 := by ring
      rwa [e] at h4
    rw [integral_eq_sub_of_hasDerivAt h3 hint1, one_div, one_div]
    ring
  rw [hmain]
  have hbound1 : |-R⁻¹ * Real.cos R + A⁻¹ * Real.cos A| ≤ 1 / A + 1 / R := by
    have cR : |Real.cos R| ≤ 1 := Real.abs_cos_le_one R
    have cA : |Real.cos A| ≤ 1 := Real.abs_cos_le_one A
    have h1 : |-R⁻¹ * Real.cos R| ≤ 1 / R := by
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hA hAR))]
      calc R⁻¹ * |Real.cos R| ≤ R⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left cR (inv_nonneg.mpr (lt_of_lt_of_le hA hAR).le)
        _ = 1 / R := by rw [div_eq_inv_mul, mul_one]
    have h2 : |A⁻¹ * Real.cos A| ≤ 1 / A := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hA)]
      calc A⁻¹ * |Real.cos A| ≤ A⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left cA (inv_nonneg.mpr hA.le)
        _ = 1 / A := by rw [div_eq_inv_mul, mul_one]
    calc |-R⁻¹ * Real.cos R + A⁻¹ * Real.cos A|
        ≤ |-R⁻¹ * Real.cos R| + |A⁻¹ * Real.cos A| := abs_add_le _ _
      _ ≤ 1 / R + 1 / A := add_le_add h1 h2
      _ = 1 / A + 1 / R := by ring
  have hbound2 : |∫ x in A..R, -1 / x ^ 2 * -Real.cos x| ≤ ∫ x in A..R, 1 / x ^ 2 := by
    have hnorm : ‖∫ x in A..R, -1 / x ^ 2 * -Real.cos x‖
        ≤ ∫ x in A..R, ‖(-1 / x ^ 2 * -Real.cos x)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hAR
    have hconv : ∀ x ∈ Set.Icc A R, ‖(-1 / x ^ 2 * -Real.cos x)‖ ≤ 1 / x ^ 2 := by
      intro x hx
      have hxlt : (0:ℝ) < x := lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1
      have hx2 : (0:ℝ) < x ^ 2 := pow_pos hxlt 2
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hx2, abs_neg]
      have cR : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      calc (1 / x ^ 2) * |Real.cos x| ≤ (1 / x ^ 2) * 1 := mul_le_mul_of_nonneg_left cR (by positivity)
        _ = 1 / x ^ 2 := by ring
    have hint2 : IntervalIntegrable (fun x : ℝ => ‖(-1 / x ^ 2 * -Real.cos x)‖) volume A R := by
      have h : ContinuousOn (fun x : ℝ => ‖(-1 / x ^ 2 * -Real.cos x)‖) (Set.uIcc A R) := by
        intro x hx
        rw [huI] at hx
        have hxlt := lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1
        have h1 : ContinuousAt (fun x : ℝ => ‖(-1 / x ^ 2 * -Real.cos x)‖) x := by
          have h2 : ContinuousAt (fun x : ℝ => -(1:ℝ) / x ^ 2 * -Real.cos x) x := by
            have h3 : ContinuousAt (fun x : ℝ => -(1:ℝ) / x ^ 2) x :=
              continuousAt_const.neg.div (ContinuousAt.pow (continuousAt_id' x) 2)
                (pow_ne_zero 2 (ne_of_gt hxlt))
            exact h3.mul Real.continuous_cos.continuousAt.neg
          exact h2.norm
        exact h1.continuousWithinAt
      exact h.intervalIntegrable
    have h3 := intervalIntegral.integral_mono_on hAR hint2 hint1 hconv
    calc |∫ x in A..R, -1 / x ^ 2 * -Real.cos x|
        = ‖∫ x in A..R, -1 / x ^ 2 * -Real.cos x‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ x in A..R, ‖(-1 / x ^ 2 * -Real.cos x)‖ := hnorm
      _ ≤ ∫ x in A..R, 1 / x ^ 2 := h3
  calc |-R⁻¹ * Real.cos R + A⁻¹ * Real.cos A - ∫ x in A..R, -1 / x ^ 2 * -Real.cos x|
      ≤ |-R⁻¹ * Real.cos R + A⁻¹ * Real.cos A| + |∫ x in A..R, -1 / x ^ 2 * -Real.cos x| :=
        abs_sub _ _
    _ ≤ (1 / A + 1 / R) + (1 / A - 1 / R) := add_le_add hbound1 (hbound2.trans_eq hpow)
    _ = 2 / A := by ring

open intervalIntegral MeasureTheory

theorem exp_sin_int_bound_xv3a {A R : ℝ} (hA : 0 < A) (hAR : A ≤ R) {η : ℝ} (hη : 0 < η) :
    |∫ x in A..R, Real.exp (-η * x) * Real.sin x / x| ≤ 2 * Real.exp (-η * A) / A := by
  have huI : Set.uIcc A R = Set.Icc A R := Set.uIcc_of_le hAR
  have hx0I : ∀ x ∈ Set.Icc A R, x ≠ 0 := by
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1)
  have hx0 : ∀ x ∈ Set.uIcc A R, x ≠ 0 := fun x hx => hx0I x (huI ▸ hx)
  have hxpos : ∀ x ∈ Set.uIcc A R, (0:ℝ) < x := by
    intro x hx
    exact lt_of_lt_of_le hA (Set.mem_Icc.mp (huI ▸ hx)).1
  have hg' : ∀ x ∈ Set.uIcc A R,
      HasDerivAt (fun x : ℝ => Real.exp (-η * x) / x)
        (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) x := by
    intro x hx
    have hxlt := hxpos x hx
    have h1 : HasDerivAt (fun y : ℝ => -η * y) (-η) x := by
      simpa using (hasDerivAt_id' x).const_mul (-η)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-η * y)) (Real.exp (-η * x) * -η) x := h1.exp
    have h3 := h2.div (hasDerivAt_id' x) (ne_of_gt hxlt)
    have hfun : (fun y => Real.exp (-η * y)) / (fun y => y) = (fun x : ℝ => Real.exp (-η * x) / x) := by
      ext x
      rfl
    rw [hfun, mul_one] at h3
    exact h3
  have hgneg : ∀ x ∈ Set.uIcc A R,
      ((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2 ≤ 0 := by
    intro x hx
    have hxlt := hxpos x hx
    have hnum : (Real.exp (-η * x) * -η) * x - Real.exp (-η * x) ≤ 0 := by
      have h5 : (Real.exp (-η * x) * -η) * x - Real.exp (-η * x) * 1
          = -(Real.exp (-η * x) * (η * x + 1)) := by ring
      have h6 : (Real.exp (-η * x) * -η) * x - Real.exp (-η * x)
          = -(Real.exp (-η * x) * (η * x + 1)) := by ring
      rw [h6]
      have hxpos' : (0:ℝ) < η * x := mul_pos hη hxlt
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) (by linarith))
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hv : ∀ x ∈ Set.uIcc A R, HasDerivAt (-Real.cos) (Real.sin x) x := by
    intro x hx
    simpa using (Real.hasDerivAt_cos x).neg
  have hdecr : IntervalIntegrable (fun x : ℝ => ((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) volume A R := by
    have h : ContinuousOn (fun x : ℝ => ((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) (Set.uIcc A R) := by
      intro x hx
      have hxlt := hxpos x hx
      have h1 : ContinuousAt (fun y : ℝ => ((Real.exp (-η * y) * -η) * y - Real.exp (-η * y)) / y ^ 2) x := by
        have e1 : ContinuousAt (fun y : ℝ => Real.exp (-η * y)) x :=
          (Real.continuous_exp.comp ((continuous_const).mul continuous_id)).continuousAt
        have e2 : ContinuousAt (fun y : ℝ => (Real.exp (-η * y) * -η) * y - Real.exp (-η * y)) x :=
          ((e1.mul continuousAt_const).mul continuousAt_id).sub e1
        exact e2.div (ContinuousAt.pow (continuousAt_id' x) 2) (pow_ne_zero 2 (ne_of_gt hxlt))
      exact h1.continuousWithinAt
    exact h.intervalIntegrable
  have hv' : IntervalIntegrable (fun x : ℝ => Real.sin x) volume A R :=
    ContinuousOn.intervalIntegrable (Real.continuous_sin.continuousOn.mono (Set.subset_univ _))
  have hbp : ∫ x in A..R, Real.exp (-η * x) / x * Real.sin x
      = (Real.exp (-η * R) / R) * -Real.cos R - (Real.exp (-η * A) / A) * -Real.cos A
        - ∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x :=
    integral_mul_deriv_eq_deriv_mul hg' hv hdecr hv'
  have e3 : ∫ x in A..R, Real.exp (-η * x) * Real.sin x / x = ∫ x in A..R, Real.exp (-η * x) / x * Real.sin x := by
    have he : (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x)
        = (fun x => Real.exp (-η * x) / x * Real.sin x) := by
      funext x
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [he]
  have hmain : ∫ x in A..R, Real.exp (-η * x) * Real.sin x / x
      = -(Real.exp (-η * R) / R) * Real.cos R + (Real.exp (-η * A) / A) * Real.cos A
        - ∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x := by
    rw [e3, hbp]
    ring
  have hpow : ∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2)
      = Real.exp (-η * R) / R - Real.exp (-η * A) / A :=
    integral_eq_sub_of_hasDerivAt hg' hdecr
  rw [hmain]
  have hcos : ∀ x : ℝ, |Real.cos x| ≤ 1 := Real.abs_cos_le_one
  have hgA : (0:ℝ) ≤ Real.exp (-η * A) / A := div_nonneg (Real.exp_nonneg _) hA.le
  have hgB : (0:ℝ) ≤ Real.exp (-η * R) / R := div_nonneg (Real.exp_nonneg _) (le_of_lt (lt_of_lt_of_le hA hAR))
  have hbound1 : |-(Real.exp (-η * R) / R) * Real.cos R + (Real.exp (-η * A) / A) * Real.cos A|
      ≤ Real.exp (-η * A) / A + Real.exp (-η * R) / R := by
    have h1 : |-(Real.exp (-η * R) / R) * Real.cos R| ≤ Real.exp (-η * R) / R := by
      rw [abs_mul, abs_neg, abs_of_nonneg hgB]
      calc (Real.exp (-η * R) / R) * |Real.cos R| ≤ (Real.exp (-η * R) / R) * 1 :=
            mul_le_mul_of_nonneg_left (hcos R) hgB
        _ = Real.exp (-η * R) / R := by ring
    have h2 : |(Real.exp (-η * A) / A) * Real.cos A| ≤ Real.exp (-η * A) / A := by
      rw [abs_mul, abs_of_nonneg hgA]
      calc (Real.exp (-η * A) / A) * |Real.cos A| ≤ (Real.exp (-η * A) / A) * 1 :=
            mul_le_mul_of_nonneg_left (hcos A) hgA
        _ = Real.exp (-η * A) / A := by ring
    calc |-(Real.exp (-η * R) / R) * Real.cos R + (Real.exp (-η * A) / A) * Real.cos A|
        ≤ |-(Real.exp (-η * R) / R) * Real.cos R| + |(Real.exp (-η * A) / A) * Real.cos A| := abs_add_le _ _
      _ ≤ Real.exp (-η * R) / R + Real.exp (-η * A) / A := add_le_add h1 h2
      _ = Real.exp (-η * A) / A + Real.exp (-η * R) / R := by ring
  have hnormint : IntervalIntegrable (fun x : ℝ => ‖(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖) volume A R := by
    have h : ContinuousOn (fun x : ℝ => ‖(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖) (Set.uIcc A R) := by
      intro x hx
      have hxlt := hxpos x hx
      have h1 : ContinuousAt (fun y : ℝ => ‖(((Real.exp (-η * y) * -η) * y - Real.exp (-η * y)) / y ^ 2) * -Real.cos y‖) x := by
        have e1 : ContinuousAt (fun y : ℝ => Real.exp (-η * y)) x :=
          (Real.continuous_exp.comp ((continuous_const).mul continuous_id)).continuousAt
        have e2 : ContinuousAt (fun y : ℝ => (Real.exp (-η * y) * -η) * y - Real.exp (-η * y)) x :=
          ((e1.mul continuousAt_const).mul continuousAt_id).sub e1
        have e3 : ContinuousAt (fun y : ℝ => ((Real.exp (-η * y) * -η) * y - Real.exp (-η * y)) / y ^ 2) x :=
          e2.div (ContinuousAt.pow (continuousAt_id' x) 2) (pow_ne_zero 2 (ne_of_gt hxlt))
        exact (e3.mul Real.continuous_cos.continuousAt.neg).norm
      exact h1.continuousWithinAt
    exact h.intervalIntegrable
  have hbound2 : |∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x|
      ≤ Real.exp (-η * A) / A - Real.exp (-η * R) / R := by
    have hnorm : ‖∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖
        ≤ ∫ x in A..R, ‖(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hAR
    have hconv : ∀ x ∈ Set.Icc A R,
        ‖(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖
          ≤ -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) := by
      intro x hx
      have hxlt : (0:ℝ) < x := lt_of_lt_of_le hA (Set.mem_Icc.mp hx).1
      have hg4 : ((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2 ≤ 0 := by
        have hxI : x ∈ Set.uIcc A R := huI ▸ hx
        exact hgneg x hxI
      have hcR : |Real.cos x| ≤ 1 := hcos x
      have hgn : |((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2|
          = -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) := abs_of_nonpos hg4
      rw [Real.norm_eq_abs, abs_mul, abs_neg, hgn]
      have h5 : 0 ≤ -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) := neg_nonneg.mpr hg4
      calc (-(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2)) * |Real.cos x|
          ≤ (-(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hcR h5
        _ = -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) := by ring
    have hintneg : IntervalIntegrable (fun x : ℝ => -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2)) volume A R :=
      hdecr.neg
    have h3 := intervalIntegral.integral_mono_on hAR hnormint hintneg hconv
    have h6 : ∫ x in A..R, -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2)
        = -(Real.exp (-η * R) / R - Real.exp (-η * A) / A) := by
      rw [intervalIntegral.integral_neg, hpow]
    calc |∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x|
        = ‖∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ x in A..R, ‖(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x‖ := hnorm
      _ ≤ ∫ x in A..R, -(((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) := h3
      _ = Real.exp (-η * A) / A - Real.exp (-η * R) / R := by rw [h6]; ring
  calc |-(Real.exp (-η * R) / R) * Real.cos R + (Real.exp (-η * A) / A) * Real.cos A
        - ∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x|
      ≤ |-(Real.exp (-η * R) / R) * Real.cos R + (Real.exp (-η * A) / A) * Real.cos A|
        + |∫ x in A..R, (((Real.exp (-η * x) * -η) * x - Real.exp (-η * x)) / x ^ 2) * -Real.cos x| :=
        abs_sub _ _
    _ ≤ (Real.exp (-η * A) / A + Real.exp (-η * R) / R) + (Real.exp (-η * A) / A - Real.exp (-η * R) / R) :=
        add_le_add hbound1 hbound2
    _ = 2 * Real.exp (-η * A) / A := by ring

variable {η : ℝ}

theorem integrableOn_exp_sin_div_xv3a (hη : 0 < η) :
    IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioi 0) volume := by
  have hbound : IntegrableOn (fun x : ℝ => Real.exp (-η * x)) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-η * x)) (Set.Ioi 0) volume := by
      have h2 := integrableOn_exp_mul_Ioi (show (-η : ℝ) < 0 by linarith) 0
      apply h2.congr_fun _ measurableSet_Ioi
      intro x hx
      simp [mul_comm, mul_neg]
    exact h1
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x)
      (volume.restrict (Set.Ioi 0)) :=
    ((by fun_prop : Measurable fun x : ℝ => Real.exp (-η * x) * Real.sin x / x)
      |>.aestronglyMeasurable).restrict
  refine MeasureTheory.Integrable.mono' hbound hmeas ?_
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx0 : (0:ℝ) < x := hx
  have hsin : |Real.sin x| ≤ x := by
    have h := Real.abs_sin_le_abs (x := x)
    rwa [abs_of_pos hx0] at h
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hx0,
    mul_div_assoc]
  calc Real.exp (-η * x) * (|Real.sin x| / x) ≤ Real.exp (-η * x) * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsin hx0.le) (Real.exp_nonneg _)
    _ = Real.exp (-η * x) := mul_one _

theorem integrableOn_sin_div_xv3a (a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ => Real.sin x / x) (Set.Ioc a b) volume := by
  apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top (C := 1) _ _
  · exact ((by fun_prop : Measurable fun x : ℝ => Real.sin x / x) |>.aestronglyMeasurable).restrict
  · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [abs_div]
      exact div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _)

private lemma si_tendsto_xv3a :
    Filter.Tendsto (fun R => ∫ x in (0)..R, Real.sin x / x) Filter.atTop (nhds (Real.pi / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε'0 : (0:ℝ) < min ε 1 := lt_min hε zero_lt_one
  set ε' := min ε 1 with hε'def
  have hεle : ε' ≤ ε := min_le_left _ _
  have hε1 : ε' ≤ 1 := min_le_right _ _
  set A : ℝ := 16 / ε' with hAdef
  have hApos : 0 < A := by rw [hAdef]; positivity
  have hA16 : A = 16 / ε' := rfl
  set η : ℝ := ε' ^ 3 / 2048 with hηdef
  have hηpos : 0 < η := by rw [hηdef]; positivity
  filter_upwards [Filter.eventually_ge_atTop A] with R hR
  have hRpos : (0:ℝ) < R := lt_of_lt_of_le hApos hR
  have hR0 : (0:ℝ) ≤ R := hRpos.le
  have hint_sinc : ∀ a b : ℝ, a ≤ b → IntegrableOn (fun x : ℝ => Real.sin x / x) (Set.Ioc a b) volume :=
    fun a b hab => integrableOn_sin_div_xv3a a b hab
  have hint_exp : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioi 0) volume :=
    integrableOn_exp_sin_div_xv3a hηpos
  have hint_expAR : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioc A R) volume :=
    hint_exp.mono_set ((Set.Ioc_subset_Ioi_self).trans (Set.Ioi_subset_Ioi hApos.le))
  have hint_exp0A : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioc 0 A) volume :=
    hint_exp.mono_set Set.Ioc_subset_Ioi_self
  have hint_expIoiR : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioi R) volume :=
    hint_exp.mono_set (Set.Ioi_subset_Ioi hR0)
  have hsR : ∫ x in Set.Ioc 0 R, Real.sin x / x
      = (∫ x in Set.Ioc 0 A, Real.sin x / x) + ∫ x in Set.Ioc A R, Real.sin x / x := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (le_of_lt hApos) hR]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_sinc 0 A hApos.le) (hint_sinc A R hR)
  have hfR : ∫ x in Set.Ioc 0 R, Real.exp (-η * x) * Real.sin x / x
      = (∫ x in Set.Ioc 0 A, Real.exp (-η * x) * Real.sin x / x)
        + ∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (le_of_lt hApos) hR]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint_exp0A hint_expAR
  have hf0 : ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x
      = (∫ x in Set.Ioc 0 R, Real.exp (-η * x) * Real.sin x / x)
        + ∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR0]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_exp.mono_set Set.Ioc_subset_Ioi_self) hint_expIoiR
  have hFη : ∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x = Real.pi / 2 - Real.arctan η :=
    dirichlet_Ioi_xv3a η hηpos
  have hsAB : |∫ x in Set.Ioc A R, Real.sin x / x| ≤ 2 / A := by
    rw [← intervalIntegral.integral_of_le hR]
    exact sin_int_bound_xv3a hApos hR
  have hfAB : |∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x| ≤ 2 * Real.exp (-η * A) / A := by
    rw [← intervalIntegral.integral_of_le hR]
    exact exp_sin_int_bound_xv3a hApos hR hηpos
  have hT2 : |∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x| ≤ 4 / A := by
    have hf1 : IntegrableOn (fun x : ℝ => Real.sin x / x) (Set.Ioc A R) volume := hint_sinc A R hR
    have hf2 : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioc A R) volume := hint_expAR
    have hsub : ∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x
        = (∫ x in Set.Ioc A R, Real.sin x / x) - (∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x) :=
      MeasureTheory.integral_sub hf1 hf2
    rw [hsub]
    have h5 : Real.exp (-η * A) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [hηpos.le, hApos.le])
    have h6 : 2 * Real.exp (-η * A) / A ≤ 2 / A := by
      rw [div_le_div_iff_of_pos_right hApos]
      nlinarith
    calc |(∫ x in Set.Ioc A R, Real.sin x / x) - (∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x)|
        ≤ |∫ x in Set.Ioc A R, Real.sin x / x| + |∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x| :=
          abs_sub _ _
      _ ≤ 2 / A + 2 / A := add_le_add hsAB (le_trans hfAB h6)
      _ = 4 / A := by ring
  have hT1 : |∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x| ≤ η * A ^ 2 := by
    have hf1 : IntegrableOn (fun x : ℝ => Real.sin x / x) (Set.Ioc 0 A) volume := hint_sinc 0 A hApos.le
    have hf2 : IntegrableOn (fun x : ℝ => Real.exp (-η * x) * Real.sin x / x) (Set.Ioc 0 A) volume := hint_exp0A
    have hsub : ∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x
        = (∫ x in Set.Ioc 0 A, Real.sin x / x) - (∫ x in Set.Ioc 0 A, Real.exp (-η * x) * Real.sin x / x) :=
      MeasureTheory.integral_sub hf1 hf2
    have hconv : ∀ x ∈ Set.Ioc 0 A, ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖ ≤ η * A := by
      intro x hx
      have hx0 : (0:ℝ) < x := (Set.mem_Ioc.mp hx).1
      have hxle : x ≤ A := (Set.mem_Ioc.mp hx).2
      have hsin1 : |Real.sin x / x| ≤ 1 := by
        rw [abs_div]
        exact div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _)
      have hnn : 0 ≤ 1 - Real.exp (-η * x) := by
        have h2 : Real.exp (-η * x) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by nlinarith [hηpos.le, hx0.le])
        linarith
      have h1ex : 1 - Real.exp (-η * x) ≤ η * x := by
        have h2 := Real.add_one_le_exp (-(η * x))
        have h3 : -(η * x) = -η * x := by ring
        rw [h3] at h2
        linarith
      have e : Real.sin x / x - Real.exp (-η * x) * Real.sin x / x
          = (1 - Real.exp (-η * x)) * (Real.sin x / x) := by ring
      calc ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖
          = ‖(1 - Real.exp (-η * x)) * (Real.sin x / x)‖ := by rw [e]
        _ = (1 - Real.exp (-η * x)) * |Real.sin x / x| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
        _ ≤ (1 - Real.exp (-η * x)) * 1 := mul_le_mul_of_nonneg_left hsin1 hnn
        _ = 1 - Real.exp (-η * x) := by ring
        _ ≤ η * x := h1ex
        _ ≤ η * A := by
            have h3 : η * x ≤ η * A := mul_le_mul_of_nonneg_left hxle hηpos.le
            linarith
    have hmeas : AEStronglyMeasurable (fun x : ℝ => ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖)
        (volume.restrict (Set.Ioc 0 A)) :=
      ((by fun_prop : Measurable fun x : ℝ => ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖)
        |>.aestronglyMeasurable).restrict
    have hfin : volume (Set.Ioc 0 A) < ⊤ := measure_Ioc_lt_top
    have hfbound : IntegrableOn (fun x : ℝ => ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖)
        (Set.Ioc 0 A) volume :=
      MeasureTheory.IntegrableOn.of_bound hfin hmeas (η * A) (by
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with x hx
        simpa only [norm_norm] using hconv x hx)
    have hmono : ∫ x in Set.Ioc 0 A, ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖
        ≤ η * A * A := by
      have hint_const : IntegrableOn (fun _ : ℝ => (η * A : ℝ)) (Set.Ioc 0 A) volume :=
        integrableOn_const (μ := volume) (ne_of_lt (measure_Ioc_lt_top (μ := volume) (a := 0) (b := A)))
      have h := MeasureTheory.setIntegral_mono_on hfbound hint_const measurableSet_Ioc hconv
      rw [MeasureTheory.setIntegral_const, show volume.real (Set.Ioc 0 A) = A from by
        rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hApos.le]), sub_zero],
        smul_eq_mul, mul_comm A (η * A)] at h
      exact h
    calc |∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x|
        = ‖∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ x in Set.Ioc 0 A, ‖Real.sin x / x - Real.exp (-η * x) * Real.sin x / x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ η * A * A := hmono
      _ = η * A ^ 2 := by ring
  have hT3 : |∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x| ≤ 2 * Real.exp (-η * R) / R := by
    have hT : Filter.Tendsto (fun T => ∫ x in R..T, Real.exp (-η * x) * Real.sin x / x) Filter.atTop
        (nhds (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x)) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi R hint_expIoiR Filter.tendsto_id
    have hb : ∀ᶠ T in Filter.atTop,
        |∫ x in R..T, Real.exp (-η * x) * Real.sin x / x| ≤ 2 * Real.exp (-η * R) / R := by
      filter_upwards [Filter.eventually_ge_atTop R] with T hT'
      exact exp_sin_int_bound_xv3a hRpos hT' hηpos
    exact le_of_tendsto hT.abs hb
  -- final assembly
  have hRie : ∫ x in (0:ℝ)..R, Real.sin x / x = ∫ x in Set.Ioc 0 R, Real.sin x / x :=
    intervalIntegral.integral_of_le hR0
  have e : Real.pi / 2
      = ((∫ x in Set.Ioc 0 A, Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x))
        + (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x) + Real.arctan η := by
    have hFsum : (∫ x in Set.Ioi 0, Real.exp (-η * x) * Real.sin x / x)
        = ((∫ x in Set.Ioc 0 A, Real.exp (-η * x) * Real.sin x / x)
          + (∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x))
          + (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x) := by
      rw [hf0, hfR]
    rw [← hFsum, hFη]
    ring
  have e' : ((∫ x in Set.Ioc 0 A, Real.sin x / x) + (∫ x in Set.Ioc A R, Real.sin x / x))
      - ((∫ x in Set.Ioc 0 A, Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x) + Real.arctan η)
      = ((∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        - (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x) - Real.arctan η) := by
    have h1 := (MeasureTheory.integral_sub (hint_sinc 0 A hApos.le) hint_exp0A).symm
    have h2 := (MeasureTheory.integral_sub (hint_sinc A R hR) hint_expAR).symm
    rw [← h1, ← h2]
    ring
  have habs : |((∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        - (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x) - Real.arctan η)|
        ≤ η * A ^ 2 + 4 / A + 2 * Real.exp (-η * R) / R + Real.arctan η := by
    have h4 : |Real.arctan η| = Real.arctan η := abs_of_nonneg (Real.arctan_nonneg.mpr hηpos.le)
    have a1 := abs_sub ((∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        - (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x)) (Real.arctan η)
    have a2 := abs_sub ((∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        + (∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x))
        (∫ x in Set.Ioi R, Real.exp (-η * x) * Real.sin x / x)
    have a3 := abs_add_le (∫ x in Set.Ioc 0 A, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
        (∫ x in Set.Ioc A R, Real.sin x / x - Real.exp (-η * x) * Real.sin x / x)
    rw [h4] at a1
    linarith [a1, a2, a3, hT1, hT2, hT3]
  have hRie : ∫ x in (0:ℝ)..R, Real.sin x / x = ∫ x in Set.Ioc 0 R, Real.sin x / x :=
    intervalIntegral.integral_of_le hR0
  have hfinal : dist (∫ x in (0:ℝ)..R, Real.sin x / x) (Real.pi / 2) < ε := by
    rw [Real.dist_eq, hRie, hsR, e, e']
    have hηv : η * A ^ 2 = ε' / 8 := by rw [hηdef, hAdef]; field_simp; ring
    have h4A : 4 / A = ε' / 4 := by rw [hAdef]; field_simp; ring
    have h2A : 2 / A = ε' / 8 := by rw [hAdef]; field_simp; ring
    have hT3A : 2 * Real.exp (-η * R) / R ≤ ε' / 8 := by
      have h6 : Real.exp (-η * R) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [hηpos.le, hRpos.le])
      have h5 : 2 * Real.exp (-η * R) / R ≤ 2 / R := by
        rw [div_le_div_iff_of_pos_right hRpos]
        nlinarith
      have h2R : (2:ℝ) / R ≤ 2 / A := div_le_div_of_nonneg_left (by norm_num) hApos hR
      rw [h2A] at h2R
      linarith
    have harctan : Real.arctan η ≤ η := Real.arctan_le_self hηpos.le
    have hηle : η ≤ ε' / 512 := by
      rw [hηdef]
      have h2 : ε' ^ 2 ≤ 1 := by
        have h5 : ε' * ε' ≤ 1 * 1 := mul_le_mul hε1 hε1 hε'0.le zero_le_one
        simpa [sq] using h5
      have h4 : ε' ^ 3 ≤ ε' := by
        calc ε' ^ 3 = ε' * ε' ^ 2 := by ring
          _ ≤ ε' * 1 := mul_le_mul_of_nonneg_left h2 hε'0.le
          _ = ε' := mul_one _
      have h5 : ε' ^ 3 * 512 ≤ ε' * 512 := mul_le_mul_of_nonneg_right h4 (by norm_num)
      have h6 : ε' * 512 ≤ ε' * 2048 := by
        apply mul_le_mul_of_nonneg_left (by norm_num) hε'0.le
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith [h5, h6]
    have h6 : η * A ^ 2 + 4 / A + 2 * Real.exp (-η * R) / R + Real.arctan η
        ≤ ε' / 8 + ε' / 4 + ε' / 8 + ε' / 512 := by
      rw [hηv, h4A]
      have h2 : Real.arctan η ≤ ε' / 512 := le_trans harctan hηle
      have hXY : ε' / 8 + ε' / 4 + 2 * Real.exp (-η * R) / R ≤ ε' / 8 + ε' / 4 + ε' / 8 :=
        add_le_add (le_refl _) hT3A
      exact add_le_add hXY h2
    have hupper : η * A ^ 2 + 4 / A + 2 * Real.exp (-η * R) / R + Real.arctan η ≤ (257 / 512) * ε' := by
      have h7 : ε' / 8 + ε' / 4 + ε' / 8 + ε' / 512 = (257 / 512 : ℝ) * ε' := by ring
      rwa [h7] at h6
    have hlt : (257 / 512 : ℝ) * ε' < ε := by
      have h1 : (257 / 512 : ℝ) * ε' < ε' := by
        have h8 : (0:ℝ) < ε' := hε'0
        have h9 : (1 - 257 / 512 : ℝ) * ε' > 0 := by positivity
        linarith
      exact lt_of_lt_of_le h1 hεle
    linarith [habs, hupper, hlt]
  exact hfinal

private lemma integrableOn_sq_sin_div_xv3a (a b : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun u : ℝ => (Real.sin u / u)^2) (Set.Ioc a b) volume := by
  apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top (C := 1) _ _
  · exact ((by fun_prop : Measurable fun u : ℝ => (Real.sin u / u)^2) |>.aestronglyMeasurable).restrict
  · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [abs_pow, abs_div]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _)) 2 |>.trans_eq (one_pow 2)

private lemma int_sq_sinc_byparts_xv3a {T : ℝ} (hT : 0 < T) :
    ∀ δ : ℝ, 0 < δ → δ ≤ T →
      ∫ u in δ..T, (Real.sin u / u)^2
        = (∫ v in (0:ℝ)..2 * T, Real.sin v / v) - (∫ v in (0:ℝ)..2 * δ, Real.sin v / v)
          + (Real.sin δ)^2 / δ - (Real.sin T)^2 / T := by
  intro δ hδ hδT
  have huI : Set.uIcc δ T = Set.Icc δ T := Set.uIcc_of_le hδT
  have hx0 : ∀ x ∈ Set.uIcc δ T, x ≠ 0 := by
    intro x hx
    rw [huI] at hx
    exact ne_of_gt (lt_of_lt_of_le hδ (Set.mem_Icc.mp hx).1)
  have hu : ∀ x ∈ Set.uIcc δ T,
      HasDerivAt (fun u : ℝ => Real.sin u * Real.sin u)
        (Real.cos x * Real.sin x + Real.sin x * Real.cos x) x :=
    fun x _ => (Real.hasDerivAt_sin x).mul (Real.hasDerivAt_sin x)
  have hv : ∀ x ∈ Set.uIcc δ T, HasDerivAt (-(fun u : ℝ => u⁻¹)) (1 / x ^ 2) x := by
    intro x hx
    have hxlt := lt_of_lt_of_le hδ (Set.mem_Icc.mp (huI ▸ hx)).1
    have h1 : HasDerivAt (fun u : ℝ => u⁻¹) (-1 / x ^ 2) x := (hasDerivAt_id' x).inv (ne_of_gt hxlt)
    have h2 := h1.neg
    have e : (-(-1 / x ^ 2)) = (1 / x ^ 2) := by ring
    rwa [e] at h2
  have hu' : IntervalIntegrable
      (fun x : ℝ => Real.cos x * Real.sin x + Real.sin x * Real.cos x) volume δ T :=
    ContinuousOn.intervalIntegrable
      (((Real.continuous_cos.mul Real.continuous_sin).add (Real.continuous_sin.mul Real.continuous_cos)).continuousOn.mono
        (Set.subset_univ (Set.uIcc δ T)))
  have hv' : IntervalIntegrable (fun x : ℝ => 1 / x ^ 2) volume δ T := by
    have h : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.uIcc δ T) := by
      intro x hx
      rw [huI] at hx
      have hxlt := lt_of_lt_of_le hδ (Set.mem_Icc.mp hx).1
      have h1 : ContinuousAt (fun y : ℝ => (1:ℝ) / y ^ 2) x :=
        continuousAt_const.div (ContinuousAt.pow (continuousAt_id' x) 2) (pow_ne_zero 2 (ne_of_gt hxlt))
      exact h1.continuousWithinAt
    exact h.intervalIntegrable
  have hbp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have e0 : ∫ u in δ..T, (Real.sin u / u)^2 = ∫ u in δ..T, (Real.sin u * Real.sin u) * (1 / u ^ 2) := by
    apply intervalIntegral.integral_congr
    intro u _
    show (Real.sin u / u)^2 = Real.sin u * Real.sin u * (1 / u ^ 2)
    rw [div_pow, pow_two]
    ring
  have hsin2 : ∀ x : ℝ, 2 * Real.sin x * Real.cos x = Real.sin (2 * x) := fun x => by
    rw [Real.sin_two_mul]
  rw [e0, hbp]
  have hsub : ∫ x in δ..T, (Real.cos x * Real.sin x + Real.sin x * Real.cos x) * (-(fun u : ℝ => u⁻¹)) x
      = ∫ x in δ..T, -(Real.sin (2 * x)) * x⁻¹ := by
    apply intervalIntegral.integral_congr
    intro x _
    show (Real.cos x * Real.sin x + Real.sin x * Real.cos x) * -(x⁻¹) = -Real.sin (2 * x) * x⁻¹
    rw [← hsin2 x]
    ring
  rw [hsub]
  have e2 : ∫ x in δ..T, -(Real.sin (2 * x)) * x⁻¹ = -(∫ x in δ..T, Real.sin (2 * x) * x⁻¹) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x _
    show -(Real.sin (2 * x)) * x⁻¹ = -(Real.sin (2 * x) * x⁻¹)
    ring
  rw [e2, sub_neg_eq_add]
  have e3 : ∫ x in δ..T, Real.sin (2 * x) * x⁻¹ = ∫ v in 2 * δ..2 * T, Real.sin v / v := by
    have h4 := intervalIntegral.integral_comp_mul_left (f := fun v => Real.sin v / v) (a := δ) (b := T)
      (c := 2) (by norm_num)
    have e4 : (fun x => Real.sin (2 * x) * x⁻¹) = fun x => 2 * ((fun v => Real.sin v / v) (2 * x)) := by
      funext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · field_simp
    rw [e4, intervalIntegral.integral_const_mul, h4]
    rw [smul_eq_mul]
    ring
  rw [e3]
  have e5 : ∫ v in 2 * δ..2 * T, Real.sin v / v
      = (∫ v in (0:ℝ)..2 * T, Real.sin v / v) - (∫ v in (0:ℝ)..2 * δ, Real.sin v / v) := by
    have h5 : (0:ℝ) < 2 * δ := by positivity
    have h6 : 2 * δ ≤ 2 * T := by nlinarith
    have hsin1 : ∀ x : ℝ, |Real.sin x / x| ≤ 1 := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · rw [abs_div]
        exact div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _)
    have hint_sinc : IntegrableOn (fun v : ℝ => Real.sin v / v) (Set.Ioc 0 (2 * δ)) volume := by
      apply MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top (C := 1) _ _
      · exact ((by fun_prop : Measurable fun v : ℝ => Real.sin v / v) |>.aestronglyMeasurable).restrict
      · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs]
        exact hsin1 x
    have h7 : IntervalIntegrable (fun v : ℝ => Real.sin v / v) volume 0 (2 * δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le h5.le).mpr hint_sinc
    have h8 : IntervalIntegrable (fun v : ℝ => Real.sin v / v) volume (2 * δ) (2 * T) := by
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le h6] at hx
      exact ne_of_gt (lt_of_lt_of_le h5 (Set.mem_Icc.mp hx).1)
    have h9 := intervalIntegral.integral_add_adjacent_intervals h7 h8
    linarith
  rw [e5]
  simp only [Pi.neg_apply]
  ring

private lemma int_sq_sinc_eq_xv3a {T : ℝ} (hT : 0 < T) :
    ∫ u in (0:ℝ)..T, (Real.sin u / u)^2
      = (∫ v in (0:ℝ)..2 * T, Real.sin v / v) - (Real.sin T)^2 / T := by
  have hb : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), 0 < δ ∧ δ ≤ T := by
    have hb1 : Set.Ioi (0:ℝ) ∩ Set.Iio T ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds hT)
    filter_upwards [hb1] with δ hδ
    exact ⟨hδ.1, le_of_lt hδ.2⟩
  have hsin1 : ∀ x : ℝ, |(Real.sin x / x)^2| ≤ 1 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [abs_pow, abs_div]
      exact pow_le_pow_left₀ (by positivity)
        (div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _)) 2 |>.trans_eq (one_pow 2)
  have hbound : ∀ δ : ℝ, 0 < δ → |∫ u in (0:ℝ)..δ, (Real.sin u / u)^2| ≤ δ := by
    intro δ hδ
    have hint1 : IntervalIntegrable (fun u : ℝ => (Real.sin u / u)^2) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr (integrableOn_sq_sin_div_xv3a 0 δ hδ.le)
    have hint2 : IntervalIntegrable (fun u : ℝ => |(Real.sin u / u)^2|) volume 0 δ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr
        ((integrableOn_sq_sin_div_xv3a 0 δ hδ.le).norm)
    have hintc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 δ :=
      ContinuousOn.intervalIntegrable_of_Icc hδ.le continuousOn_const
    calc |∫ u in (0:ℝ)..δ, (Real.sin u / u)^2|
        ≤ ∫ u in (0:ℝ)..δ, |(Real.sin u / u)^2| := by
          have h2 : ‖∫ u in (0:ℝ)..δ, (Real.sin u / u)^2‖ ≤ ∫ u in (0:ℝ)..δ, ‖(Real.sin u / u)^2‖ :=
            intervalIntegral.norm_integral_le_integral_norm hδ.le
          simpa only [Real.norm_eq_abs] using h2
      _ ≤ ∫ u in (0:ℝ)..δ, 1 :=
          intervalIntegral.integral_mono_on hδ.le hint2 hintc (fun x hx => hsin1 x)
      _ = δ := by simp
  have hδ0 : Filter.Tendsto (fun δ : ℝ => δ) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) :=
    (continuousAt_id' (0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have h0 : Filter.Tendsto (fun δ => ∫ u in (0:ℝ)..δ, (Real.sin u / u)^2)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) :=
    squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hbound δ (Set.mem_Ioi.mp hδ)) hδ0
  have hb2 : ∀ δ : ℝ, 0 < δ → |∫ v in (0:ℝ)..2 * δ, Real.sin v / v| ≤ 2 * δ := by
    intro δ hδ
    have h2 : IntegrableOn (fun v : ℝ => Real.sin v / v) (Set.Ioc 0 (2 * δ)) volume :=
      integrableOn_sin_div_xv3a 0 (2 * δ) (by positivity)
    have hint1 : IntervalIntegrable (fun v : ℝ => Real.sin v / v) volume 0 (2 * δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h2
    have hint2 : IntervalIntegrable (fun v : ℝ => |Real.sin v / v|) volume 0 (2 * δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr (h2.norm)
    have hintc : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 (2 * δ) :=
      ContinuousOn.intervalIntegrable_of_Icc (by positivity) continuousOn_const
    calc |∫ v in (0:ℝ)..2 * δ, Real.sin v / v|
        ≤ ∫ v in (0:ℝ)..2 * δ, |Real.sin v / v| := by
          have h2 : ‖∫ v in (0:ℝ)..2 * δ, Real.sin v / v‖ ≤ ∫ v in (0:ℝ)..2 * δ, ‖Real.sin v / v‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity : (0:ℝ) ≤ 2 * δ)
          simpa only [Real.norm_eq_abs] using h2
      _ ≤ ∫ v in (0:ℝ)..2 * δ, 1 :=
          intervalIntegral.integral_mono_on (by positivity) hint2 hintc (fun x hx => by
            rw [abs_div]
            exact div_le_one_of_le₀ (Real.abs_sin_le_abs) (abs_nonneg _))
      _ = 2 * δ := by simp
  have hδ2 : Filter.Tendsto (fun δ : ℝ => 2 * δ) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
    have h := Filter.Tendsto.const_mul (2:ℝ) ((continuousAt_id' (0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))
    simpa using h
  have hSi2T : Filter.Tendsto (fun δ => ∫ v in (0:ℝ)..2 * δ, Real.sin v / v)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) :=
    squeeze_zero_norm' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact hb2 δ (Set.mem_Ioi.mp hδ)) hδ2
  have hsin2δ : Filter.Tendsto (fun δ => (Real.sin δ)^2 / δ) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds 0) := by
    apply squeeze_zero_norm' _ hδ0
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := Set.mem_Ioi.mp hδ
    have hsin1' : |Real.sin δ| ≤ δ := by
      have h := Real.abs_sin_le_abs (x := δ)
      rwa [abs_of_pos hδpos] at h
    have h1 : (Real.sin δ)^2 ≤ δ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin1' 2
    calc ‖(Real.sin δ)^2 / δ‖
        = (Real.sin δ)^2 / δ := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ δ ^ 2 / δ := by
          rw [div_le_iff₀ hδpos, div_mul_cancel₀ _ (ne_of_gt hδpos)]
          exact h1
      _ = δ := by field_simp
  have hlim : Filter.Tendsto (fun δ => (∫ v in (0:ℝ)..2 * T, Real.sin v / v)
        - (∫ v in (0:ℝ)..2 * δ, Real.sin v / v) + (Real.sin δ)^2 / δ - (Real.sin T)^2 / T)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds ((∫ v in (0:ℝ)..2 * T, Real.sin v / v) - (Real.sin T)^2 / T)) := by
    have h1 : Filter.Tendsto (fun δ => (∫ v in (0:ℝ)..2 * T, Real.sin v / v)
          - (∫ v in (0:ℝ)..2 * δ, Real.sin v / v)) (nhdsWithin (0:ℝ) (Set.Ioi 0))
        (nhds ((∫ v in (0:ℝ)..2 * T, Real.sin v / v) - 0)) :=
      tendsto_const_nhds.sub hSi2T
    have h2 := h1.add hsin2δ
    have h3 := h2.sub (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => (Real.sin T)^2 / T) (nhdsWithin (0:ℝ) (Set.Ioi 0)) _)
    simpa [sub_zero, add_zero] using h3
  have hlim1 : Filter.Tendsto (fun δ => ∫ u in δ..T, (Real.sin u / u)^2) (nhdsWithin (0:ℝ) (Set.Ioi 0))
      (nhds (∫ u in (0:ℝ)..T, (Real.sin u / u)^2)) := by
    have decomp : ∀ δ : ℝ, 0 < δ → δ ≤ T → ∫ u in δ..T, (Real.sin u / u)^2
        = (∫ u in (0:ℝ)..T, (Real.sin u / u)^2) - (∫ u in (0:ℝ)..δ, (Real.sin u / u)^2) := by
      intro δ hδ hδT
      have hint0 : IntervalIntegrable (fun u : ℝ => (Real.sin u / u)^2) volume 0 δ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr (integrableOn_sq_sin_div_xv3a 0 δ hδ.le)
      have hintδ : IntervalIntegrable (fun u : ℝ => (Real.sin u / u)^2) volume δ T := by
        apply ContinuousOn.intervalIntegrable
        have hne : ∀ x ∈ Set.uIcc δ T, (x : ℝ) ≠ 0 := by
          intro x hx
          rw [Set.uIcc_of_le hδT] at hx
          exact ne_of_gt (lt_of_lt_of_le hδ (Set.mem_Icc.mp hx).1)
        apply ContinuousOn.div Real.continuous_sin.continuousOn continuousOn_id hne |>.pow 2
      have h9 := intervalIntegral.integral_add_adjacent_intervals hint0 hintδ
      linarith
    have hΓ : ∀ᶠ δ in nhdsWithin (0:ℝ) (Set.Ioi 0), ∫ u in δ..T, (Real.sin u / u)^2
        = (∫ u in (0:ℝ)..T, (Real.sin u / u)^2) - (∫ u in (0:ℝ)..δ, (Real.sin u / u)^2) := by
      filter_upwards [hb] with δ hδ
      exact decomp δ hδ.1 hδ.2
    have h1 := (tendsto_const_nhds.sub h0).congr' (Filter.EventuallyEq.symm hΓ)
    simpa [sub_zero] using h1
  have hlim2 : Filter.Tendsto (fun δ => ∫ u in δ..T, (Real.sin u / u)^2) (nhdsWithin (0:ℝ) (Set.Ioi 0))
      (nhds ((∫ v in (0:ℝ)..2 * T, Real.sin v / v) - (Real.sin T)^2 / T)) := by
    apply Filter.Tendsto.congr' _ hlim
    filter_upwards [hb] with δ hδ
    exact (int_sq_sinc_byparts_xv3a hT δ hδ.1 hδ.2).symm
  exact tendsto_nhds_unique hlim1 hlim2

private lemma integral_sq_sinc_tendsto_xv3a :
    Filter.Tendsto (fun T => ∫ u in (0:ℝ)..T, (Real.sin u / u)^2) Filter.atTop (nhds (Real.pi / 2)) := by
  have h1 : Filter.Tendsto (fun T => (∫ v in (0:ℝ)..(2 * T), Real.sin v / v))
      Filter.atTop (nhds (Real.pi / 2)) :=
    si_tendsto_xv3a.comp ((Filter.tendsto_const_mul_atTop_of_pos
      (f := fun x : ℝ => x) (l := Filter.atTop) (by norm_num : (0:ℝ) < 2)).mpr Filter.tendsto_id)
  have h2 : Filter.Tendsto (fun T => (Real.sin T)^2 / T) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun T : ℝ => 1 / T) Filter.atTop (nhds 0) := by
      simpa [one_div] using (tendsto_inv_atTop_zero : Filter.Tendsto (fun T : ℝ => T⁻¹) Filter.atTop (nhds 0))
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h4 : (Real.sin T)^2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one T) 2).trans_eq (one_pow 2)
    exact (div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < T)).mpr h4
  have e : (fun T => (∫ v in (0:ℝ)..(2 * T), Real.sin v / v) - (Real.sin T)^2 / T)
      =ᶠ[Filter.atTop] (fun T => ∫ u in (0:ℝ)..T, (Real.sin u / u)^2) := by
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with T hT
    exact (int_sq_sinc_eq_xv3a (by linarith)).symm
  have h3 := h1.sub h2
  simpa [sub_zero] using Filter.Tendsto.congr' e h3

private lemma int_Ioi_sq_sinc_xv3a :
    ∫ x in Set.Ioi 0, (Real.sin x / x)^2 = Real.pi / 2 := by
  have hint_Ioi : IntegrableOn (fun u : ℝ => (Real.sin u / u)^2) (Set.Ioi 0) volume := by
    have h1 : IntegrableOn (fun u : ℝ => (Real.sin u / u)^2) (Set.Ioc 0 1) volume :=
      integrableOn_sq_sin_div_xv3a 0 1 zero_le_one
    have h2 : IntegrableOn (fun u : ℝ => (Real.sin u / u)^2) (Set.Ioi 1) volume := by
      apply MeasureTheory.Integrable.mono'
        (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one)
        ((by fun_prop : Measurable fun u : ℝ => (Real.sin u / u)^2) |>.aestronglyMeasurable).restrict
      filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hu1 : (1:ℝ) < u := hu
      have hu0 : (0:ℝ) < u := zero_lt_one.trans hu1
      have hsin1 : |Real.sin u| ≤ 1 := Real.abs_sin_le_one _
      have hrpow : u ^ (-2 : ℝ) = 1 / u ^ 2 := by
        rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ u)]
        rw [show (2:ℝ) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [one_div]
      rw [hrpow, Real.norm_eq_abs, abs_pow, abs_div, abs_of_pos hu0, div_pow]
      rw [div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < u ^ 2)]
      calc |Real.sin u| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin1 2
        _ = 1 := by norm_num
    have h3 : Set.Ioi (0:ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [h3]
    exact h1.union h2
  exact tendsto_nhds_unique
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi Filter.tendsto_id)
    integral_sq_sinc_tendsto_xv3a

private lemma int_kfun_tendsto_xv3a :
    Filter.Tendsto (fun R => ∫ x in (0:ℝ)..R, (Real.sin (Real.pi * x) / (Real.pi * x))^2)
      Filter.atTop (nhds (1 / 2)) := by
  have hsub : ∀ R : ℝ, ∫ x in (0:ℝ)..R, (Real.sin (Real.pi * x) / (Real.pi * x))^2
      = (1 / Real.pi) * ∫ v in (0:ℝ)..(Real.pi * R), (Real.sin v / v)^2 := by
    intro R
    have h4 := intervalIntegral.integral_comp_mul_left (f := fun v => (Real.sin v / v)^2)
      (a := 0) (b := R) (c := Real.pi) Real.pi_ne_zero
    rw [h4, smul_eq_mul, mul_zero, one_div]
  have h6 := integral_sq_sinc_tendsto_xv3a.comp
    ((Filter.tendsto_const_mul_atTop_of_pos (f := fun x : ℝ => x) (l := Filter.atTop) Real.pi_pos).mpr Filter.tendsto_id)
  have h7 : Filter.Tendsto (fun R => (1 / Real.pi) * ∫ v in (0:ℝ)..(Real.pi * R), (Real.sin v / v)^2)
      Filter.atTop (nhds ((1 / Real.pi) * (Real.pi / 2))) := h6.const_mul (1 / Real.pi)
  have e : (fun R => (1 / Real.pi) * ∫ v in (0:ℝ)..(Real.pi * R), (Real.sin v / v)^2)
      = fun R => ∫ x in (0:ℝ)..R, (Real.sin (Real.pi * x) / (Real.pi * x))^2 := by
    funext R
    rw [hsub]
  rw [e] at h7
  rw [show (1 / Real.pi) * (Real.pi / 2) = 1 / 2 from by field_simp] at h7
  exact h7



private lemma deriv_pi_cot_pi_xv3a {z : ℂ} (hz : z ∉ Set.range ((↑) : ℤ → ℂ)) :
    deriv (fun x : ℂ => ↑Real.pi * Complex.cot (↑Real.pi * x)) z =
      -(↑Real.pi) ^ 2 / Complex.sin (↑Real.pi * z) ^ 2 := by
  have hpi : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : Complex.sin (↑Real.pi * z) ≠ 0 := by
    intro h
    rw [Complex.sin_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    apply hz
    have h' : z = (k : ℂ) := by
      have hk2 : z * ↑Real.pi = (k : ℂ) * ↑Real.pi := by
        rw [mul_comm z ↑Real.pi, hk]
      exact mul_right_cancel₀ hpi hk2
    exact ⟨k, h'.symm⟩
  have hcfun : HasDerivAt (fun x : ℂ => ↑Real.pi * x) ↑Real.pi z := by
    have h := (hasDerivAt_id z).const_mul (↑Real.pi : ℂ)
    convert h using 1
    · funext y
      rfl
    · ring
  have h1 : HasDerivAt (fun x : ℂ => Complex.cos (↑Real.pi * x))
      (-(↑Real.pi) * Complex.sin (↑Real.pi * z)) z := by
    have h := (Complex.hasDerivAt_cos (↑Real.pi * z)).comp z hcfun
    convert h using 1
    · rfl
    · ring
  have h2 : HasDerivAt (fun x : ℂ => Complex.sin (↑Real.pi * x))
      (↑Real.pi * Complex.cos (↑Real.pi * z)) z := by
    have h := (Complex.hasDerivAt_sin (↑Real.pi * z)).comp z hcfun
    convert h using 1
    · rfl
    · ring
  have h3 := h1.div h2 hsin
  have h3e : HasDerivAt (fun x : ℂ => Complex.cos (↑Real.pi * x) / Complex.sin (↑Real.pi * x))
      (((-(↑Real.pi) * Complex.sin (↑Real.pi * z)) * Complex.sin (↑Real.pi * z) -
          Complex.cos (↑Real.pi * z) * (↑Real.pi * Complex.cos (↑Real.pi * z))) /
          Complex.sin (↑Real.pi * z) ^ 2) z := h3
  have h4 := h3e.const_mul (↑Real.pi : ℂ)
  have h7 := h4.deriv
  have hfun : (fun x : ℂ => ↑Real.pi * Complex.cot (↑Real.pi * x)) =
      fun x : ℂ => ↑Real.pi * (Complex.cos (↑Real.pi * x) / Complex.sin (↑Real.pi * x)) :=
    funext (fun x => by rw [Complex.cot_eq_cos_div_sin])
  rw [hfun, h7]
  have hsinCos : Complex.sin (↑Real.pi * z) ^ 2 + Complex.cos (↑Real.pi * z) ^ 2 = 1 := by
    rw [Complex.sin_sq_add_cos_sq]
  have e : (↑Real.pi : ℂ) * ((-(↑Real.pi) * Complex.sin (↑Real.pi * z) * Complex.sin (↑Real.pi * z) -
            Complex.cos (↑Real.pi * z) * (↑Real.pi * Complex.cos (↑Real.pi * z))) /
            Complex.sin (↑Real.pi * z) ^ 2) =
           ↑Real.pi * (-↑Real.pi * (Complex.sin (↑Real.pi * z) ^ 2 + Complex.cos (↑Real.pi * z) ^ 2)) /
            Complex.sin (↑Real.pi * z) ^ 2 := by
    ring
  rw [e, hsinCos, mul_one]
  ring

noncomputable section
local notation "ℂ_ℤ" => Complex.integerComplement


private lemma summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm_int_xv3a {k : ℕ} (hk : 1 ≤ k) :
    SummableLocallyUniformlyOn (fun n ↦ iteratedDerivWithin k (fun z ↦ cotTerm z n) ℂ_ℤ) ℂ_ℤ := by
  apply SummableLocallyUniformlyOn_of_locally_bounded Complex.isOpen_compl_range_intCast
  intro K hK hKc
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => 0, summable_zero, fun n z hz => (Set.notMem_empty z hz).elim⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  set N : ℕ := ⌈2 * (R + 1)⌉₊ + 1 with hNdef
  have hN : (2 * (R + 1)) ≤ (N : ℝ) := by
    have h := Nat.le_ceil (2 * (R + 1))
    have h2 : (⌈2 * (R + 1)⌉₊ : ℝ) ≤ ((⌈2 * (R + 1)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [hNdef]
    exact h.trans h2
  set S : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ) with hSdef
  have hSne : (Set.Icc (-(N:ℤ)) (N:ℤ)).Nonempty := ⟨0, by simp⟩
  have hSfin : (Set.Icc (-(N:ℤ)) (N:ℤ)).Finite := Set.finite_Icc _ _
  have hpos : ∀ n : ℤ, ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, d ≤ ‖z + (n : ℂ)‖ := by
    intro n
    have hfc : ContinuousOn (fun w : ℂ => ‖w + (n : ℂ)‖) K := by fun_prop
    obtain ⟨d, hdK, hdle⟩ := (hKc.image_of_continuousOn hfc).exists_isLeast (hne.image _)
    obtain ⟨w₀, hw₀K, hw₀d⟩ := hdK
    have hw₀0 : w₀ + (n : ℂ) ≠ 0 := by
      intro h0
      have hmem : w₀ ∈ ℂ_ℤ := hK hw₀K
      rw [Complex.mem_integerComplement_iff] at hmem
      apply hmem
      refine ⟨-n, ?_⟩
      have h1 : (n : ℂ) = -w₀ := by linear_combination h0
      rw [Int.cast_neg, h1, neg_neg]
    have hdpos : 0 < d := by
      rw [← hw₀d]
      exact norm_pos_iff.mpr hw₀0
    exact ⟨d, hdpos, fun z hz => hdle ⟨z, hz, rfl⟩⟩
  choose df hdp hdle using hpos
  obtain ⟨n0, hn0S, hn0min⟩ := Set.exists_min_image _ df hSfin hSne
  set d0 : ℝ := df n0 with hd0def
  have hd0 : 0 < d0 := hdp n0
  have hd0le : ∀ n ∈ S, d0 ≤ df n := by
    intro n hn
    have hScoe : ↑S = Set.Icc (-(N:ℤ)) (N:ℤ) := by rw [hSdef, Finset.coe_Icc]
    have hn' : n ∈ Set.Icc (-(N:ℤ)) (N:ℤ) := hScoe ▸ Finset.mem_coe.mpr hn
    exact hn0min n hn'
  refine ⟨fun n ↦ (2 * Nat.factorial k * (2 / ((n:ℝ) + 1)) ^ (k + 1) : ℝ)
      + (if (n : ℤ) + 1 ∈ S then 2 * Nat.factorial k * (d0⁻¹) ^ (k + 1) else 0), ?_, ?_⟩
  · have hsum1 : Summable fun n : ℕ ↦ 2 * Nat.factorial k * (2 / ((n:ℝ) + 1)) ^ (k + 1) := by
      apply Summable.mul_left
      have hcomp : (fun n : ℕ ↦ (2 / ((n:ℝ) + 1)) ^ (k + 1)) =
          fun n : ℕ ↦ (2:ℝ) ^ (k + 1) * (((n : ℝ) + 1) ^ (k + 1))⁻¹ := by
        funext n
        rw [div_pow, div_eq_mul_inv, mul_comm]
      rw [hcomp]
      apply Summable.mul_left
      have hcast : (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (k + 1))⁻¹) =
          fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)) ^ (k + 1))⁻¹ := by
        funext n
        congr 2
        push_cast
        ring
      rw [hcast]
      have h1 := (summable_nat_add_iff 1 (f := fun m : ℕ ↦ (((m : ℝ) ^ (k + 1))⁻¹))).mpr
      apply h1
      exact (Real.summable_nat_pow_inv (p := k + 1)).mpr (by omega)
    have hsum2 : Summable fun n : ℕ ↦ (if (n : ℤ) + 1 ∈ S then 2 * Nat.factorial k * (d0⁻¹) ^ (k + 1) else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.Icc 0 N)
      intro n hn
      have hn' : n > N := by
        by_contra h'
        push_neg at h'
        exact hn (Finset.mem_Icc.mpr ⟨Nat.zero_le _, h'⟩)
      have hnot : (n : ℤ) + 1 ∉ S := by
        rw [hSdef, Finset.mem_Icc]
        intro h
        have h1 : (n : ℤ) + 1 ≤ (N : ℤ) := h.2
        have h3 : (N : ℤ) < (n : ℤ) := by exact_mod_cast hn'
        omega
      rw [if_neg hnot]
    exact hsum1.add hsum2
  · intro n z hz
    have hz' : z ∈ ℂ_ℤ := hK hz
    have heq := eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hz'
    rw [heq]
    have hm1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hnorm1 : ‖(↑n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
      rw [show (↑n + 1 : ℂ) = (((n + 1 : ℕ) : ℂ)) from by push_cast; rfl]
      rw [Complex.norm_natCast]
      push_cast
      ring
    by_cases hmS : ((n : ℤ) + 1) ∈ S
    · -- small case: bound by d0
      have hmSneg : (-(n : ℤ) - 1) ∈ S := by
        rw [hSdef, Finset.mem_Icc] at hmS ⊢
        push_cast at hmS ⊢
        constructor <;> omega
      have hd0w : d0 ≤ ‖z + (↑n + 1)‖ := by
        have h1 := hd0le ((n : ℤ) + 1) hmS
        have h2 := hdle ((n : ℤ) + 1) z hz
        push_cast at h2
        exact le_trans h1 h2
      have hd0v : d0 ≤ ‖z - (↑n + 1)‖ := by
        rw [sub_eq_add_neg]
        have h1 := hd0le (-(n : ℤ) - 1) hmSneg
        have h2 := hdle (-(n : ℤ) - 1) z hz
        rw [show ((-(n : ℤ) - 1 : ℤ) : ℂ) = -(↑n + 1 : ℂ) by push_cast; ring] at h2
        exact le_trans h1 h2
      have hzpow : ∀ w : ℂ, d0 ≤ ‖w‖ → ‖w ^ (-1 - k : ℤ)‖ ≤ (d0⁻¹) ^ (k + 1) := by
        intro w hw
        rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by norm_cast; omega,
          zpow_neg_coe_of_pos _ (by omega), norm_inv, norm_pow, inv_pow]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hd0.le hw (k + 1))
      have hadd : ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
          ≤ 2 * (d0⁻¹) ^ (k + 1) := by
        calc ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
            ≤ ‖(z + (↑n + 1)) ^ (-1 - k : ℤ)‖ + ‖(z - (↑n + 1)) ^ (-1 - k : ℤ)‖ := norm_add_le _ _
          _ ≤ 2 * (d0⁻¹) ^ (k + 1) := by linarith [hzpow _ hd0w, hzpow _ hd0v]
      rw [Complex.norm_mul, Complex.norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      simp only [if_pos hmS]
      calc (Nat.factorial k : ℝ) * ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
          ≤ (Nat.factorial k : ℝ) * (2 * (d0⁻¹) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ ≤ (2 * Nat.factorial k * (2 / ((n:ℝ) + 1)) ^ (k + 1) : ℝ)
            + 2 * Nat.factorial k * (d0⁻¹) ^ (k + 1) := by
            have h0 : (0 : ℝ) ≤ 2 * Nat.factorial k * (2 / ((n:ℝ) + 1)) ^ (k + 1) := by positivity
            push_cast
            nlinarith [h0]
    · -- large case
      have hmm : (N : ℤ) < (n : ℤ) + 1 := by
        have hmn := hmS
        rw [hSdef, Finset.mem_Icc] at hmn
        push_cast at hmn
        omega
      have hmR : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast hmm
      have hRm : ((n : ℝ) + 1) / 2 ≥ R + 1 := by linarith [hN, hmR]
      have hzR : ‖z‖ ≤ R := hR z hz
      have hw : ((n : ℝ) + 1) / 2 ≤ ‖z + (↑n + 1)‖ := by
        calc ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) - ((n : ℝ) + 1) / 2 := by ring
          _ ≤ ((n : ℝ) + 1) - R := by linarith
          _ ≤ ‖z + (↑n + 1)‖ := by
                rw [← hnorm1]
                calc ‖(↑n + 1 : ℂ)‖ - R ≤ ‖(↑n + 1 : ℂ)‖ - ‖z‖ := by linarith
                  _ ≤ ‖z + (↑n + 1)‖ := by
                        have h2 := norm_sub_norm_le (↑n + 1 : ℂ) (-z)
                        rwa [norm_neg, show ((↑n + 1 : ℂ)) - (-z) = z + (↑n + 1 : ℂ) by ring] at h2
      have hv : ((n : ℝ) + 1) / 2 ≤ ‖z - (↑n + 1)‖ := by
        calc ((n : ℝ) + 1) / 2 = ((n : ℝ) + 1) - ((n : ℝ) + 1) / 2 := by ring
          _ ≤ ((n : ℝ) + 1) - R := by linarith
          _ ≤ ‖z - (↑n + 1)‖ := by
                rw [← hnorm1]
                calc ‖(↑n + 1 : ℂ)‖ - R ≤ ‖(↑n + 1 : ℂ)‖ - ‖z‖ := by linarith
                  _ ≤ ‖z - (↑n + 1)‖ := by
                        have h2 := norm_sub_norm_le (↑n + 1 : ℂ) z
                        rwa [norm_sub_rev] at h2
      have hzpow : ∀ w : ℂ, ((n : ℝ) + 1) / 2 ≤ ‖w‖ → ‖w ^ (-1 - k : ℤ)‖ ≤ (2 / ((n:ℝ) + 1)) ^ (k + 1) := by
        intro w hw
        rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by norm_cast; omega,
          zpow_neg_coe_of_pos _ (by omega), norm_inv, norm_pow, ← inv_pow]
        have hm2 : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by linarith
        have h2 : ‖w‖⁻¹ ≤ (((n : ℝ) + 1) / 2)⁻¹ := inv_anti₀ hm2 hw
        rw [inv_div] at h2
        exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h2 (k + 1)
      have hadd : ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
          ≤ 2 * (2 / ((n:ℝ) + 1)) ^ (k + 1) := by
        calc ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
            ≤ ‖(z + (↑n + 1)) ^ (-1 - k : ℤ)‖ + ‖(z - (↑n + 1)) ^ (-1 - k : ℤ)‖ := norm_add_le _ _
          _ ≤ 2 * (2 / ((n:ℝ) + 1)) ^ (k + 1) := by linarith [hzpow _ hw, hzpow _ hv]
      rw [Complex.norm_mul, Complex.norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast]
      simp only [if_neg hmS]
      calc (Nat.factorial k : ℝ) * ‖(z + (↑n + 1)) ^ (-1 - k : ℤ) + (z - (↑n + 1)) ^ (-1 - k : ℤ)‖
          ≤ (Nat.factorial k : ℝ) * (2 * (2 / ((n:ℝ) + 1)) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = (2 * Nat.factorial k * (2 / ((n:ℝ) + 1)) ^ (k + 1) + 0 : ℝ) := by ring

private lemma differentiableOn_iteratedDerivWithin_cotTerm_int_xv3a (n k : ℕ) :
    DifferentiableOn ℂ (iteratedDerivWithin k (fun z ↦ cotTerm z n) ℂ_ℤ) ℂ_ℤ := by
  suffices DifferentiableOn ℂ (fun z : ℂ ↦ (-1) ^ k * Nat.factorial k *
      ((z + (n + 1)) ^ (-1 - k : ℤ) + (z - (n + 1)) ^ (-1 - k : ℤ))) ℂ_ℤ by
    exact this.congr fun z hz ↦ eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hz
  apply DifferentiableOn.const_mul
  apply DifferentiableOn.add <;> refine DifferentiableOn.zpow (by fun_prop) <| .inl fun x hx ↦ ?_
  · simpa using Complex.integerComplement_add_ne_zero hx (n + 1)
  · have h := Complex.integerComplement_add_ne_zero hx (-(n + 1 : ℤ))
    have h2 : x - (↑n + 1 : ℂ) = x + (↑(-(n + 1 : ℤ))) := by push_cast; ring
    rwa [h2]

private lemma aux_summable_add_xv3a {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    Summable fun (n : ℕ) ↦ (x + (n + 1)) ^ (-1 - k : ℤ) := by
  apply ((summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp
        (EisensteinSeries.linear_right_summable x 1 (k := k + 1) (by omega))).1).congr
  simp [← zpow_neg, sub_eq_add_neg]

private lemma aux_summable_sub_xv3a {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    Summable fun (n : ℕ) ↦ (x - (n + 1)) ^ (-1 - k : ℤ) := by
  apply ((summable_nat_add_iff 1).mpr (summable_int_iff_summable_nat_and_neg.mp
        (EisensteinSeries.linear_right_summable x 1 (k := k + 1) (by omega))).2).congr
  simp [← zpow_neg, sub_eq_add_neg]

private lemma aux_iteratedDeriv_tsum_cotTerm_int_xv3a {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ ℂ_ℤ) :
    (-1) ^ k * (Nat.factorial k) * z ^ (-1 - k : ℤ) +
      iteratedDerivWithin k (fun z ↦ ∑' n : ℕ, cotTerm z n) ℂ_ℤ z =
    (-1) ^ k * Nat.factorial k * ∑' n : ℤ, (z + n) ^ (-1 - k : ℤ) := by
  rw [iteratedDerivWithin_tsum k
    (show IsOpen Complex.integerComplement from Complex.isOpen_compl_range_intCast) hz
    (fun t ht ↦ summable_cotTerm ht)
    (fun l hl hl2 ↦ summableLocallyUniformlyOn_iteratedDerivWithin_cotTerm_int_xv3a hl)
    (fun n l z hl hz ↦ (differentiableOn_iteratedDerivWithin_cotTerm_int_xv3a n l).differentiableAt
      ((show IsOpen Complex.integerComplement from Complex.isOpen_compl_range_intCast).mem_nhds hz))]
  conv =>
    enter [1, 2, 1, n]
    rw [eqOn_iteratedDerivWithin_cotTerm_integerComplement k n hz]
  rw [tsum_of_add_one_of_neg_add_one (by simpa using aux_summable_add_xv3a hk z)
    (by simpa [sub_eq_add_neg] using aux_summable_sub_xv3a hk z),
    tsum_mul_left, Summable.tsum_add (aux_summable_add_xv3a hk z) (aux_summable_sub_xv3a hk z)]
  push_cast
  ring_nf

private lemma cot_series_rep_nat_xv3a (hz : z ∈ ℂ_ℤ) :
    ↑Real.pi * Complex.cot (↑Real.pi * z) - 1 / z = ∑' n : ℕ, cotTerm z n := by
  have h := cot_series_rep hz
  rw [tsum_pnat_eq_tsum_succ (f := fun n ↦ 1 / (z - n) + 1 / (z + n))] at h
  rw [h, add_sub_cancel_left]
  unfold cotTerm
  push_cast
  rfl

private lemma iteratedDerivWithin_cot_pi_mul_sub_inv_int_xv3a {k : ℕ} {z : ℂ}
    (hz : z ∈ ℂ_ℤ) :
    iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x) ℂ_ℤ z =
    (iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x)) ℂ_ℤ z) -
    (-1) ^ k * Nat.factorial k * (z ^ (-1 - k : ℤ)) := by
  have huD : UniqueDiffOn ℂ Complex.integerComplement :=
    (show IsOpen Complex.integerComplement from Complex.isOpen_compl_range_intCast).uniqueDiffOn
  have hlin : ContDiff ℂ (↑k) (fun x : ℂ => ↑Real.pi * x) :=
    contDiff_const.mul contDiff_id
  have hcos : ContDiffWithinAt ℂ (↑k) (fun x : ℂ ↦ Complex.cos (↑Real.pi * x)) ℂ_ℤ z :=
    (Complex.contDiff_cos.comp hlin).contDiffWithinAt
  have hsin : ContDiffWithinAt ℂ (↑k) (fun x : ℂ ↦ Complex.sin (↑Real.pi * x)) ℂ_ℤ z :=
    (Complex.contDiff_sin.comp hlin).contDiffWithinAt
  have hcotfun : ContDiffWithinAt ℂ (↑k) (fun x : ℂ ↦ Complex.cot (↑Real.pi * x)) ℂ_ℤ z := by
    simp only [Complex.cot_eq_cos_div_sin]
    exact ContDiffWithinAt.div hcos hsin (sin_pi_mul_ne_zero hz)
  simp_rw [sub_eq_add_neg]
  have h1 : ContDiffWithinAt ℂ (↑k) (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x)) ℂ_ℤ z :=
    ContDiffWithinAt.mul contDiff_const.contDiffWithinAt hcotfun
  have h2 : ContDiffWithinAt ℂ (↑k) (fun x : ℂ ↦ -(1 / x)) ℂ_ℤ z := by
    simp only [one_div]
    apply ContDiffWithinAt.neg
    exact ContDiffWithinAt.inv (by fun_prop) (Complex.integerComplement.ne_zero hz)
  rw [iteratedDerivWithin_fun_add hz huD h1 h2]
  · simpa [iteratedDerivWithin_fun_neg] using! iteratedDerivWithin_one_div k
      (show IsOpen Complex.integerComplement from Complex.isOpen_compl_range_intCast) hz

private lemma iteratedDerivWithin_cot_sub_inv_eq_add_mul_tsum_int_xv3a {k : ℕ} (hk : 1 ≤ k)
    {z : ℂ} (hz : z ∈ ℂ_ℤ) :
    iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x) ℂ_ℤ z =
    -(-1) ^ k * Nat.factorial k * (z ^ (-1 - k : ℤ)) +
    (-1) ^ k * Nat.factorial k * ∑' n : ℤ, (z + n) ^ (-1 - k : ℤ) := by
  simp only [← aux_iteratedDeriv_tsum_cotTerm_int_xv3a hk hz, one_div, neg_mul, neg_add_cancel_left]
  refine iteratedDerivWithin_congr (fun z hz ↦ ?_) hz
  simpa [cotTerm] using (cot_series_rep_nat_xv3a hz)

private lemma iteratedDerivWithin_cot_pi_mul_int_xv3a {k : ℕ} (hk : 1 ≤ k) {z : ℂ}
    (hz : z ∈ ℂ_ℤ) :
    iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x)) ℂ_ℤ z =
    (-1) ^ k * Nat.factorial k * ∑' n : ℤ, (z + n) ^ (-1 - k : ℤ) := by
  have h0 := iteratedDerivWithin_cot_sub_inv_eq_add_mul_tsum_int_xv3a (k := k) hk hz
  have h1 := iteratedDerivWithin_cot_pi_mul_sub_inv_int_xv3a (k := k) hz
  have h2 : iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x)) ℂ_ℤ z =
      iteratedDerivWithin k (fun x : ℂ ↦ ↑Real.pi * Complex.cot (↑Real.pi * x) - 1 / x) ℂ_ℤ z
      + (-1) ^ k * Nat.factorial k * z ^ (-1 - k : ℤ) := by
    rw [h1]
    ring
  rw [h2, h0]
  ring

private lemma sin_sq_pi_eq_tsum_one_div_sq_int_xv3a {z : ℂ}
    (hz : z ∈ ℂ_ℤ) :
    (↑Real.pi) ^ 2 / Complex.sin (↑Real.pi * z) ^ 2 = ∑' n : ℤ, 1 / (z + n) ^ 2 := by
  have h01 := iteratedDerivWithin_cot_pi_mul_int_xv3a (k := 1) (by norm_num) hz
  have h02 := iteratedDerivWithin_of_isOpen (n := 1)
    (f := fun x : ℂ => ↑Real.pi * Complex.cot (↑Real.pi * x))
    (show IsOpen Complex.integerComplement from Complex.isOpen_compl_range_intCast) hz
  rw [h02, iteratedDeriv_one, deriv_pi_cot_pi_xv3a hz] at h01
  have hpow : ∀ n : ℤ, (z + (n : ℂ)) ^ (-1 - (((1 : ℕ)) : ℤ)) = 1 / (z + (n : ℂ)) ^ 2 := by
    intro n
    rw [show (-1 - (((1 : ℕ)) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num,
      zpow_neg_coe_of_pos _ (by norm_num), one_div]
  rw [tsum_congr hpow] at h01
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, neg_one_mul, neg_div] at h01
  exact neg_inj.mp h01



/-! ### Block E: the entire companion function `BelamComp` -/

private lemma belam_fSinc_diff_xv3a :
    Differentiable ℂ (fun v : ℂ => Complex.sin (Real.pi * v) / Real.pi) := by
  have h : Differentiable ℂ fun v : ℂ => Complex.sin (Real.pi * v) :=
    Complex.differentiable_sin.comp
      ((differentiable_const (Real.pi : ℂ)).mul differentiable_id)
  exact h.div_const _

private lemma differentiable_dslope_pi_xv3a :
    Differentiable ℂ (dslope (fun v : ℂ => Complex.sin (Real.pi * v) / Real.pi) 0) := by
  intro w
  have h := (Complex.differentiableOn_dslope (s := Set.univ)
    (isOpen_univ.mem_nhds (Set.mem_univ 0))).mpr belam_fSinc_diff_xv3a.differentiableOn
  exact (h w (Set.mem_univ w)).differentiableAt (isOpen_univ.mem_nhds (Set.mem_univ w))

private lemma continuous_dslope_pi_xv3a :
    Continuous (dslope (fun v : ℂ => Complex.sin (Real.pi * v) / Real.pi) 0) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · rw [hz]
    exact continuousAt_dslope_same.mpr (belam_fSinc_diff_xv3a 0)
  · exact (continuousAt_dslope_of_ne hz).mpr
      (by fun_prop : ContinuousAt (fun v : ℂ => Complex.sin (Real.pi * v) / Real.pi) z)

private lemma norm_dslope_pi_le_xv3a (v : ℂ) (hv : v ≠ 0) :
    ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖ ≤
      Real.exp (Real.pi * |v.im|) / (Real.pi * ‖v‖) := by
  rw [dslope_of_ne _ hv, slope_def_module, smul_eq_mul]
  simp only [mul_zero, Complex.sin_zero, zero_div, sub_zero, sub_zero]
  have hsin : ‖Complex.sin (Real.pi * v)‖ ≤ Real.exp (Real.pi * |v.im|) := by
    have h2 : ‖Complex.sin (Real.pi * v)‖ ≤ Real.exp |(Real.pi * v).im| := by
      have hcosh : ∀ z : ℂ, ‖Complex.sin z‖ ≤ Real.cosh z.im := by
        intro z
        rw [Complex.sin]
        have hre : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
        have hre2 : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
        have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
          rw [Complex.norm_exp, hre]
        have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
          rw [Complex.norm_exp, hre2]
        calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
            ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
              rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
              gcongr
              exact norm_sub_le _ _
          _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
          _ = Real.cosh z.im := by rw [Real.cosh_eq]
      have hcos : Real.cosh (Real.pi * v).im ≤ Real.exp |(Real.pi * v).im| := by
        rw [Real.cosh_eq]
        have e1 : Real.exp (Real.pi * v).im ≤ Real.exp |(Real.pi * v).im| :=
          Real.exp_le_exp.mpr (le_abs_self _)
        have e2 : Real.exp (-(Real.pi * v).im) ≤ Real.exp |(Real.pi * v).im| :=
          Real.exp_le_exp.mpr (neg_le_abs _)
        calc (Real.exp (Real.pi * v).im + Real.exp (-(Real.pi * v).im)) / 2
            ≤ (Real.exp |(Real.pi * v).im| + Real.exp |(Real.pi * v).im|) / 2 := by gcongr
          _ = Real.exp |(Real.pi * v).im| := by ring
      exact (hcosh _).trans hcos
    have him : (Real.pi * v).im = Real.pi * v.im := by simp [Complex.mul_im]
    rw [him] at h2
    have habs : |Real.pi * v.im| = Real.pi * |v.im| := by
      rw [abs_mul, abs_of_nonneg (le_of_lt Real.pi_pos)]
    rwa [habs] at h2
  have hne : (0:ℝ) < Real.pi * ‖v‖ := by positivity
  calc ‖v⁻¹ * (Complex.sin (Real.pi * v) / Real.pi)‖
      = ‖Complex.sin (Real.pi * v)‖ / (Real.pi * ‖v‖) := by
        rw [norm_mul, norm_div, norm_inv]
        have hpi : ‖((Real.pi : ℝ) : ℂ)‖ = Real.pi := by simp
        rw [hpi]
        have hne' : (‖v‖ : ℝ) ≠ 0 := (norm_pos_iff.mpr hv).ne'
        field_simp
    _ ≤ Real.exp (Real.pi * |v.im|) / (Real.pi * ‖v‖) := by gcongr

private lemma belam_compact_bound_xv3a {K : ℝ} (_hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ v : ℂ, ‖v‖ ≤ 3 * K + 2 →
      ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖ ≤ C := by
  have hcont : Continuous (fun v : ℂ => ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖) :=
    continuous_dslope_pi_xv3a.norm
  have hK2 : IsCompact (Metric.closedBall (0 : ℂ) (3 * K + 2)) := isCompact_closedBall _ _
  have hbdd : BddAbove ((fun v : ℂ => ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖) ''
      Metric.closedBall (0 : ℂ) (3 * K + 2)) :=
    IsCompact.bddAbove (hK2.image hcont)
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, fun v hv => hC ?_⟩
  exact ⟨v, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv, rfl⟩

private lemma belam_summable_domination_xv3a {K : ℝ} (hK : 1 ≤ K) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ w : ℂ, ‖w‖ ≤ K →
      ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 (w + ((n + 1 : ℕ) : ℂ))‖ ^ 2 ≤ u n := by
  obtain ⟨C, hC⟩ := belam_compact_bound_xv3a (by linarith : (0:ℝ) ≤ K)
  set u : ℕ → ℝ := fun n =>
    4 * Real.exp (2 * Real.pi * K) / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) +
      (if n ≤ Nat.ceil (2 * K) then C ^ 2 else 0) with hu_def
  refine ⟨u, ?_, ?_⟩
  · apply Summable.add
    · have h2 := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
        |>.comp_injective (f := fun n : ℕ => 1 / (n:ℝ)^2) (i := Nat.succ)
          (fun a b hab => Nat.succ.inj hab)
      convert h2.mul_left (4 * Real.exp (2 * Real.pi * K) / Real.pi ^ 2) using 1
      ext n
      simp only [Function.comp_apply]
      push_cast
      field_simp
    · exact summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (2 * K) + 1))
        (fun n hn => by
          have h1 : Nat.ceil (2 * K) + 1 ≤ n := by
            by_contra hcon
            apply hn
            apply Finset.mem_range.mpr
            omega
          simp only [if_neg (by omega : ¬ n ≤ Nat.ceil (2 * K))])
  · intro n w hw
    have hwK : |w.im| ≤ K := by
      calc |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
        _ ≤ K := hw
    set v : ℂ := w + ((n + 1 : ℕ) : ℂ) with hv_def
    by_cases hn : n ≤ Nat.ceil (2 * K)
    · rw [hu_def]
      simp only [hn, ite_true]
      have hnormv : ‖v‖ ≤ 3 * K + 2 := by
        have h1 : ‖v‖ ≤ ‖w‖ + ‖((n + 1 : ℕ) : ℂ)‖ := norm_add_le _ _
        have h2 : ‖((n + 1 : ℕ) : ℂ)‖ = ((n : ℝ) + 1) := by
          rw [Complex.norm_natCast]
          push_cast
          ring
        have hceil : (n : ℝ) < 2 * K + 1 := by
          have hceil1 : Nat.ceil (2 * K) < 2 * K + 1 := Nat.ceil_lt_add_one (by positivity)
          have hle : (n : ℝ) ≤ Nat.ceil (2 * K) := by exact_mod_cast hn
          linarith
        have h3 : (n : ℝ) + 1 ≤ 2 * K + 2 := by linarith
        rw [h2] at h1
        have hK2 : (K : ℝ) ≤ 3 * K + 2 := by linarith
        linarith
      have hvb := hC v hnormv
      have hu2 : 0 ≤ 4 * Real.exp (2 * Real.pi * K) / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by positivity
      have : ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖ ^ 2 ≤ C ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hvb 2
      linarith
    · -- main range: n > 2K
      have hn' : (2 * K + 2 : ℝ) ≤ (n : ℝ) + 1 := by
        have hceil : (2 * K : ℝ) ≤ ((Nat.ceil (2 * K) : ℕ) : ℝ) := Nat.le_ceil _
        have h1 : ((Nat.ceil (2 * K) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
          have h2 : Nat.ceil (2 * K) + 1 ≤ n := lt_of_not_ge hn
          exact_mod_cast h2
        linarith
      have hv0 : v ≠ 0 := by
        intro hv0
        have hw1 : w = v - ((n + 1 : ℕ) : ℂ) := by rw [hv_def]; ring
        rw [hv0, zero_sub] at hw1
        have hn1 : ‖w‖ = (n : ℝ) + 1 := by
          rw [hw1, norm_neg, Complex.norm_natCast]
          push_cast
          ring
        rw [hn1] at hw
        linarith [hn']
      have hnormv_lb : ((n : ℝ) + 1) / 2 ≤ ‖v‖ := by
        have h1 : ((n + 1 : ℕ) : ℝ) - ‖w‖ ≤ ‖v‖ := by
          have h2 := norm_sub_norm_le ((n + 1 : ℕ) : ℂ) (-w)
          have h3 : ‖(-w : ℂ)‖ = ‖w‖ := norm_neg _
          rw [h3] at h2
          have h4 : ((n + 1 : ℕ) : ℂ) - (-w) = v := by rw [hv_def]; ring
          rw [h4] at h2
          have h5 : ‖((n + 1 : ℕ) : ℂ)‖ = ((n : ℝ) + 1) := by
            rw [Complex.norm_natCast]
            push_cast
            ring
          rw [h5] at h2
          push_cast at h2 ⊢
          linarith [h2]
        have h6 : ((n : ℝ) + 1) / 2 ≤ ((n : ℝ) + 1) - K := by linarith [hn']
        push_cast at h1 ⊢
        linarith [h1, h6, hw]
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hvbA := norm_dslope_pi_le_xv3a v hv0
      have him : |(w + ((n + 1 : ℕ) : ℂ)).im| ≤ K := by
        simp [Complex.add_im]
        linarith [hwK]
      have himv : |v.im| ≤ K := by rw [hv_def]; exact him
      have hvb2 : ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖ ≤
          Real.exp (Real.pi * K) / (Real.pi * ‖v‖) := by
        refine hvbA.trans ?_
        have hle : Real.pi * |v.im| ≤ Real.pi * K :=
          mul_le_mul_of_nonneg_left himv (le_of_lt Real.pi_pos)
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hle)
          (le_of_lt (mul_pos Real.pi_pos hvpos))
      calc ‖dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v‖ ^ 2
          ≤ (Real.exp (Real.pi * K) / (Real.pi * ‖v‖)) ^ 2 := by gcongr
        _ ≤ (Real.exp (Real.pi * K) / (Real.pi * (((n : ℝ) + 1) / 2))) ^ 2 := by
            have hden : Real.pi * (((n : ℝ) + 1) / 2) ≤ Real.pi * ‖v‖ := by
              have := hnormv_lb
              nlinarith [Real.pi_pos]
            have hdenpos : (0:ℝ) < Real.pi * (((n : ℝ) + 1) / 2) := by
              have hnn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
              positivity
            gcongr
        _ = 4 * Real.exp (2 * Real.pi * K) / (Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by
            have e1 : Real.exp (Real.pi * K) ^ 2 = Real.exp (2 * Real.pi * K) := by
              rw [pow_two, ← Real.exp_add, show Real.pi * K + Real.pi * K = 2 * Real.pi * K from by ring]
            have hnn : (0:ℝ) < (n : ℝ) + 1 := by
              have := Nat.cast_nonneg (α := ℝ) n
              linarith
            have hb : (((n : ℝ) + 1) / 2) ^ 2 = ((n : ℝ) + 1) ^ 2 / 4 := by ring
            have hn1 : ((n : ℝ) + 1) ≠ 0 := by
              have hnn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
              intro h; nlinarith
            rw [div_pow, mul_pow, e1, hb]
            field_simp [hn1]
        _ ≤ u n := by
            rw [hu_def]
            simp only [hn, ite_false, add_zero, le_rfl]

private lemma belam_tsum_diffOn_xv3a (z0 : ℂ) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (w + ((n + 1 : ℕ) : ℂ))) ^ 2) (Metric.ball z0 1) := by
  obtain ⟨u, hu, hubd⟩ := belam_summable_domination_xv3a (K := ‖z0‖ + 1) (by have := norm_nonneg z0; linarith)
  apply Complex.differentiableOn_tsum_of_summable_norm hu ?_ Metric.isOpen_ball
  · intro n w hw
    have hw2 : ‖w‖ ≤ ‖z0‖ + 1 := by
      have h1 : ‖w‖ ≤ ‖z0‖ + ‖w - z0‖ := by
        have h2 : z0 + (w - z0) = w := by ring
        have h3 := norm_add_le z0 (w - z0)
        rwa [h2] at h3
      have h3 : ‖w - z0‖ < 1 := by
        have := Metric.mem_ball.mp hw
        rwa [dist_eq_norm] at this
      linarith
    rw [norm_pow]
    exact hubd n w hw2
  · intro n w _
    have hterm : DifferentiableAt ℂ
        (fun w' : ℂ => (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (w' + ((n + 1 : ℕ) : ℂ))) ^ 2) w := by
      apply DifferentiableAt.pow
      exact (differentiable_dslope_pi_xv3a (w + ((n + 1 : ℕ) : ℂ))).comp w
        (differentiableAt_id.add (differentiableAt_const _))
    exact hterm.differentiableWithinAt

private lemma belam_tsum_diffAt_xv3a (z0 : ℂ) :
    DifferentiableAt ℂ
      (fun w : ℂ => ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (w + ((n + 1 : ℕ) : ℂ))) ^ 2) z0 := by
  have h := belam_tsum_diffOn_xv3a z0
  exact h.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))

private lemma differentiable_belam_xv3a :
    Differentiable ℂ
      (fun z : ℂ => 1 + 2 * z * (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2) := by
  intro z
  have hd : DifferentiableAt ℂ
      (fun w : ℂ => dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 w) z :=
    differentiable_dslope_pi_xv3a z
  have h1 : DifferentiableAt ℂ (fun w : ℂ => 2 * w *
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 w) ^ 2) z :=
    ((differentiableAt_const _).mul differentiableAt_id).mul (hd.pow 2)
  have h2 := h1.add_const (1 : ℂ)
  have h3 := belam_tsum_diffAt_xv3a z
  have h4 := h2.sub ((differentiableAt_const (2 : ℂ)).mul h3)
  convert h4 using 1
  ext w
  simp only [Pi.sub_apply, Pi.mul_apply]
  ring

private lemma deriv_fSinc_zero_xv3a :
    deriv (fun v : ℂ => Complex.sin (Real.pi * v) / Real.pi) 0 = 1 := by
  have hpi : HasDerivAt (fun v : ℂ => (Real.pi : ℂ) * v) (Real.pi : ℂ) 0 :=
    hasDerivAt_const_mul _
  have h2 := (Complex.hasDerivAt_sin (↑Real.pi * (0 : ℂ))).comp 0 hpi
  rw [mul_zero, Complex.cos_zero, one_mul] at h2
  have h3 := h2.div_const (Real.pi : ℂ)
  have h4 : (↑Real.pi : ℂ) / (Real.pi : ℂ) = 1 :=
    div_self (by exact_mod_cast Real.pi_ne_zero)
  rw [h4] at h3
  exact h3.deriv

private lemma dslope_pi_of_ne_xv3a {v : ℂ} (hv : v ≠ 0) :
    dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v
      = Complex.sin (Real.pi * v) / (Real.pi * v) := by
  rw [dslope_of_ne _ hv, slope_def_module, smul_eq_mul]
  simp only [mul_zero, Complex.sin_zero, zero_div, sub_zero, sub_zero]
  field_simp

private lemma dslope_pi_zero_xv3a :
    dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 0 = 1 := by
  rw [dslope_same]
  exact deriv_fSinc_zero_xv3a

private lemma dslope_pi_int_of_ne_zero_xv3a {v : ℂ} (hv : v ≠ 0)
    (h : ∃ j : ℤ, v = ((j : ℝ) : ℂ)) :
    dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 v = 0 := by
  obtain ⟨j, rfl⟩ := h
  rw [dslope_pi_of_ne_xv3a hv]
  have hsin : Complex.sin (↑Real.pi * ((j : ℝ) : ℂ)) = 0 := by
    have h1 : (↑Real.pi * ((j : ℝ) : ℂ) : ℂ) = ((Real.pi * (j : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_sin]
    have h2 : Real.sin (Real.pi * (j : ℝ)) = 0 := by
      rw [mul_comm]
      exact Real.sin_int_mul_pi j
    rw [h2]
    simp
  rw [hsin]
  simp

private lemma dslope_pi_int_succ_xv3a (n : ℕ) :
    dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((n + 1 : ℕ) : ℂ) = 0 := by
  apply dslope_pi_int_of_ne_zero_xv3a
  · intro h0
    have : ((n : ℝ) + 1) = 0 := by exact_mod_cast h0
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact ⟨((n : ℤ) + 1), by push_cast; ring⟩


private lemma sin_pi_ofReal_xv3a (x : ℝ) :
    Complex.sin (↑Real.pi * (x : ℂ)) = (Real.sin (Real.pi * x) : ℂ) := by
  rw [show ((↑Real.pi * (x : ℂ)) : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sin]

private lemma bfun_at_int_xv3a (j : ℤ) :
    (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (j : ℝ) = if j = 0 then 1 else ((Int.sign j : ℤ) : ℝ) := by
  dsimp only
  rw [dif_pos ⟨j, rfl⟩]
  by_cases hj : j = 0
  · subst hj
    simp
  · rw [if_neg (by exact_mod_cast hj), if_neg hj]
    have hspec := Classical.choose_spec (⟨j, rfl⟩ : ∃ m : ℤ, ((m : ℝ) = (j : ℝ)))
    have hch : Classical.choose (⟨j, rfl⟩ : ∃ m : ℤ, ((m : ℝ) = (j : ℝ))) = j :=
      Int.cast_injective hspec
    rw [hch]

private lemma belam_ofReal_xv3a (x : ℝ) :
    (1 + 2 * (x : ℂ) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((x : ℝ) : ℂ)) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) =
      ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _)
          (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1
            ((Int.sign (Classical.choose hx) : ℤ) : ℝ))
          (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
            (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) := by
  by_cases hx : ∃ m : ℤ, ((m : ℤ) : ℝ) = x
  · obtain ⟨j, hj⟩ := hx
    subst hj
    rcases lt_trichotomy j 0 with hjneg | rfl | hjpos
    · -- j < 0 : both sides = -1
      have hj0 : j ≠ 0 := by omega
      have hd0' : dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((j : ℝ) : ℂ) = 0 := by
        apply dslope_pi_int_of_ne_zero_xv3a
        · intro h0
          rw [Complex.ofReal_eq_zero] at h0
          exact hj0 (by exact_mod_cast h0)
        · exact ⟨j, by push_cast; ring⟩
      set n₀ : ℕ := Int.toNat (-j - 1) with hn₀def
      have hj1 : (0:ℤ) ≤ -j - 1 := by omega
      have hn₀ : ((n₀ : ℕ) : ℤ) = -j - 1 := by
        rw [hn₀def]
        exact Int.toNat_of_nonneg hj1
      have hvre : (((j : ℝ) : ℂ) + (((n₀ : ℕ) + 1 : ℕ) : ℂ)) = 0 := by
        have h2 : ((((j : ℝ) : ℂ) + (((n₀ : ℕ) + 1 : ℕ) : ℂ)))
            = (((j + ((n₀ : ℤ) + 1) : ℤ) : ℝ) : ℂ) := by push_cast; ring
        rw [h2, show j + ((n₀ : ℤ) + 1) = 0 by omega]
        simp
      have hz0 : ∀ n : ℕ, n ≠ n₀ →
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 = 0 := by
        intro n hn
        have hv2 : (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))
            = (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ) := by push_cast; ring
        have hne : j + ((n : ℤ) + 1) ≠ 0 := by
          intro h0
          have hn2 : (n : ℤ) = -j - 1 := by omega
          have hn3 : (n : ℕ) = n₀ := by
            have h1 : ((n : ℕ) : ℤ) = -j - 1 := by exact_mod_cast hn2
            rw [hn₀def, ← h1]
            exact Int.toNat_natCast _
          exact hn hn3
        rw [hv2]
        rw [dslope_pi_int_of_ne_zero_xv3a (v := (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ))
          (by exact_mod_cast hne : (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ) ≠ 0)
          ⟨j + ((n : ℤ) + 1), by push_cast; ring⟩,
          zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      have hsum : ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 = 1 := by
        rw [tsum_eq_single n₀ hz0, hvre, dslope_pi_zero_xv3a]
        norm_num
      have hLHS : (1 + 2 * ((j : ℝ) : ℂ) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((j : ℝ) : ℂ)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) = -1 := by
        rw [hd0', hsum]
        norm_num
      rw [hLHS, bfun_at_int_xv3a, if_neg hj0, Int.sign_eq_neg_one_of_neg hjneg]
      norm_num
    · -- j = 0 : both sides = 1
      have h0c : ((((0 : ℤ) : ℝ)) : ℂ) = (0 : ℂ) := by norm_num
      rw [h0c] at *
      have hvre : ∀ n : ℕ,
          dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((0 : ℂ) + ((n + 1 : ℕ) : ℂ)) = 0 := by
        intro n
        have h2 : ((0 : ℂ) + ((n + 1 : ℕ) : ℂ)) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [h2]
        exact dslope_pi_int_succ_xv3a n
      have hsum : ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          ((0 : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 = 0 := by
        rw [tsum_congr fun n => by rw [hvre n, zero_pow (by norm_num : (2:ℕ) ≠ 0)], tsum_zero]
      have hLHS : (1 + 2 * (0 : ℂ) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 (0 : ℂ)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((0 : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) = 1 := by
        rw [hsum]
        simp
      rw [hLHS, bfun_at_int_xv3a, if_pos rfl]
      norm_num
    · -- j > 0 : both sides = 1
      have hj0 : j ≠ 0 := by omega
      have hd0' : dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((j : ℝ) : ℂ) = 0 := by
        apply dslope_pi_int_of_ne_zero_xv3a
        · intro h0
          rw [Complex.ofReal_eq_zero] at h0
          exact hj0 (by exact_mod_cast h0)
        · exact ⟨j, by push_cast; ring⟩
      have hz0 : ∀ n : ℕ,
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 = 0 := by
        intro n
        have hv2 : (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))
            = (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ) := by push_cast; ring
        have hne : j + ((n : ℤ) + 1) ≠ 0 := by omega
        rw [hv2]
        rw [dslope_pi_int_of_ne_zero_xv3a (v := (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ))
          (by exact_mod_cast hne : (((j + ((n : ℤ) + 1) : ℤ) : ℝ) : ℂ) ≠ 0)
          ⟨j + ((n : ℤ) + 1), by push_cast; ring⟩,
          zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      have hsum : ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 = 0 := by
        rw [tsum_congr fun n => hz0 n, tsum_zero]
      have hLHS : (1 + 2 * ((j : ℝ) : ℂ) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((j : ℝ) : ℂ)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((j : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) = 1 := by
        rw [hd0', hsum]
        simp
      rw [hLHS, bfun_at_int_xv3a, if_neg hj0, Int.sign_eq_one_of_pos hjpos]
      norm_num
  · -- non-integer x : formula matches
    have hne : (x : ℂ) ≠ 0 := by
      intro h0
      have := Complex.ofReal_eq_zero.mp h0
      exact hx ⟨0, by simpa using this.symm⟩
    have hne' : ∀ n : ℕ, ((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      intro n h0
      have h4 : (((x + (n + 1 : ℕ) : ℝ)) : ℂ) = ((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) := by
        push_cast; ring
      rw [← h4] at h0
      have hn2 : x + ((n + 1 : ℕ) : ℝ) = 0 := Complex.ofReal_eq_zero.mp h0
      refine hx ⟨-((n : ℤ) + 1), ?_⟩
      have : ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n : ℝ) + 1) := by push_cast; ring
      rw [this]
      push_cast at hn2 ⊢
      linarith
    have hterm : ∀ n : ℕ,
        dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))
          = ((-1 : ℂ) ^ (n + 1)) * (Complex.sin (↑Real.pi * (x : ℂ)) / (Real.pi : ℂ))
              / (((x + (n + 1 : ℕ) : ℝ)) : ℂ) := by
      intro n
      rw [dslope_pi_of_ne_xv3a (hne' n)]
      have hv2 : ((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ) = (((x + (n + 1 : ℕ) : ℝ)) : ℂ) := by
        push_cast; ring
      rw [hv2]
      have hsin : Complex.sin (↑Real.pi * (((x + (n + 1 : ℕ) : ℝ)) : ℂ))
          = ((-1 : ℂ) ^ (n + 1)) * Complex.sin (↑Real.pi * (x : ℂ)) := by
        rw [sin_pi_ofReal_xv3a]
        have e : Real.pi * (x + (n + 1 : ℕ) : ℝ) = Real.pi * x + ((n + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [e, Real.sin_add_nat_mul_pi]
        push_cast
        ring
      rw [hsin]
      field_simp
    have hsum : ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((x : ℝ) : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2
        = (Complex.sin (↑Real.pi * (x : ℂ)) / (Real.pi : ℂ)) ^ 2 *
          ∑' n : ℕ, (((x + (n + 1 : ℕ) : ℝ)) : ℂ)⁻¹ ^ 2 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      rw [hterm n]
      have e1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
        rw [← pow_mul, show (n + 1) * 2 = 2 * (n + 1) from by ring, pow_mul]
        norm_num
      rw [div_pow, mul_pow, e1, one_mul, div_eq_mul_inv, ← inv_pow]
    rw [hsum]
    have hds : dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((x : ℝ) : ℂ)
        = Complex.sin (↑Real.pi * (x : ℂ)) / (Real.pi * (x : ℂ)) := dslope_pi_of_ne_xv3a hne
    rw [hds]
    have hxc : (↑Real.pi * (x : ℂ) : ℂ) = ((Real.pi * x : ℝ) : ℂ) := by push_cast; ring
    rw [hxc, ← Complex.ofReal_sin]
    have hq : (∑' n : ℕ, (((x + (n + 1 : ℕ) : ℝ)) : ℂ)⁻¹ ^ 2)
        = ((∑' n : ℕ, (((x + (n + 1 : ℕ) : ℝ)))⁻¹ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      push_cast
      rfl
    rw [hq]
    dsimp only
    rw [dite_eq_right hx]
    push_cast
    field_simp
    ring


/-- BelamComp off the integers equals the raw `B`-formula (dslope = slope there). -/
private lemma belam_eq_formula_xv3a {z : ℂ} (hz : z ∈ ℂ_ℤ) :
    (1 + 2 * z *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2) =
      (1 : ℂ) + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) := by
  have hne0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hne' : ∀ n : ℕ, z + ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    intro n h0
    have h := Complex.integerComplement_add_ne_zero hz ((n + 1 : ℕ) : ℤ)
    have e : z + ((((n + 1 : ℕ) : ℤ)) : ℂ) = z + ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [e] at h
    exact h h0
  have hterm : ∀ n : ℕ,
      dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 (z + ((n + 1 : ℕ) : ℂ))
        = ((-1 : ℂ) ^ (n + 1)) * (Complex.sin (↑Real.pi * z) / ↑Real.pi)
            / (z + ((n + 1 : ℕ) : ℂ)) := by
    intro n
    rw [dslope_pi_of_ne_xv3a (hne' n)]
    have hsin : Complex.sin (↑Real.pi * (z + ((n + 1 : ℕ) : ℂ)))
        = ((-1 : ℂ) ^ (n + 1)) * Complex.sin (↑Real.pi * z) := by
      have e : ↑Real.pi * (z + ((n + 1 : ℕ) : ℂ))
          = ↑Real.pi * z + ((Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.sin_add]
      have hcos : Complex.cos (((Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ)) : ℂ)
          = (-1 : ℂ) ^ (n + 1) := by
        have h3 : Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ)) = (-1 : ℝ) ^ (n + 1) := by
          have h4 := Real.cos_int_mul_pi ((n + 1 : ℕ) : ℤ)
          rw [mul_comm, zpow_natCast,
            show ((↑(n + 1) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h4
          exact h4
        rw [← Complex.ofReal_cos, h3]
        push_cast
        ring
      have hsin0 : Complex.sin (((Real.pi * ((n + 1 : ℕ) : ℝ) : ℝ)) : ℂ) = 0 := by
        have h3 : Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ)) = 0 := by
          have h4 := Real.sin_int_mul_pi ((n + 1 : ℕ) : ℤ)
          rw [mul_comm,
            show ((↑(n + 1) : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h4
          exact h4
        rw [← Complex.ofReal_sin, h3]
        simp
      rw [hcos, hsin0, mul_zero, add_zero, mul_comm]
    rw [hsin]
    field_simp
  have hsum : ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (z + ((n + 1 : ℕ) : ℂ))) ^ 2
        = (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
          ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2 := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hterm n]
    have e1 : ((-1 : ℂ) ^ (n + 1)) ^ 2 = 1 := by
      rw [← pow_mul, show (n + 1) * 2 = 2 * (n + 1) from by ring, pow_mul]
      norm_num
    rw [div_pow, mul_pow, e1, one_mul, div_eq_mul_inv, ← inv_pow]
  rw [dslope_pi_of_ne_xv3a hne0, hsum]
  have hp : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring


/-! ### Block E: the left half-plane limit for the contour -/

private lemma sin_pi_iy_add_int_xv3a (y : ℝ) (k : ℤ) :
    Complex.sin (↑Real.pi * (((y : ℂ) * Complex.I) + (k : ℂ)))
      = (↑((-1 : ℝ) ^ k) * ↑(Real.sinh (Real.pi * y))) * Complex.I := by
  have e1 : (↑Real.pi * (((y : ℂ) * Complex.I) + (k : ℂ)))
      = ↑(Real.pi * y) * Complex.I + ↑(Real.pi * (k : ℝ)) := by push_cast; ring
  rw [e1, Complex.sin_add]
  have h1 : Complex.sin (↑(Real.pi * y) * Complex.I)
      = ↑(Real.sinh (Real.pi * y)) * Complex.I := by
    rw [Complex.sin_mul_I, Complex.ofReal_sinh]
  have h2 : Complex.cos (↑(Real.pi * y) * Complex.I)
      = ↑(Real.cosh (Real.pi * y)) := by
    rw [Complex.cos_mul_I, Complex.ofReal_cosh]
  have h3 : Complex.cos (↑(Real.pi * (k : ℝ))) = ↑(Real.cos (Real.pi * (k : ℝ))) := by
    rw [← Complex.ofReal_cos]
  have h4 : Complex.sin (↑(Real.pi * (k : ℝ))) = ↑(Real.sin (Real.pi * (k : ℝ))) := by
    rw [← Complex.ofReal_sin]
  rw [h1, h2, h3, h4,
    show Real.sin (Real.pi * (k : ℝ)) = 0 from by rw [mul_comm]; exact Real.sin_int_mul_pi k,
    show Real.cos (Real.pi * (k : ℝ)) = (-1 : ℝ) ^ k from by rw [mul_comm]; exact Real.cos_int_mul_pi k]
  push_cast
  ring

private lemma dslope_pi_iy_add_int_sq_xv3a {y : ℝ} (hy : 0 < y) (k : ℤ) :
    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (k : ℂ))) ^ 2
      = -(↑(Real.sinh (Real.pi * y)) ^ 2) /
          ((↑Real.pi) ^ 2 * (((y : ℂ) * Complex.I) + (k : ℂ)) ^ 2) := by
  have hv : ((y : ℂ) * Complex.I) + (k : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact absurd him (by linarith)
  have h1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [neg_one_zpow_eq_ite]
    split_ifs <;> norm_num
  have e : (((↑((-1 : ℝ) ^ k) * ↑(Real.sinh (Real.pi * y))) * Complex.I)) ^ 2
      = -(↑(Real.sinh (Real.pi * y)) ^ 2) := by
    have h2 : (Complex.ofReal ((-1 : ℝ) ^ k)) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, h1, Complex.ofReal_one]
    rw [mul_pow, mul_pow, Complex.I_sq, h2, one_mul, mul_neg_one]
  rw [dslope_pi_of_ne_xv3a hv, sin_pi_iy_add_int_xv3a, div_pow, e, mul_pow]

private lemma belam_norm_term_int_xv3a {y : ℝ} (hy : 0 < y) (k : ℤ) :
    ‖(dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (k : ℂ))) ^ 2‖
      = Real.sinh (Real.pi * y) ^ 2 / (Real.pi ^ 2 * ((k : ℝ) ^ 2 + y ^ 2)) := by
  have hv : ((y : ℂ) * Complex.I) + (k : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact absurd him (by linarith)
  have hnorm : ‖(((y : ℂ) * Complex.I) + (k : ℂ))‖ ^ 2 = (k : ℝ) ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm]
    have h1 : (((y : ℂ) * Complex.I) + (k : ℂ)).re = (k : ℝ) := by simp
    have h2 : (((y : ℂ) * Complex.I) + (k : ℂ)).im = y := by simp
    rw [Complex.normSq_apply, h1, h2]
    ring
  have hsinh : (0:ℝ) < Real.sinh (Real.pi * y) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)
  rw [dslope_pi_iy_add_int_sq_xv3a hy k, norm_div, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hsinh, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, hnorm]

private lemma belam_summable_int_xv3a {y : ℝ} (hy : 0 < y) :
    Summable (fun k : ℤ => (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
      (((y : ℂ) * Complex.I) + (k : ℂ))) ^ 2) := by
  have hbound : ∀ k : ℤ, ‖(dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (k : ℂ))) ^ 2‖
      = (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) * (1 / (((k : ℝ) ^ 2) + y ^ 2)) := by
    intro k
    rw [belam_norm_term_int_xv3a hy k, mul_one_div, div_div]
  have hcomp : Summable (fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
      (1 / ((((n + 1 : ℕ) : ℝ) ^ 2) + y ^ 2))) := by
    have hs := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    have hs2 := (summable_nat_add_iff 1
      (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹)).mpr hs
    have hq' : Summable fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
        ((((n + 1 : ℕ) : ℝ)))⁻¹ ^ 2 := by
      have hmul := hs2.mul_left (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2)
      convert hmul using 1
      ext n
      rw [inv_pow]
    have hc : (0:ℝ) ≤ Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2 :=
      div_nonneg (sq_nonneg _) (pow_nonneg Real.pi_pos.le 2)
    have hkey : ∀ n : ℕ, (0:ℝ) < ((n + 1 : ℕ) : ℝ) := fun n => by
      exact_mod_cast Nat.succ_pos n
    refine Summable.of_nonneg_of_le (g := fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
        (1 / ((((n + 1 : ℕ) : ℝ) ^ 2) + y ^ 2)))
        (f := fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
          ((((n + 1 : ℕ) : ℝ)))⁻¹ ^ 2)
        (fun n => mul_nonneg hc (one_div_nonneg.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))))
        ?_ hq'
    intro n
    have h3 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + y ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg y)
    have hinv : (1 / ((((n + 1 : ℕ) : ℝ) ^ 2) + y ^ 2)) ≤ ((((n + 1 : ℕ) : ℝ)))⁻¹ ^ 2 := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos (hkey n) 2) h3
    exact mul_le_mul_of_nonneg_left hinv hc
  have hpos : Summable fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
      (1 / ((n : ℝ) ^ 2 + y ^ 2)) := by
    have h := (summable_nat_add_iff 1
      (f := fun n : ℕ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
        (1 / ((n : ℝ) ^ 2 + y ^ 2)))).mp ?_
    · exact h
    · exact hcomp
  have hsumm : Summable (fun k : ℤ => (Real.sinh (Real.pi * y) ^ 2 / Real.pi ^ 2) *
      (1 / (((k : ℝ) ^ 2) + y ^ 2))) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hpos, ?_⟩
    convert hpos using 1
    ext n
    push_cast
    ring
  exact Summable.of_norm_bounded hsumm (fun k => le_of_eq (hbound k))

private lemma belam_sum_int_xv3a {y : ℝ} (hy : 0 < y) :
    ∑' n : ℤ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (n : ℂ))) ^ 2 = 1 := by
  have hv : ∀ k : ℤ, ((y : ℂ) * Complex.I) + (k : ℂ) ≠ 0 := by
    intro k h0
    have him := congrArg Complex.im h0
    simp at him
    exact absurd him (by linarith)
  have hz : ((y : ℂ) * Complex.I) ∈ ℂ_ℤ := by
    intro hcls
    obtain ⟨n, hn⟩ := hcls
    have him := congrArg Complex.im hn
    simp at him
    exact absurd him (by linarith)
  have h1 := sin_sq_pi_eq_tsum_one_div_sq_int_xv3a (z := (y : ℂ) * Complex.I) hz
  have hsq : Complex.sin (↑Real.pi * ((y : ℂ) * Complex.I))
      = ↑(Real.sinh (Real.pi * y)) * Complex.I := by
    have e1 : (↑Real.pi * ((y : ℂ) * Complex.I)) = ↑(Real.pi * y) * Complex.I := by push_cast; ring
    rw [e1, Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [hsq] at h1
  have hsin2 : ((↑(Real.sinh (Real.pi * y)) * Complex.I) ^ 2)
      = -(↑(Real.sinh (Real.pi * y) ^ 2)) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow]
    simp
  rw [hsin2] at h1
  have hcongr : ∀ k : ℤ,
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + (k : ℂ))) ^ 2
        = -(↑(Real.sinh (Real.pi * y) ^ 2) / (↑Real.pi * ↑Real.pi)) *
            (1 / (((y : ℂ) * Complex.I) + (k : ℂ)) ^ 2) := by
    intro k
    rw [dslope_pi_iy_add_int_sq_xv3a hy k]
    have hv' : (((y : ℂ) * Complex.I) + (k : ℂ)) ≠ 0 := hv k
    have hpi2 : ((↑Real.pi : ℂ)) ^ 2 ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpi3 : ((↑Real.pi : ℂ) * ↑Real.pi) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp
    push_cast
    ring
  rw [tsum_congr hcongr, tsum_mul_left, ← h1]
  have hsh : (↑(Real.sinh (Real.pi * y) ^ 2) : ℂ) ≠ 0 := by
    have hpos : (0:ℝ) < Real.sinh (Real.pi * y) :=
      Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hy)
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt hpos))
  have hpi : (↑Real.pi * ↑Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [hsh, hpi]



/-- Pointwise limit: the `(m+1)`-shifted tail of the dslope series tends to `1`
as `m → ∞` (through `ℕ`, pointwise in `y > 0`); the shift matches `hfinal`'s indexing. -/
private lemma belam_tsum_tendsto_xv3a {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun m : ℕ =>
      ∑' k : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        ((-(((m + 1 : ℕ) : ℂ))) + (y : ℂ) * Complex.I + ((k + 1 : ℕ) : ℂ))) ^ 2)
      Filter.atTop (nhds 1) := by
  have hf := belam_summable_int_xv3a hy
  have hA : Summable ((fun j : ℤ =>
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (j : ℂ))) ^ 2) ∘ (fun n : ℕ => ((n : ℤ) + 1))) := by
    exact hf.comp_injective (by
      intro a b hab
      simp only [] at hab
      have : (a + 1 : ℕ) = b + 1 := by exact_mod_cast hab
      omega)
  have hB : Summable ((fun j : ℤ =>
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (j : ℂ))) ^ 2) ∘ (fun n : ℕ => (-((n : ℤ) + 1)))) := by
    exact hf.comp_injective (by
      intro a b hab
      simp only [] at hab
      omega)
  have hsumZZ := belam_sum_int_xv3a hy
  have hsplit := tsum_of_add_one_of_neg_add_one (f := fun j : ℤ =>
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + (j : ℂ))) ^ 2) hA hB
  rw [hsplit] at hsumZZ
  change (∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
      (((y : ℂ) * Complex.I) + (((n : ℤ) + 1 : ℤ) : ℂ))) ^ 2)
    + (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2
    + (∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + ((-((n : ℤ) + 1) : ℤ) : ℂ))) ^ 2) = 1 at hsumZZ
  have key : ∀ n : ℕ, (∑' k : ℕ,
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          ((-(((n + 1 : ℕ) : ℂ))) + (y : ℂ) * Complex.I + ((k + 1 : ℕ) : ℂ))) ^ 2)
      = (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2
        + (∑ j ∈ Finset.range n,
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2)
        + ∑' k : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + (((k : ℤ) + 1 : ℤ) : ℂ))) ^ 2 := by
    intro n
    set g : ℕ → ℂ := fun k =>
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + ((k : ℤ) - (n : ℤ) : ℂ))) ^ 2 with hgdef
    have hgsum : Summable g := by
      have h0 : Summable ((fun j : ℤ =>
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + (j : ℂ))) ^ 2) ∘ (fun k : ℕ => ((k : ℤ) - (n : ℤ)))) :=
        hf.comp_injective (by
          intro a b hab
          simp only [] at hab
          have hab' : ((a : ℤ) - (n : ℤ)) = ((b : ℤ) - (n : ℤ)) := hab
          omega)
      exact Summable.congr h0 (fun k => by simp only [hgdef, Function.comp_apply, Int.cast_sub])
    have hsplit := hgsum.sum_add_tsum_subtype_compl (Finset.range (n + 1))
    set he_f : ℕ → {k : ℕ // k ∉ Finset.range (n + 1)} := fun k =>
      ⟨k + (n + 1), by
        simp only [Finset.mem_range, not_lt]
        omega⟩ with hdef
    have hsumbij : Function.Bijective he_f := by
      have hval : ∀ k, (he_f k).1 = k + (n + 1) := fun k => rfl
      refine ⟨?_, ?_⟩
      · intro a b hab
        have h2 := congrArg Subtype.val hab
        rw [hval a, hval b] at h2
        omega
      · intro ⟨k, hk⟩
        simp only [Finset.mem_range, not_lt] at hk
        refine ⟨k - (n + 1), Subtype.ext ?_⟩
        show ((k - (n + 1)) + (n + 1) : ℕ) = k
        omega
    have hrest : ∑' x : {k : ℕ // k ∉ Finset.range (n + 1)}, g (x : ℕ)
        = ∑' k : ℕ,
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + (((k : ℤ) + 1 : ℤ) : ℂ))) ^ 2 := by
      rw [← Equiv.tsum_eq (Equiv.ofBijective he_f hsumbij)
        (fun x : {k : ℕ // k ∉ Finset.range (n + 1)} => g (x : ℕ))]
      apply tsum_congr
      intro k
      have h1 : (((Equiv.ofBijective he_f hsumbij) k).1 : ℤ) = (k : ℤ) + ((n : ℤ) + 1) := by
        simp only [Equiv.ofBijective_apply, hdef]
        push_cast
        ring
      simp only [hgdef]
      rw [h1]
      congr 2
      push_cast
      ring
    have hfin : (∑ k ∈ Finset.range (n + 1), g k) =
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2
          + ∑ j ∈ Finset.range n,
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2 := by
      rw [Finset.sum_range_succ]
      have hgn : g n = (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2 := by
        simp only [hgdef]
        congr 2
        push_cast
        ring
      rw [hgn]
      have e : ∀ k ∈ Finset.range n, g k
          = (fun j : ℕ => (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2) (n - 1 - k) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        simp only [hgdef]
        congr 2
        have h1 : (((n - 1 - k : ℕ) : ℤ) + 1) = (n : ℤ) - (k : ℤ) := by
          have e1 : ((n - 1 - k : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by
            have h1n : 1 ≤ n := by omega
            rw [Nat.cast_sub (by omega : k ≤ n - 1), Nat.cast_sub h1n]
            push_cast
            ring
          omega
        rw [h1]
        push_cast
        ring
      rw [Finset.sum_congr rfl e,
        Finset.sum_range_reflect
          (fun j : ℕ => (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2) n]
      ring
    rw [hfin, hrest] at hsplit
    have harg : ∀ k : ℕ, ((-(((n + 1 : ℕ) : ℂ))) + (y : ℂ) * Complex.I + ((k + 1 : ℕ) : ℂ))
        = ((y : ℂ) * Complex.I) + (((k : ℤ) - (n : ℤ)) : ℂ) := by
      intro k
      push_cast
      ring
    rw [tsum_congr (fun k => by rw [harg k])]
    rw [← hgdef]
    exact hsplit.symm
  have hfinal : (fun n : ℕ => (∑' k : ℕ,
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          ((-(((n + 1 : ℕ) : ℂ))) + (y : ℂ) * Complex.I + ((k + 1 : ℕ) : ℂ))) ^ 2))
      = fun n : ℕ =>
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2
        + (∑ j ∈ Finset.range n,
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2)
        + ∑' k : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + (((k : ℤ) + 1 : ℤ) : ℂ))) ^ 2 := by
    ext n
    rw [key n]
  have hlim : Filter.Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2)
      Filter.atTop (nhds (∑' j : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
        (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2)) :=
    hB.hasSum.tendsto_sum_nat
  rw [hfinal]
  have h := (hlim.const_add ((dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
      (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2)).add (tendsto_const_nhds (x := ∑' k : ℕ,
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + (((k : ℤ) + 1 : ℤ) : ℂ))) ^ 2))
  rwa [show ((dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (((y : ℂ) * Complex.I) + ((0 : ℤ) : ℂ))) ^ 2)
        + (∑' j : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + ((-((j : ℤ) + 1) : ℤ) : ℂ))) ^ 2)
        + (∑' k : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((y : ℂ) * Complex.I) + (((k : ℤ) + 1 : ℤ) : ℂ))) ^ 2) = 1
      from by linear_combination hsumZZ] at h


/-- LEAF: finite duality. If the transpose exponential sum obeys the bound with
constant C for every coefficient vector b, then the original large sieve bound
follows for every coefficient vector a by Cauchy-Schwarz and cancellation. -/
theorem sharp_of_dual252 (s : Finset ℕ) (θ : ℕ → ℝ) (M : ℤ) (N : ℕ) (C : ℝ)
    (hC : 0 ≤ C)
    (hdual : ∀ b : ℕ → ℂ,
      ∑ n ∈ Ioc M (M + N), ‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ^ 2 ≤
        C * ∑ r ∈ s, ‖b r‖ ^ 2) :
    ∀ a : ℤ → ℂ,
      ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e ((n : ℝ) * θ r)‖ ^ 2 ≤
        C * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2 := by
  classical
  intro a
  set I := Ioc M (M + N) with hIdef
  set X : ℕ → ℂ := fun r => ∑ n ∈ I, a n * e ((n : ℝ) * θ r) with hX
  set Z : ℤ → ℂ := fun n => ∑ r ∈ s, e ((n : ℝ) * θ r) * (starRingEnd ℂ) (X r) with hZ
  set P : ℝ := ∑ n ∈ I, ‖a n‖ ^ 2 with hP
  set Q : ℝ := ∑ n ∈ I, ‖Z n‖ ^ 2 with hQ
  set S : ℝ := ∑ r ∈ s, ‖X r‖ ^ 2 with hS
  have hPnn : 0 ≤ P := Finset.sum_nonneg fun n _ => pow_nonneg (norm_nonneg _) 2
  have hQnn : 0 ≤ Q := Finset.sum_nonneg fun n _ => pow_nonneg (norm_nonneg _) 2
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun r _ => pow_nonneg (norm_nonneg _) 2
  -- Step 1: ((S : ℝ) : ℂ) = ∑ n ∈ I, a n * Z n
  have hSℂ : ((S : ℝ) : ℂ) = ∑ n ∈ I, a n * Z n := by
    calc ((∑ r ∈ s, ‖X r‖ ^ 2 : ℝ) : ℂ)
        = ∑ r ∈ s, ((‖X r‖ ^ 2 : ℝ) : ℂ) := Complex.ofReal_sum _ _
      _ = ∑ r ∈ s, X r * (starRingEnd ℂ) (X r) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [starRingEnd_apply]
          push_cast
          exact (RCLike.mul_conj _).symm
      _ = ∑ r ∈ s, ∑ n ∈ I, a n * e ((n : ℝ) * θ r) * (starRingEnd ℂ) (X r) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [hX, Finset.sum_mul]
      _ = ∑ n ∈ I, ∑ r ∈ s, a n * e ((n : ℝ) * θ r) * (starRingEnd ℂ) (X r) :=
          Finset.sum_comm
      _ = ∑ n ∈ I, a n * ∑ r ∈ s, e ((n : ℝ) * θ r) * (starRingEnd ℂ) (X r) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          ring
      _ = ∑ n ∈ I, a n * Z n := rfl
  -- Step 2: S = ‖∑ n ∈ I, a n * Z n‖
  have hnormS : S = ‖∑ n ∈ I, a n * Z n‖ := by
    have hSR : ‖((S : ℝ) : ℂ)‖ = S := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hSnn]
    have h := congrArg norm hSℂ
    rwa [hSR] at h
  -- Step 3: hdual with b r := starRingEnd ℂ (X r)
  have hQle : Q ≤ C * S := by
    have hb := hdual (fun r => (starRingEnd ℂ) (X r))
    have hZeq : ∀ n : ℤ, ‖Z n‖ =
        ‖∑ r ∈ s, (starRingEnd ℂ) (X r) * e ((n : ℝ) * θ r)‖ := by
      intro n
      unfold Z
      exact congrArg norm (Finset.sum_congr rfl fun r _ => mul_comm _ _)
    have hRn : ∀ r, ‖(starRingEnd ℂ) (X r)‖ = ‖X r‖ := fun r => by
      rw [starRingEnd_apply, RCLike.star_def, RCLike.norm_conj]
    calc Q = ∑ n ∈ I, ‖Z n‖ ^ 2 := rfl
      _ = ∑ n ∈ I, ‖∑ r ∈ s, (starRingEnd ℂ) (X r) * e ((n : ℝ) * θ r)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro n _
          rw [hZeq n]
      _ ≤ C * ∑ r ∈ s, ‖(starRingEnd ℂ) (X r)‖ ^ 2 := hb
      _ = C * ∑ r ∈ s, ‖X r‖ ^ 2 := by
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          rw [hRn r]
      _ = C * S := rfl
  -- Step 4: Cauchy-Schwarz for the real parts
  have hxnynn : 0 ≤ ∑ n ∈ I, ‖a n‖ * ‖Z n‖ :=
    Finset.sum_nonneg fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCS : (∑ n ∈ I, ‖a n‖ * ‖Z n‖) ≤ Real.sqrt (P * Q) := by
    have hsq := sum_mul_sq_le_sq_mul_sq I (fun n => ‖a n‖) (fun n => ‖Z n‖)
    rw [Real.le_sqrt hxnynn (mul_nonneg hPnn hQnn), hP, hQ]
    exact hsq
  have hSbound : S ≤ Real.sqrt (P * Q) := by
    rw [hnormS]
    refine (norm_sum_le I (fun n => a n * Z n)).trans ?_
    simp_rw [norm_mul]
    exact hCS
  have hPQQ : P * Q ≤ C * P * S := by
    calc P * Q ≤ P * (C * S) := mul_le_mul_of_nonneg_left hQle hPnn
      _ = C * P * S := by ring
  have hS2 : S ^ 2 ≤ C * P * S := by
    have h1 : S ^ 2 ≤ (Real.sqrt (P * Q)) ^ 2 := by
      exact pow_le_pow_left₀ hSnn hSbound 2
    rw [Real.sq_sqrt (mul_nonneg hPnn hQnn)] at h1
    exact h1.trans hPQQ
  -- Step 5: cancel S
  by_cases hS0 : S = 0
  · rw [hS0]
    exact mul_nonneg hC hPnn
  · have hSpos : 0 < S := lt_of_le_of_ne hSnn (Ne.symm hS0)
    have h2 : S * S ≤ (C * P) * S := by
      calc S * S = S ^ 2 := by ring
        _ ≤ C * P * S := hS2
        _ = (C * P) * S := by ring
    exact le_of_mul_le_mul_right h2 hSpos

private lemma e_mul_e252_xv3a (x y : ℝ) : e x * e y = e (x + y) := by
  unfold LeanLab.HelfgottArcs.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma norm_e252_xv3a (x : ℝ) : ‖e x‖ = 1 := by
  unfold LeanLab.HelfgottArcs.e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      (((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma conj_e252_xv3a (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold LeanLab.HelfgottArcs.e
  rw [starRingEnd_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  have hz : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hz, map_mul, starRingEnd_apply, RCLike.star_def, Complex.conj_ofReal,
    Complex.conj_I]
  push_cast
  ring

/-- LEAF: pointwise expansion of the squared norm of a finite exponential sum
into the double sum of coefficient products times the phase of the frequency
difference. -/
theorem energy_expansion252 (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) (n : ℤ) :
    ((‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) := by
  have h1 : ((‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ^ 2 : ℝ) : ℂ) =
      (∑ r ∈ s, b r * e ((n : ℝ) * θ r)) *
        starRingEnd ℂ (∑ r ∈ s, b r * e ((n : ℝ) * θ r)) := by
    rw [starRingEnd_apply]
    push_cast
    exact (RCLike.mul_conj _).symm
  rw [h1, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [map_mul, conj_e252_xv3a]
  have hre : b r * e ((n : ℝ) * θ r) * (starRingEnd ℂ (b r') * e (-((n : ℝ) * θ r'))) =
      b r * starRingEnd ℂ (b r') *
        (e ((n : ℝ) * θ r) * e (-((n : ℝ) * θ r'))) := by
    ring
  rw [hre, e_mul_e252_xv3a,
    show ((n : ℝ) * θ r + -((n : ℝ) * θ r')) = (n : ℝ) * (θ r - θ r') by ring]

private lemma tsum_sum252_xv3a {ι : Type*} (t : Finset ι) (f : ι → ℤ → ℂ)
    (hf : ∀ i ∈ t, Summable (f i)) :
    (∑' n : ℤ, ∑ i ∈ t, f i n) = ∑ i ∈ t, ∑' n : ℤ, f i n := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have haf : Summable (f a) := hf a (Finset.mem_insert_self a t)
    have htf : ∀ i ∈ t, Summable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : Summable fun n => ∑ i ∈ t, f i n := summable_sum fun i hi => htf i hi
    simp_rw [Finset.sum_insert ha]
    rw [haf.tsum_add hsum, ih htf]

/-- LEAF: interchange of an absolutely summable weight series with the finite
double sum of coefficient products. -/
theorem weight_interchange252 (w : ℤ → ℝ) (hw : Summable w)
    (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) :
    (∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')))) =
      ∑ r ∈ s, ∑ r' ∈ s,
        b r * (starRingEnd ℂ) (b r') *
          (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) := by
  classical
  have hsumm : ∀ r ∈ s, ∀ r' ∈ s,
      Summable fun n : ℤ =>
        ((w n : ℝ) : ℂ) * b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) := by
    intro r _ r' _
    have hb : Summable fun n : ℤ => ‖w n‖ * (‖b r‖ * ‖b r'‖) := hw.norm.mul_right _
    refine Summable.of_norm_bounded hb (fun n => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, starRingEnd_apply,
      RCLike.star_def, RCLike.norm_conj, norm_e252_xv3a, mul_one]
    ring_nf
    exact le_rfl
  have hsumm2 : ∀ r ∈ s,
      Summable fun n : ℤ => ∑ r' ∈ s,
        ((w n : ℝ) : ℂ) * b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) :=
    fun r hr => summable_sum fun r' hr' => hsumm r hr r' hr'
  have key : ∀ n : ℤ,
      ((w n : ℝ) : ℂ) *
          (∑ r ∈ s, ∑ r' ∈ s,
            b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) =
        ∑ r ∈ s, ∑ r' ∈ s,
          ((w n : ℝ) : ℂ) * b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) := by
    intro n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r' _ => ?_)
    ring
  rw [tsum_congr key, tsum_sum252_xv3a s _ (fun r hr => hsumm2 r hr)]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [tsum_sum252_xv3a s _ (fun r' hr' => hsumm r hr r' hr')]
  refine Finset.sum_congr rfl (fun r' hr' => ?_)
  have hreorg : ∀ n : ℤ,
      ((w n : ℝ) : ℂ) * b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')) =
        (b r * (starRingEnd ℂ) (b r')) *
          (((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) := by
    intro n
    ring
  rw [tsum_congr hreorg, tsum_mul_left]

private lemma norm_e_h252 (x : ℝ) : ‖e x‖ = 1 := by
  unfold LeanLab.HelfgottArcs.e
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      (((2 * Real.pi * x : ℝ)) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_sum_exp_le252 (s : Finset ℕ) (θ : ℕ → ℝ) (b : ℕ → ℂ) (n : ℤ) :
    ‖∑ r ∈ s, b r * e ((n : ℝ) * θ r)‖ ≤ ∑ r ∈ s, ‖b r‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact sum_congr rfl (fun r _ => by rw [norm_mul, norm_e_h252, mul_one])

/-! ### Positive tail of the cotangent series (tag xv3a) -/

private lemma q_antitone_xv3a {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun t => (t + c)⁻¹ ^ 2) (Set.Ici 0) := by
  intro a ha b hb hab
  have hxa : 0 < a + c := by
    have h0 : (0 : ℝ) ≤ a := ha
    linarith
  have hxb : 0 < b + c := by
    have h0 : (0 : ℝ) ≤ b := hb
    linarith
  have hinv : (b + c)⁻¹ ≤ (a + c)⁻¹ := inv_anti₀ hxa (by linarith)
  exact pow_le_pow_left₀ (inv_nonneg.mpr hxb.le) hinv 2

private lemma q_nonneg_xv3a {c : ℝ} (hc : 0 < c) :
    ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (t + c)⁻¹ ^ 2 := fun t ht => by positivity

private lemma q_summable_xv3a {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => ((n : ℝ) + c)⁻¹ ^ 2 := by
  have hle : ∀ n : ℕ, ((((n + 1 : ℕ)) : ℝ) + c)⁻¹ ^ 2 ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnc : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + c := by linarith
    have hinv : (((n + 1 : ℕ) : ℝ) + c)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_anti₀ hpos hnc
    calc ((((n + 1 : ℕ) : ℝ) + c)⁻¹ ^ 2 : ℝ)
        ≤ (((n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := pow_le_pow_left₀ (by positivity) hinv 2
      _ = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by rw [inv_pow]
  have hs1 : Summable fun n : ℕ => ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    have h2 := (summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹)).mpr
    apply h2
    exact (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
  have hsum : Summable fun n : ℕ => ((((n + 1 : ℕ)) : ℝ) + c)⁻¹ ^ 2 :=
    Summable.of_nonneg_of_le
      (f := fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (g := fun n : ℕ => (((n + 1 : ℕ) : ℝ) + c)⁻¹ ^ 2)
      (fun n => pow_nonneg (inv_nonneg.mpr (by positivity)) 2) hle hs1
  rw [← summable_nat_add_iff 1]
  exact hsum

private lemma q_integrable_xv3a {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun t : ℝ => (t + c)⁻¹ ^ 2) (Set.Ioi 0) := by
  simpa using AntitoneOn.integrableOn_Ioi_of_summable_comp_add (N := 0)
    (f := fun t : ℝ => (t + c)⁻¹ ^ 2) (by simpa using q_antitone_xv3a hc)
    (q_summable_xv3a hc) (by simpa using q_nonneg_xv3a hc)

private lemma q_int_eq_xv3a {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), (t + c)⁻¹ ^ 2 = 1 / c := by
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => -(y + c)⁻¹) ((t + c)⁻¹ ^ 2) t := by
    intro t ht
    have htc : 0 < t + c := by
      have h0 : (0 : ℝ) ≤ t := ht
      linarith
    have hc1 : HasDerivAt (fun y : ℝ => y + c) 1 t := (hasDerivAt_id t).add_const c
    have h := (hc1.inv (ne_of_gt htc)).neg
    have e : -(-1 / (t + c) ^ 2) = (t + c)⁻¹ ^ 2 := by
      rw [inv_pow]
      field_simp
    exact h.congr_deriv e
  have hb : Filter.Tendsto (fun y : ℝ => -(y + c)⁻¹) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => y + c) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b + 1, fun a ha => by linarith⟩
    have h2 : Filter.Tendsto (fun y : ℝ => (y + c)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp h1
    simpa [neg_zero] using h2.neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (q_integrable_xv3a hc) hb
  rw [h, zero_sub, neg_neg, zero_add, one_div]

/-- Upper bound for the positive tail of the cotangent series: sum_{n>=1} (x+n)^-2 <= 1/x. -/
private lemma qsum_le_xv3a {x : ℝ} (hx : 0 < x) :
    ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / x := by
  have h := AntitoneOn.tsum_add_one_le_integral (q_antitone_xv3a hx) (q_integrable_xv3a hx)
    (q_nonneg_xv3a hx)
  rw [q_int_eq_xv3a hx] at h
  have h3 : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + x)⁻¹ ^ 2) = fun n : ℕ => ((x + (n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
    funext n
    congr 2
    ring
  rw [h3] at h
  exact h

/-- Lower bound for the positive tail of the cotangent series: sum_{n>=1} (x+n)^-2 >= 1/(x+1). -/
private lemma qsum_ge_xv3a {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  have h := AntitoneOn.integral_le_tsum (q_antitone_xv3a (show 0 < x + 1 by linarith))
    (q_summable_xv3a (show 0 < x + 1 by linarith)) (q_nonneg_xv3a (show 0 < x + 1 by linarith))
  rw [q_int_eq_xv3a (show 0 < x + 1 by linarith)] at h
  have h3 : (fun n : ℕ => ((n : ℝ) + (x + 1))⁻¹ ^ 2) = fun n : ℕ => ((x + (n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
    funext n
    congr 2
    push_cast
    ring
  rw [h3] at h
  exact h

private lemma norm_zadd_int_ge_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (m : ℕ) :
    ((m : ℝ)) ≤ ‖z + ((m : ℕ) : ℂ)‖ := by
  have h1 : ((m : ℝ)) ≤ (z + ((m : ℕ) : ℂ)).re := by
    rw [Complex.add_re]
    have h2 : (((m : ℕ) : ℂ)).re = ((m : ℝ)) := by
      rw [show ((m : ℕ) : ℂ) = (((m : ℝ)) : ℂ) from by push_cast; rfl]
      exact Complex.ofReal_re _
    rw [h2]
    linarith
  have hre : 0 ≤ (z + ((m : ℕ) : ℂ)).re := by
    rw [Complex.add_re]
    have h2 : (((m : ℕ) : ℂ)).re = ((m : ℝ)) := by
      rw [show ((m : ℕ) : ℂ) = (((m : ℝ)) : ℂ) from by push_cast; rfl]
      exact Complex.ofReal_re _
    rw [h2]
    linarith
  have h3 := Complex.abs_re_le_norm (z + ((m : ℕ) : ℂ))
  rw [abs_of_nonneg hre] at h3
  exact le_trans h1 h3

private lemma summable_one_div_int_pow_xv3a {z : ℂ} (hzR : 0 ≤ z.re) {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℕ => (1 : ℂ) / (z + ((n + 1 : ℕ) : ℂ)) ^ k := by
  have hbound : ∀ n : ℕ,
      ‖(1 : ℂ) / (z + ((n + 1 : ℕ) : ℂ)) ^ k‖ ≤ (((n + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
    intro n
    rw [norm_div, norm_one, norm_pow]
    have hge : (((n + 1 : ℕ) : ℝ)) ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ :=
      norm_zadd_int_ge_xv3a hzR (n + 1)
    rw [one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge k)
  have hs1 : Summable fun n : ℕ => ((((n + 1 : ℕ) : ℝ)) ^ k)⁻¹ := by
    have h2 := summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ) ^ k)⁻¹)
    exact h2.mpr ((Real.summable_nat_pow_inv (p := k)).mpr hk)
  exact Summable.of_norm_bounded hs1 hbound

private lemma summable_diff_inv_xv3a {z : ℂ} (hzR : 0 ≤ z.re) :
    Summable fun n : ℕ => (z + ((n + 1 : ℕ) : ℂ))⁻¹ - (z + ((n + 2 : ℕ) : ℂ))⁻¹ := by
  have hbound : ∀ n : ℕ, ‖(z + ((n + 1 : ℕ) : ℂ))⁻¹ - (z + ((n + 2 : ℕ) : ℂ))⁻¹‖
      ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    intro n
    have h1 : (((n + 1 : ℕ) : ℝ)) ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ :=
      norm_zadd_int_ge_xv3a hzR (n + 1)
    have h2 : (((n + 2 : ℕ) : ℝ)) ≤ ‖z + ((n + 2 : ℕ) : ℂ)‖ :=
      norm_zadd_int_ge_xv3a hzR (n + 2)
    have heq : (z + ((n + 1 : ℕ) : ℂ))⁻¹ - (z + ((n + 2 : ℕ) : ℂ))⁻¹
        = ((z + ((n + 2 : ℕ) : ℂ)) - (z + ((n + 1 : ℕ) : ℂ))) /
            ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ))) := by
      have hne1 : z + ((n + 1 : ℕ) : ℂ) ≠ 0 := by
        intro h0
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hre : z.re + ((n : ℝ) + 1) = 0 := by
          have h1 := congrArg Complex.re h0
          rw [Complex.add_re, Complex.zero_re] at h1
          have h2 : (((n + 1 : ℕ) : ℂ)).re = ((n : ℝ) + 1) := by
            rw [show (((n + 1 : ℕ) : ℂ)) = ((((n : ℝ) + 1) : ℝ) : ℂ) from by push_cast; ring]
            rw [Complex.ofReal_re]
          rw [h2] at h1
          linarith
        linarith
      have hne2 : z + ((n + 2 : ℕ) : ℂ) ≠ 0 := by
        intro h0
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have hre : z.re + ((n : ℝ) + 2) = 0 := by
          have h1 := congrArg Complex.re h0
          rw [Complex.add_re, Complex.zero_re] at h1
          have h2 : (((n + 2 : ℕ) : ℂ)).re = ((n : ℝ) + 2) := by
            rw [show (((n + 2 : ℕ) : ℂ)) = ((((n : ℝ) + 2) : ℝ) : ℂ) from by push_cast; ring]
            rw [Complex.ofReal_re]
          rw [h2] at h1
          linarith
        linarith
      field_simp
    rw [heq, norm_div]
    have hcast : ‖(z + ((n + 2 : ℕ) : ℂ)) - (z + ((n + 1 : ℕ) : ℂ))‖ = 1 := by
      have h3 : (z + ((n + 2 : ℕ) : ℂ)) - (z + ((n + 1 : ℕ) : ℂ)) = ((1 : ℕ) : ℂ) := by
        push_cast
        ring
      rw [h3, Complex.norm_natCast, Nat.cast_one]
    rw [hcast, norm_mul, one_div]
    apply inv_anti₀ (by positivity)
    calc (((n + 1 : ℕ) : ℝ)) ^ 2 = (((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ * ‖z + ((n + 2 : ℕ) : ℂ)‖ := by
          have h12 : (((n + 1 : ℕ) : ℝ)) ≤ (((n + 2 : ℕ) : ℝ)) := by exact_mod_cast Nat.le_add_right (n + 1) 1
          apply mul_le_mul h1 (by linarith [h2, h12]) (by positivity) (by positivity)
  have hs1 : Summable fun n : ℕ => ((((n + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    have h2 := summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹)
    exact h2.mpr ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
  exact Summable.of_norm_bounded hs1 hbound

private lemma zadd_ne_zero_xv3a {z : ℂ} (hzR : 0 ≤ z.re) {m : ℕ} (hm : 1 ≤ m) :
    z + ((m : ℕ) : ℂ) ≠ 0 := by
  intro h0
  have hre : z.re + ((m : ℝ)) = 0 := by
    have h1 := congrArg Complex.re h0
    rw [Complex.add_re, Complex.zero_re] at h1
    have h2 : (((m : ℕ) : ℂ)).re = ((m : ℝ)) := by
      rw [show ((m : ℕ) : ℂ) = (((m : ℝ)) : ℂ) from by push_cast; rfl]
      rw [Complex.ofReal_re]
    rw [h2] at h1
    exact h1
  have hnn : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

private lemma gdiff_eq_gP_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (n : ℕ) :
    (z + ((n + 1 : ℕ) : ℂ))⁻¹ - (z + ((n + 2 : ℕ) : ℂ))⁻¹
      = 1 / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ))) := by
  have hne1 := zadd_ne_zero_xv3a hzR (m := n + 1) (by omega)
  have hne2 := zadd_ne_zero_xv3a hzR (m := n + 2) (by omega)
  field_simp
  push_cast
  ring

private lemma summable_gP_xv3a {z : ℂ} (hzR : 0 ≤ z.re) :
    Summable fun n : ℕ => (1 : ℂ) / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ))) := by
  have h := summable_diff_inv_xv3a hzR
  exact h.congr fun n => gdiff_eq_gP_xv3a hzR n

private lemma summable_gS_xv3a {z : ℂ} (hzR : 0 ≤ z.re) :
    Summable fun n : ℕ =>
      (1 : ℂ) / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ))) := by
  have hbound : ∀ n : ℕ,
      ‖(1 : ℂ) / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))‖
        ≤ (((n + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
    intro n
    have h1 := norm_zadd_int_ge_xv3a hzR (n + 1)
    have h2 := norm_zadd_int_ge_xv3a hzR (n + 2)
    rw [norm_div, norm_one, norm_mul, norm_pow, one_div]
    apply inv_anti₀ (by positivity)
    calc (((n + 1 : ℕ) : ℝ)) ^ 3 = (((n + 1 : ℕ) : ℝ) ^ 2) * (((n + 1 : ℕ) : ℝ)) := by ring
      _ ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ 2 * ‖z + ((n + 2 : ℕ) : ℂ)‖ := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · exact pow_le_pow_left₀ (by positivity) h1 2
          · calc (((n + 1 : ℕ) : ℝ)) ≤ (((n + 2 : ℕ) : ℝ)) := by
                  exact_mod_cast Nat.le_add_right (n + 1) 1
              _ ≤ ‖z + ((n + 2 : ℕ) : ℂ)‖ := h2
  have hs1 : Summable fun n : ℕ => ((((n + 1 : ℕ) : ℝ)) ^ 3)⁻¹ := by
    have h2 := summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ) ^ 3)⁻¹)
    exact h2.mpr ((Real.summable_nat_pow_inv (p := 3)).mpr (by norm_num))
  exact Summable.of_norm_bounded hs1 hbound


private lemma g_ident_xv3a {z : ℂ} (hne0 : z ≠ 0) (hne1 : z + 1 ≠ 0) (hzR : 0 ≤ z.re) :
    1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2
      = 1 / (z * (z + 1)) - ∑' n : ℕ, 1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ))) := by
  have htend : Filter.Tendsto (fun n : ℕ => (z + ((n + 1 : ℕ) : ℂ))⁻¹) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ n : ℕ, ‖(z + ((n + 1 : ℕ) : ℂ))⁻¹‖ ≤ (1 : ℝ) / (((n + 1 : ℕ) : ℝ)) := by
      intro n
      rw [norm_inv, one_div]
      have h1 := norm_zadd_int_ge_xv3a hzR (n + 1)
      exact inv_anti₀ (by exact_mod_cast Nat.succ_pos n) h1
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds 0) := by
      have h2 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      convert h2 using 3
      · simp [one_div]
    exact squeeze_zero (fun n => norm_nonneg _) hle h0
  have hgd : HasSum (fun n : ℕ => (z + ((n + 1 : ℕ) : ℂ))⁻¹ - (z + ((n + 2 : ℕ) : ℂ))⁻¹)
      (z + 1)⁻¹ := by
    rw [Summable.hasSum_iff_tendsto_nat (summable_diff_inv_xv3a hzR)]
    have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n,
        ((z + ((i + 1 : ℕ) : ℂ))⁻¹ - (z + ((i + 2 : ℕ) : ℂ))⁻¹)
          = (z + 1)⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹ := by
      intro n
      have htel := Finset.sum_range_sub' (fun k => (z + ((k + 1 : ℕ) : ℂ))⁻¹) n
      rw [htel]
      norm_num
    have hlim : Filter.Tendsto (fun n : ℕ => (z + 1)⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹)
        Filter.atTop (nhds ((z + 1)⁻¹ - 0)) :=
      tendsto_const_nhds.sub htend
    rw [sub_zero] at hlim
    exact Filter.Tendsto.congr (fun n => (hsum n).symm) hlim
  have h1eq : (z + 1)⁻¹
      = ∑' n : ℕ, 1 / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ))) := by
    have ht := hgd.tsum_eq
    rw [← ht]
    exact tsum_congr fun n => gdiff_eq_gP_xv3a hzR n
  have hQ : Summable fun n : ℕ => (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2 := by
    have h2 := summable_one_div_int_pow_xv3a hzR (k := 2) (by norm_num)
    exact h2.congr fun n => by rw [one_div, inv_pow]
  have hfin : 1 / z = 1 / (z * (z + 1)) + (z + 1)⁻¹ := by
    field_simp
    ring
  have hterm : ∀ n : ℕ,
      1 / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ)))
        - (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2
        = -(1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))) := by
    intro n
    have hna := zadd_ne_zero_xv3a hzR (m := n + 1) (by omega)
    have hnb := zadd_ne_zero_xv3a hzR (m := n + 2) (by omega)
    field_simp
    push_cast
    ring
  calc 1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2
      = (1 / (z * (z + 1)) + (z + 1)⁻¹) - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2 := by
        rw [hfin]
    _ = 1 / (z * (z + 1)) + ((z + 1)⁻¹ - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) := by ring
    _ = 1 / (z * (z + 1)) +
          (∑' n : ℕ, 1 / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ)))
            - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) := by rw [h1eq]
    _ = 1 / (z * (z + 1)) + ∑' n : ℕ,
          (1 / ((z + ((n + 1 : ℕ) : ℂ)) * (z + ((n + 2 : ℕ) : ℂ)))
            - (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) := by
        rw [← Summable.tsum_sub (summable_gP_xv3a hzR) hQ]
    _ = 1 / (z * (z + 1)) + ∑' n : ℕ,
          -(1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))) := by
        rw [tsum_congr hterm]
    _ = 1 / (z * (z + 1)) - ∑' n : ℕ,
          1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ))) := by
        rw [tsum_neg]
        ring

/-! ### Complex bounds on G and B (tag xv3a) -/

private lemma normSq_zadd_nat_ge_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (m : ℕ) :
    (‖z‖ + m) ^ 2 ≤ 2 * ‖z + ((m : ℕ) : ℂ)‖ ^ 2 := by
  have hL : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hR : ‖z + ((m : ℕ) : ℂ)‖ ^ 2 = (z.re + m) ^ 2 + z.im ^ 2 := by
    have h1 : (z + ((m : ℕ) : ℂ)).re = z.re + m := by
      rw [Complex.add_re]; simp
    have h2 : (z + ((m : ℕ) : ℂ)).im = z.im := by
      rw [Complex.add_im]; simp
    rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
    ring
  have hamgm : 2 * ‖z‖ * (m : ℝ) ≤ ‖z‖ ^ 2 + (m : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (‖z‖ - (m : ℝ))]
  have hxm : (0 : ℝ) ≤ z.re * (m : ℝ) := mul_nonneg hzR (Nat.cast_nonneg m)
  rw [hR]
  nlinarith [hL, hamgm, hxm]

private lemma norm_zadd_ge_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (m : ℕ) :
    (‖z‖ + m) / Real.sqrt 2 ≤ ‖z + ((m : ℕ) : ℂ)‖ := by
  have h3 : Real.sqrt ((‖z‖ + m) ^ 2) ≤ Real.sqrt (2 * ‖z + ((m : ℕ) : ℂ)‖ ^ 2) :=
    Real.sqrt_le_sqrt (normSq_zadd_nat_ge_xv3a hzR m)
  rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (norm_nonneg _)] at h3
  rw [div_le_iff₀ (Real.sqrt_pos_of_pos (by norm_num)), mul_comm]
  exact h3

private lemma norm_le_norm_add_one_xv3a {z : ℂ} (hzR : 0 ≤ z.re) :
    ‖z‖ ≤ ‖z + 1‖ := by
  have hL : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hR : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    have h1 : (z + 1).re = z.re + 1 := by rw [Complex.add_re]; simp
    have h2 : (z + 1).im = z.im := by rw [Complex.add_im]; simp
    rw [Complex.sq_norm, Complex.normSq_apply, h1, h2]
    ring
  have hsq : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
    rw [hR, hL]
    nlinarith [hzR]
  have h2 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2

/-- `‖w‖⁻¹ ≤ √2 / p` when `p / √2 ≤ ‖w‖` and `0 < p`, `w ≠ 0`. -/
private lemma inv_norm_le_xv3a {w : ℂ} {p : ℝ} (hp : 0 < p) (hw : 0 < ‖w‖)
    (h1 : p / Real.sqrt 2 ≤ ‖w‖) :
    ‖w‖⁻¹ ≤ Real.sqrt 2 / p := by
  have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
  have h1' : p ≤ Real.sqrt 2 * ‖w‖ := by
    have h := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
    rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hsqrt] at h
  rw [le_div_iff₀ hp, mul_comm, mul_inv_le_iff₀ hw]
  exact h1'

private lemma g_tail_norm_le_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (hne0 : z ≠ 0) :
    ‖∑' n : ℕ, 1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))‖
      ≤ 2 * Real.sqrt 2 / ‖z‖ ^ 2 := by
  have hnz : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
  have hs2 : Summable fun n : ℕ => (‖z‖ + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
    have hsum2 := q_summable_xv3a hnz
    have h3 : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) + ‖z‖)⁻¹ ^ 2)
        = fun n : ℕ => (‖z‖ + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
      funext fun n => by rw [add_comm]
    rw [← summable_nat_add_iff 1] at hsum2
    rw [h3] at hsum2
    exact hsum2
  have hbase : (0 : ℝ) < ‖z‖ + 1 := by linarith
  have hbound : ∀ n : ℕ,
      ‖(1 : ℂ) / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))‖
        ≤ (2 * Real.sqrt 2 / (‖z‖ + 1)) * (‖z‖ + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
    intro n
    have h1 := norm_zadd_ge_xv3a hzR (n + 1)
    have h2 := norm_zadd_ge_xv3a hzR (n + 2)
    have hne1 := zadd_ne_zero_xv3a hzR (m := n + 1) (by omega)
    have hne2 := zadd_ne_zero_xv3a hzR (m := n + 2) (by omega)
    have hp1 : (0 : ℝ) < ‖z‖ + (n + 1 : ℕ) := by
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hp3 : (0 : ℝ) < ‖z‖ + ((n + 2 : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have h12 : ‖z‖ + 1 ≤ ‖z‖ + (n + 2 : ℕ) := by
      have h5 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
        have h6 : 1 ≤ n + 2 := by omega
        exact_mod_cast h6
      linarith
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (by norm_num))
    have hw1 : (0:ℝ) < ‖z + ((n + 1 : ℕ) : ℂ)‖ := norm_pos_iff.mpr hne1
    have hw2 : (0:ℝ) < ‖z + ((n + 2 : ℕ) : ℂ)‖ := norm_pos_iff.mpr hne2
    have h1' : ‖z‖ + ((n + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * ‖z + ((n + 1 : ℕ) : ℂ)‖ := by
      have h := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
      rwa [← mul_div_assoc, mul_div_cancel_left₀ _ hsqrt] at h
    have hA : (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 / 2 ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ 2 := by
      have hp0 : (0:ℝ) ≤ ‖z‖ + ((n + 1 : ℕ) : ℝ) := by positivity
      have h7 := pow_le_pow_left₀ hp0 h1' 2
      rw [mul_pow, hsq2] at h7
      linarith
    have hinv1 := inv_norm_le_xv3a hp1 hw1 h1
    have hinv2 := inv_norm_le_xv3a hp3 hw2 h2
    rw [norm_div, norm_one, norm_mul, norm_pow, one_div]
    have hLdiff : (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 / 2 * ((‖z‖ + ((n + 2 : ℕ) : ℝ)) / Real.sqrt 2)
        ≤ ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ 2 * ‖z + ((n + 2 : ℕ) : ℂ)‖ :=
      mul_le_mul hA h2 (by positivity) (by positivity)
    have hLpos : (0 : ℝ) < (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 / 2 *
        ((‖z‖ + ((n + 2 : ℕ) : ℝ)) / Real.sqrt 2) :=
      mul_pos (div_pos (pow_pos hp1 2) (by norm_num))
        (div_pos hp3 (Real.sqrt_pos_of_pos (by norm_num)))
    have hUpos : (0 : ℝ) < ‖z + ((n + 1 : ℕ) : ℂ)‖ ^ 2 * ‖z + ((n + 2 : ℕ) : ℂ)‖ :=
      mul_pos (pow_pos hw1 2) hw2
    have hU := (inv_le_inv₀ hUpos hLpos).mpr hLdiff
    have hfin : ((‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 / 2 *
        ((‖z‖ + ((n + 2 : ℕ) : ℝ)) / Real.sqrt 2))⁻¹
        = 2 * Real.sqrt 2 / ((‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ))) := by
      field_simp [hsq2, hsqrt]
    rw [hfin] at hU
    refine hU.trans ?_
    have e4 : (2 * Real.sqrt 2 / (‖z‖ + 1)) * (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2
        = (2 * Real.sqrt 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2) / (‖z‖ + 1) := by
      rw [div_mul_eq_mul_div₀]
    rw [e4]
    rw [div_le_div_iff₀ (by positivity : (0:ℝ) <
        (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ)))
      hbase]
    have hinvcancel : (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 = 1 := by
      rw [inv_pow]
      exact inv_mul_cancel₀ (by positivity)
    have hkey : 2 * Real.sqrt 2 * (‖z‖ + 1)
        ≤ 2 * Real.sqrt 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 *
          ((‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ))) := by
      have e6 : 2 * Real.sqrt 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 *
          ((‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ)))
          = 2 * Real.sqrt 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ)) := by
        rw [show 2 * Real.sqrt 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 *
            ((‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ)))
            = 2 * Real.sqrt 2 * (‖z‖ + ((n + 2 : ℕ) : ℝ)) *
              ((‖z‖ + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (‖z‖ + ((n + 1 : ℕ) : ℝ)) ^ 2) from by ring]
        rw [hinvcancel, mul_one]
      rw [e6]
      have e7 : (0:ℝ) ≤ 2 * Real.sqrt 2 := by positivity
      nlinarith [h12, e7]
    exact hkey
  calc ‖∑' n : ℕ, 1 / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((z + ((n + 1 : ℕ) : ℂ)) ^ 2 * (z + ((n + 2 : ℕ) : ℂ)))‖ :=
        norm_tsum_le_tsum_norm ((summable_gS_xv3a hzR).norm)
    _ ≤ ∑' n : ℕ, (2 * Real.sqrt 2 / (‖z‖ + 1)) * (‖z‖ + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
        Summable.tsum_le_tsum hbound ((summable_gS_xv3a hzR).norm)
          (Summable.mul_left _ hs2)
    _ = (2 * Real.sqrt 2 / (‖z‖ + 1)) * ∑' n : ℕ, (‖z‖ + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := tsum_mul_left
    _ ≤ (2 * Real.sqrt 2 / (‖z‖ + 1)) * (1 / ‖z‖) :=
        mul_le_mul_of_nonneg_left (qsum_le_xv3a hnz) (by positivity)
    _ ≤ 2 * Real.sqrt 2 / ‖z‖ ^ 2 := by
        have e5 : (2 * Real.sqrt 2 / (‖z‖ + 1)) * (1 / ‖z‖)
            = 2 * Real.sqrt 2 / ((‖z‖ + 1) * ‖z‖) := by
          field_simp
        rw [e5, div_le_div_iff₀ (mul_pos hbase hnz) (by positivity)]
        nlinarith [hnz, Real.sqrt_nonneg 2]

private lemma g_norm_le_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (hne0 : z ≠ 0) :
    ‖(1 : ℂ) / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2‖ ≤ 4 / ‖z‖ ^ 2 := by
  have hne1 : z + 1 ≠ 0 := by
    intro h0
    have h := congrArg Complex.re h0
    simp [Complex.add_re] at h
    linarith
  have hid := g_ident_xv3a hne0 hne1 hzR
  have e1 : ‖(1 : ℂ) / (z * (z + 1))‖ ≤ 1 / ‖z‖ ^ 2 := by
    rw [norm_div, norm_one, norm_mul, one_div, one_div]
    apply inv_anti₀ (by positivity)
    have h1 : ‖z‖ ≤ ‖z + 1‖ := norm_le_norm_add_one_xv3a hzR
    have hzp : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
    calc ‖z‖ ^ 2 = ‖z‖ * ‖z‖ := by ring
      _ ≤ ‖z‖ * ‖z + 1‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have e2 := g_tail_norm_le_xv3a hzR hne0
  have hzp : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have h22 : 2 * Real.sqrt 2 ≤ 3 := by linarith
  rw [hid]
  refine le_trans (norm_sub_le _ _) (le_trans (add_le_add e1 e2) ?_)
  have hpos : (0:ℝ) < ‖z‖ ^ 2 := by positivity
  have hfin : 1 / ‖z‖ ^ 2 + 2 * Real.sqrt 2 / ‖z‖ ^ 2 ≤ 4 / ‖z‖ ^ 2 := by
    rw [← add_div, div_le_div_iff₀ hpos hpos]
    nlinarith [h22, sq_nonneg ‖z‖]
  exact hfin

/-- Split of the `ℤ`-sum in the cotangent identity into the two `ℕ`-sums. -/
private lemma sin_sq_pi_eq_sum_two_tails_xv3a {z : ℂ} (hz : z ∈ ℂ_ℤ) :
    ↑Real.pi ^ 2 / Complex.sin (↑Real.pi * z) ^ 2
      = 1 / z ^ 2 + (∑' n : ℕ, 1 / (z + ((n + 1 : ℕ) : ℂ)) ^ 2)
        + ∑' n : ℕ, 1 / (z - ((n + 1 : ℕ) : ℂ)) ^ 2 := by
  have h32 := sin_sq_pi_eq_tsum_one_div_sq_int_xv3a hz
  have hs1 : Summable fun n : ℕ => (1 : ℂ) / (z + ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    have h := aux_summable_add_xv3a (k := 1) (by norm_num) z
    exact h.congr fun n => by
      rw [show (-1 - (((1 : ℕ)) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num,
        zpow_neg_coe_of_pos _ (by norm_num), one_div]
      congr 2
      push_cast
      ring
  have hs2 : Summable fun n : ℕ => (1 : ℂ) / (z - ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    have h := aux_summable_sub_xv3a (k := 1) (by norm_num) z
    exact h.congr fun n => by
      rw [show (-1 - (((1 : ℕ)) : ℤ)) = -((2 : ℕ) : ℤ) by norm_num,
        zpow_neg_coe_of_pos _ (by norm_num), one_div]
      congr 2
      push_cast
      ring
  rw [h32]
  have hf1 : Summable fun n : ℕ => (1 : ℂ) / (z + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2 := by
    refine hs1.congr fun n => ?_
    have hcast : (((n : ℤ) + 1 : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
  have hf2 : Summable fun n : ℕ => (1 : ℂ) / (z + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2 := by
    refine hs2.congr fun n => ?_
    have hcast : ((-((n : ℤ) + 1) : ℤ) : ℂ) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, sub_eq_add_neg]
  have hsplit2 : ∑' m : ℤ, (1 : ℂ) / (z + (m : ℂ)) ^ 2
      = (∑' n : ℕ, (1 : ℂ) / (z + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2)
        + 1 / (z + ((0 : ℤ) : ℂ)) ^ 2
        + ∑' n : ℕ, (1 : ℂ) / (z + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2 :=
    tsum_of_add_one_of_neg_add_one hf1 hf2
  rw [hsplit2]
  have hzero : (z + ((0 : ℤ) : ℂ)) = z := by push_cast; ring
  rw [hzero]
  have e1 : (∑' n : ℕ, (1 : ℂ) / (z + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2)
      = ∑' n : ℕ, 1 / (z + ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    apply tsum_congr
    intro n
    have hcast : (((n : ℤ) + 1 : ℤ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast]
  have e2 : (∑' n : ℕ, (1 : ℂ) / (z + ((-((n : ℤ) + 1) : ℤ) : ℂ)) ^ 2)
      = ∑' n : ℕ, 1 / (z - ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    apply tsum_congr
    intro n
    have hcast : ((-((n : ℤ) + 1) : ℤ) : ℂ) = -((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast, sub_eq_add_neg]
  rw [e1, e2]
  ring

/-- The reflection identity `B(-z) = -B(z) + 2K(z)` off the integers. -/
private lemma reflection_xv3a {z : ℂ} (hz : z ∈ ℂ_ℤ) :
    (1 + 2 * (Complex.sin (↑Real.pi * (-z)) / ↑Real.pi) ^ 2 *
        (1 / (-z) - ∑' n : ℕ, ((-z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2)))
      = -(1 + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
          (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))
        + 2 * (Complex.sin (↑Real.pi * z) / (↑Real.pi * z)) ^ 2 := by
  have hne0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hs_ne : Complex.sin (↑Real.pi * z) ≠ 0 := sin_pi_mul_ne_zero hz
  have hsin2 : (Complex.sin (↑Real.pi * (-z)) / ↑Real.pi) ^ 2
      = (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 := by
    have e : Complex.sin (↑Real.pi * (-z)) = -Complex.sin (↑Real.pi * z) := by
      rw [mul_neg, Complex.sin_neg]
    rw [e, div_pow, div_pow, neg_pow_two]
  have hQneg : (∑' n : ℕ, ((-z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))
      = ∑' n : ℕ, 1 / (z - ((n + 1 : ℕ) : ℂ)) ^ 2 := by
    apply tsum_congr
    intro n
    rw [one_div, ← inv_pow,
      show (-z + ((n + 1 : ℕ) : ℂ)) = -(z - ((n + 1 : ℕ) : ℂ)) from by push_cast; ring,
      inv_neg, neg_pow_two]
  rw [hQneg, hsin2]
  have hconv1 : (∑' n : ℕ, 1 / (z + ((n + 1 : ℕ) : ℂ)) ^ 2)
      = ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2 := by
    apply tsum_congr
    intro n
    rw [one_div, ← inv_pow]
  rw [← hconv1]
  have h32 := sin_sq_pi_eq_sum_two_tails_xv3a hz
  have hkey : (2 * Complex.sin (↑Real.pi * z) ^ 2 / ↑Real.pi ^ 2) *
      (1 / z ^ 2 + ∑' n : ℕ, 1 / (z + ((n + 1 : ℕ) : ℂ)) ^ 2
        + ∑' n : ℕ, 1 / (z - ((n + 1 : ℕ) : ℂ)) ^ 2) = 2 := by
    rw [← h32]
    field_simp [hs_ne, Real.pi_ne_zero]
  linear_combination -hkey

private lemma norm_sin_pi_mul_le_exp_xv3a (z : ℂ) :
    ‖Complex.sin (↑Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  have h := norm_complex_sin_le_exp_xv3a (↑Real.pi * z)
  have him : |(↑Real.pi * z).im| = Real.pi * |z.im| := by
    have h1 : (↑Real.pi * z).im = Real.pi * z.im := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [h1, abs_mul, abs_of_pos Real.pi_pos]
  rwa [him] at h

private lemma norm_k_le_xv3a (z : ℂ) (hne0 : z ≠ 0) :
    ‖(Complex.sin (↑Real.pi * z) / (↑Real.pi * z)) ^ 2‖
      ≤ Real.exp (2 * Real.pi * |z.im|) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
  have hsin := norm_sin_pi_mul_le_exp_xv3a z
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have hz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
  have h2 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 ≤ Real.exp (2 * Real.pi * |z.im|) := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hsin 2
    have e2 : Real.exp (Real.pi * |z.im|) ^ 2 = Real.exp (2 * Real.pi * |z.im|) := by
      rw [pow_two, ← Real.exp_add]
      ring_nf
    rwa [e2] at h3
  rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp, div_pow,
    div_le_div_iff₀ (by positivity : (0:ℝ) < (Real.pi * ‖z‖) ^ 2)
      (by positivity : (0:ℝ) < Real.pi ^ 2 * ‖z‖ ^ 2)]
  have e4 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 * (Real.pi ^ 2 * ‖z‖ ^ 2)
      ≤ Real.exp (2 * Real.pi * |z.im|) * (Real.pi ^ 2 * ‖z‖ ^ 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith [e4, Real.exp_pos (2 * Real.pi * |z.im|)]

/-- `|B(z) - 1|` on the right half-plane. -/
private lemma b_sub_one_bound_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (hne0 : z ≠ 0) :
    ‖(1 : ℂ) + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) - 1‖
      ≤ (8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
  have hsin := norm_sin_pi_mul_le_exp_xv3a z
  have hg := g_norm_le_xv3a hzR hne0
  have hp : (0:ℝ) < Real.pi := Real.pi_pos
  have hz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
  have e : (1 : ℂ) + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) - 1
      = 2 * ((Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2)) := by ring
  rw [e, norm_mul, show ‖(2 : ℂ)‖ = 2 from by simp, norm_mul, norm_pow, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_pow]
  have hsin2 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 ≤ Real.exp (2 * Real.pi * |z.im|) := by
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hsin 2
    have e2 : Real.exp (Real.pi * |z.im|) ^ 2 = Real.exp (2 * Real.pi * |z.im|) := by
      rw [pow_two, ← Real.exp_add]
      ring_nf
    rwa [e2] at h3
  have h1 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 / Real.pi ^ 2
      ≤ Real.exp (2 * Real.pi * |z.im|) / Real.pi ^ 2 := by
    have h4 : (Real.pi ^ 2)⁻¹ * ‖Complex.sin (↑Real.pi * z)‖ ^ 2
        ≤ (Real.pi ^ 2)⁻¹ * Real.exp (2 * Real.pi * |z.im|) :=
      mul_le_mul_of_nonneg_left hsin2 (by positivity)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsin2 (by positivity)
  have h3 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 / Real.pi ^ 2 *
      ‖1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2‖
      ≤ Real.exp (2 * Real.pi * |z.im|) / Real.pi ^ 2 * (4 / ‖z‖ ^ 2) :=
    mul_le_mul h1 hg (by positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)) ?_
  have hfin : 2 * (Real.exp (2 * Real.pi * |z.im|) / Real.pi ^ 2 * (4 / ‖z‖ ^ 2))
      = (8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
    field_simp
    ring
  rw [hfin]

/-- `|B(z) + 1|` on the left half-plane. -/
private lemma b_add_one_bound_xv3a {z : ℂ} (hz : z ∈ ℂ_ℤ) (hzR : z.re ≤ 0) :
    ‖(1 : ℂ) + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) + 1‖
      ≤ (10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
  have hne0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hz_neg : (-z).re ≥ 0 := by simp [Complex.neg_re]; linarith
  have hK := norm_k_le_xv3a z hne0
  have hrefl := reflection_xv3a hz
  have hBSub := b_sub_one_bound_xv3a hz_neg (neg_ne_zero.mpr hne0)
  have hnz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hne0
  have him : |(-z).im| = |z.im| := by simp [Complex.neg_im]
  have hnorm : ‖-z‖ = ‖z‖ := norm_neg _
  rw [him, hnorm] at hBSub
  have hBz : (1 : ℂ) + 2 * (Complex.sin (↑Real.pi * z) / ↑Real.pi) ^ 2 *
        (1 / z - ∑' n : ℕ, (z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2) + 1
      = 2 * (Complex.sin (↑Real.pi * z) / (↑Real.pi * z)) ^ 2
        - ((1 + 2 * (Complex.sin (↑Real.pi * (-z)) / ↑Real.pi) ^ 2 *
            (1 / (-z) - ∑' n : ℕ, ((-z + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))) - 1) := by
    linear_combination hrefl
  rw [hBz]
  refine le_trans (norm_sub_le _ _) ?_
  have hK2 : ‖2 * (Complex.sin (↑Real.pi * z) / (↑Real.pi * z)) ^ 2‖
      ≤ (2 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 from by simp]
    have himul : ‖Complex.sin (↑Real.pi * z) / (↑Real.pi * z)‖
        = ‖Complex.sin (↑Real.pi * z)‖ / (Real.pi * ‖z‖) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [norm_pow, himul]
    have hK2' : (‖Complex.sin (↑Real.pi * z)‖ / (Real.pi * ‖z‖)) ^ 2
        ≤ Real.exp (2 * Real.pi * |z.im|) / (Real.pi ^ 2 * ‖z‖ ^ 2) := by
      rw [div_pow, div_le_div_iff₀ (by positivity : (0:ℝ) < (Real.pi * ‖z‖) ^ 2)
        (by positivity : (0:ℝ) < Real.pi ^ 2 * ‖z‖ ^ 2)]
      have hsin := norm_sin_pi_mul_le_exp_xv3a z
      have h3 := pow_le_pow_left₀ (norm_nonneg _) hsin 2
      have e2 : Real.exp (Real.pi * |z.im|) ^ 2 = Real.exp (2 * Real.pi * |z.im|) := by
        rw [pow_two, ← Real.exp_add]
        ring_nf
      rw [e2] at h3
      have e4 : ‖Complex.sin (↑Real.pi * z)‖ ^ 2 * (Real.pi ^ 2 * ‖z‖ ^ 2)
          ≤ Real.exp (2 * Real.pi * |z.im|) * (Real.pi ^ 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      nlinarith [e4, Real.exp_pos (2 * Real.pi * |z.im|)]
    refine le_trans (mul_le_mul_of_nonneg_left hK2' (by norm_num : (0:ℝ) ≤ 2)) ?_
    have hfin2 : 2 * (Real.exp (2 * Real.pi * |z.im|) / (Real.pi ^ 2 * ‖z‖ ^ 2))
        = (2 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
      field_simp
    rw [hfin2]
  have hfin : (2 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2
      + (8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2
      = (10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
    field_simp
    ring
  exact le_trans (add_le_add hK2 hBSub) (le_of_eq hfin)

/-- Transport of the `B − 1` bound to the entire companion `BelamComp` off the integers. -/
private lemma belam_sub_one_bound_xv3a {z : ℂ} (hzR : 0 ≤ z.re) (hz : z ∈ ℂ_ℤ) :
    ‖(1 + 2 * z *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2) - 1‖
      ≤ (8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
  rw [belam_eq_formula_xv3a hz]
  exact b_sub_one_bound_xv3a hzR (Complex.integerComplement.ne_zero hz)

/-- Transport of the `B + 1` bound to the entire companion `BelamComp` off the integers. -/
private lemma belam_add_one_bound_xv3a {z : ℂ} (hz : z ∈ ℂ_ℤ) (hzR : z.re ≤ 0) :
    ‖(1 + 2 * z *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2) + 1‖
      ≤ (10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * |z.im|) / ‖z‖ ^ 2 := by
  rw [belam_eq_formula_xv3a hz]
  exact b_add_one_bound_xv3a hz hzR

/-- Differentiability of the Poisson-weighted `BelamComp − 1` integrand. -/
private lemma differentiable_belam_sub_one_exp_xv3a {η : ℝ} :
    Differentiable ℂ (fun z : ℂ => (1 + 2 * z *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) := by
  refine Differentiable.mul ?_ ?_
  · exact differentiable_belam_xv3a.sub (differentiable_const (1 : ℂ))
  · intro z
    set c : ℂ := (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) with hc
    have h1 : HasDerivAt (fun y : ℂ => c * y) c z := by
      simpa using hasDerivAt_const_mul c (x := z)
    have h2 := (Complex.hasDerivAt_exp (c * z)).comp z h1
    exact h2.differentiableAt

/-- Differentiability of the Poisson-weighted `BelamComp + 1` integrand. -/
private lemma differentiable_belam_add_one_exp_xv3a {η : ℝ} :
    Differentiable ℂ (fun z : ℂ => (1 + 2 * z *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) := by
  refine Differentiable.mul ?_ ?_
  · exact differentiable_belam_xv3a.add (differentiable_const (1 : ℂ))
  · intro z
    set c : ℂ := (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) with hc
    have h1 : HasDerivAt (fun y : ℂ => c * y) c z := by
      simpa using hasDerivAt_const_mul c (x := z)
    have h2 := (Complex.hasDerivAt_exp (c * z)).comp z h1
    exact h2.differentiableAt

/-- Norm of the exponential along the contour: `‖exp (2πiη(R + yi))‖ = exp (-2πηy)`. -/
private lemma norm_exp_contour_xv3a {η : ℝ} (R y : ℝ) :
    ‖Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I))‖
      = Real.exp (-2 * Real.pi * η * y) := by
  rw [Complex.norm_exp]
  have e1 : (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)
      = ((-2 * Real.pi * η * y : ℝ) : ℂ) + ((2 * Real.pi * η * R : ℝ) : ℂ) * Complex.I := by
    have e3 : Complex.I * ((y : ℂ) * Complex.I) = -(y : ℂ) := by
      have h : Complex.I * (↑y * Complex.I) = Complex.I * Complex.I * ↑y := by
        ring
      rw [h, Complex.I_mul_I, neg_one_mul]
    calc (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)
        = 2 * ↑Real.pi * Complex.I * (η : ℂ) * (R : ℂ)
          + 2 * ↑Real.pi * Complex.I * (η : ℂ) * ((y : ℂ) * Complex.I) := by
          rw [mul_add]
      _ = 2 * ↑Real.pi * η * (Complex.I * (R : ℂ))
          + 2 * ↑Real.pi * η * (Complex.I * ((y : ℂ) * Complex.I)) := by
          push_cast
          ring
      _ = 2 * ↑Real.pi * η * (Complex.I * (R : ℂ)) + 2 * ↑Real.pi * η * (-(y : ℂ)) := by
          rw [e3]
      _ = ((-2 * Real.pi * η * y : ℝ) : ℂ) + ((2 * Real.pi * η * R : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
  rw [e1, Complex.add_re]
  simp [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

/-- The exponential tail integral: `∫₀^∞ e^{-c y} dy = 1/c` for `c > 0`. -/
private lemma integral_exp_neg_mul_Ioi_xv3a {c : ℝ} (hc : 0 < c) :
    ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) = 1 / c := by
  have hint : MeasureTheory.IntegrableOn (fun y : ℝ => Real.exp (-c * y)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (show -c < 0 by linarith) 0
  have hderiv : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun y : ℝ => -(1 / c) * Real.exp (-c * y)) (Real.exp (-c * y)) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => -c * y) (-c) y := by
      simpa using (hasDerivAt_id y).const_mul (-c)
    have h2 := (Real.hasDerivAt_exp (-c * y)).comp y h1
    have e2 : Real.exp (-c * y) * (-c) = -c * Real.exp (-c * y) := by ring
    rw [e2] at h2
    have e3 : -(1 / c) * (-c * Real.exp (-c * y)) = Real.exp (-c * y) := by
      field_simp
    exact (h2.const_mul (-(1 / c))).congr_deriv (by rw [e3])
  have hb : Filter.Tendsto (fun y : ℝ => -(1 / c) * Real.exp (-c * y))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => -c * y) Filter.atTop Filter.atBot :=
      (Filter.tendsto_const_mul_atBot_of_neg (show (-c : ℝ) < 0 by linarith)).mpr
        Filter.tendsto_id
    have h2 : Filter.Tendsto (fun y : ℝ => Real.exp (-c * y)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa [zero_mul] using h2.const_mul (-(1 / c))
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hb
  rw [h]
  simp [Real.exp_zero]

/-- Norm of `R + y i` for real `R y`. -/
private lemma norm_add_I_mul_real_sq_xv3a (R y : ℝ) :
    ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = R ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm]
  have h1 : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp
  have h2 : ((R : ℂ) + (y : ℂ) * Complex.I).im = y := by
    simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.normSq_apply, h1, h2]
  ring

/-- Every point `R + y i` with `y > 0` lies in the integer complement `ℂ_ℤ`. -/
private lemma iy_add_mem_integerComplement_xv3a {R y : ℝ} (hy : 0 < y) :
    (R : ℂ) + (y : ℂ) * Complex.I ∈ ℂ_ℤ := by
  intro ⟨j, hj⟩
  have him := congrArg Complex.im hj
  simp at him
  linarith

/-- Norm of `I * y` for real `y > 0`. -/
private lemma norm_I_mul_real_xv3a {y : ℝ} (hy : 0 < y) :
    ‖(Complex.I * (y : ℂ))‖ = y := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]

/-- Imaginary part of `I * y` for real `y`. -/
private lemma im_I_mul_real_xv3a (y : ℝ) :
    (Complex.I * (y : ℂ)).im = y := by
  simp [Complex.mul_im, Complex.I_re, Complex.I_im]

/-- Tail bound for `BelamComp(iy) − 1` against the exponential decay, for `y ≥ 1`. -/
private lemma belam_sub_one_exp_tail_xv3a {η : ℝ} (hη : 1 < η) {y : ℝ} (hy : 1 ≤ y) :
    ‖(1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) - 1‖ * Real.exp (-(2 * Real.pi * η * y))
      ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hz : (Complex.I * (y : ℂ)) ∈ ℂ_ℤ := by
    have h := iy_add_mem_integerComplement_xv3a (R := (0 : ℝ)) (y := y) hy0
    rwa [Complex.ofReal_zero, zero_add, mul_comm] at h
  have hb := belam_sub_one_bound_xv3a (z := Complex.I * (y : ℂ)) (by simp) hz
  rw [im_I_mul_real_xv3a, abs_of_pos hy0, norm_I_mul_real_xv3a hy0] at hb
  have hC : Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi * η * y))
      = Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖(1 + 2 * (Complex.I * (y : ℂ)) *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (Complex.I * (y : ℂ))) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) - 1‖ * Real.exp (-(2 * Real.pi * η * y))
      ≤ ((8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / y ^ 2) * Real.exp (-(2 * Real.pi * η * y)) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = (8 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi * η * y))) / y ^ 2 := by
        ring
    _ = (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) / y ^ 2 := by
        rw [hC]
    _ ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
        have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith [hy, hy0]
        have hpos : (0 : ℝ) < Real.exp (-(2 * Real.pi * (η - 1) * y)) := Real.exp_pos _
        have h8 : (0:ℝ) ≤ 8 / Real.pi ^ 2 := by positivity
        have h9 : (0:ℝ) < y ^ 2 := by positivity
        exact div_le_self (mul_nonneg h8 hpos.le) hy2

/-- Global continuity of the sub-one exp-damped BelamComp integrand. -/
private lemma continuous_belam_sub_one_exp_xv3a {η : ℝ} :
    Continuous (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) :=
  have h1 : Continuous (fun y : ℝ => Complex.I * (y : ℂ)) := by fun_prop
  have h2 := differentiable_belam_xv3a.continuous.comp h1
  have h3 : Continuous (fun y : ℝ => Real.exp (-(2 * Real.pi * η * y))) := by fun_prop
  have h4 : Continuous (fun y : ℝ => ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp h3
  (h2.sub continuous_const).mul h4

/-- Global continuity of the add-one exp-damped BelamComp integrand. -/
private lemma continuous_belam_add_one_exp_xv3a {η : ℝ} :
    Continuous (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) :=
  have h1 : Continuous (fun y : ℝ => Complex.I * (y : ℂ)) := by fun_prop
  have h2 := differentiable_belam_xv3a.continuous.comp h1
  have h3 : Continuous (fun y : ℝ => Real.exp (-(2 * Real.pi * η * y))) := by fun_prop
  have h4 : Continuous (fun y : ℝ => ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp h3
  (h2.add continuous_const).mul h4

/-- The `K₂` integrand is integrable on `Ioi 0` (BelamComp sub-one against exp decay). -/
private lemma integrableOn_belam_sub_one_exp_xv3a {η : ℝ} (hη : 1 < η) :
    MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have h1' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioc 0 1) :=
    ((continuous_belam_sub_one_exp_xv3a (η := η)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioi 1) := by
    have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
        have h0 : 0 < η - 1 := by linarith
        have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
        linarith) 1
    refine MeasureTheory.Integrable.mono'
      (hb.const_mul (8 / Real.pi ^ 2)) ?_ ?_
    · exact (continuous_belam_sub_one_exp_xv3a (η := η)).aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) ≤ y := hy.le
      have key := belam_sub_one_exp_tail_xv3a hη (y := y) hy1
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : Real.exp (-(2 * Real.pi * (η - 1) * y)) = Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
        ring_nf
      rw [e] at key
      exact key
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    exact Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1'.union h2'
  rw [hunion] at h
  exact h

/-- Tail bound for `BelamComp(iy) + 1` against the exponential decay, for `y ≥ 1`. -/
private lemma belam_add_one_exp_tail_xv3a {η : ℝ} (hη : 1 < η) {y : ℝ} (hy : 1 ≤ y) :
    ‖(1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) + 1‖ * Real.exp (-(2 * Real.pi * η * y))
      ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
  have hy0 : (0 : ℝ) < y := by linarith
  have hz : (Complex.I * (y : ℂ)) ∈ ℂ_ℤ := by
    have h := iy_add_mem_integerComplement_xv3a (R := (0 : ℝ)) (y := y) hy0
    rwa [Complex.ofReal_zero, zero_add, mul_comm] at h
  have hb := belam_add_one_bound_xv3a (z := Complex.I * (y : ℂ)) hz (by simp)
  rw [im_I_mul_real_xv3a, abs_of_pos hy0, norm_I_mul_real_xv3a hy0] at hb
  have hC : Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi * η * y))
      = Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
    rw [← Real.exp_add]
    ring_nf
  calc ‖(1 + 2 * (Complex.I * (y : ℂ)) *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (Complex.I * (y : ℂ))) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2) + 1‖ * Real.exp (-(2 * Real.pi * η * y))
      ≤ ((10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / y ^ 2) * Real.exp (-(2 * Real.pi * η * y)) :=
        mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = (10 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-(2 * Real.pi * η * y))) / y ^ 2 := by
        ring
    _ = (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) / y ^ 2 := by
        rw [hC]
    _ ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
        have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith [hy, hy0]
        have hpos : (0 : ℝ) < Real.exp (-(2 * Real.pi * (η - 1) * y)) := Real.exp_pos _
        have h8 : (0:ℝ) ≤ 10 / Real.pi ^ 2 := by positivity
        have h9 : (0:ℝ) < y ^ 2 := by positivity
        exact div_le_self (mul_nonneg h8 hpos.le) hy2

private lemma integrableOn_belam_add_one_exp_xv3a {η : ℝ} (hη : 1 < η) :
    MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioi 0) := by
  have h1' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioc 0 1) :=
    ((continuous_belam_add_one_exp_xv3a (η := η)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) (Set.Ioi 1) := by
    have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
        have h0 : 0 < η - 1 := by linarith
        have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
        linarith) 1
    refine MeasureTheory.Integrable.mono'
      (hb.const_mul (10 / Real.pi ^ 2)) ?_ ?_
    · exact (continuous_belam_add_one_exp_xv3a (η := η)).aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) ≤ y := hy.le
      have key := belam_add_one_exp_tail_xv3a hη (y := y) hy1
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : Real.exp (-(2 * Real.pi * (η - 1) * y)) = Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
        ring_nf
      rw [e] at key
      exact key
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    exact Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1'.union h2'
  rw [hunion] at h
  exact h

/-! ### Rectangle contour: edge limits and bridges (tag xv3a) -/

/-- The contour exponential on the imaginary axis equals the real exponential damping. -/
private lemma exp_contour_eq_ofReal_exp_xv3a {η : ℝ} (y : ℝ) :
    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ)))
      = ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
  have e3 : Complex.I * (Complex.I * (y : ℂ)) = -(y : ℂ) := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have e1 : (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ))
      = ((-2 * Real.pi * η * y : ℝ) : ℂ) := by
    calc (2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ))
        = 2 * ↑Real.pi * η * (Complex.I * (Complex.I * (y : ℂ))) := by push_cast; ring
      _ = 2 * ↑Real.pi * η * (-(y : ℂ)) := by rw [e3]
      _ = ((-2 * Real.pi * η * y : ℝ) : ℂ) := by push_cast; ring
  rw [e1]
  have e2 : (-2 * Real.pi * η * y : ℝ) = -(2 * Real.pi * η * y) := by ring
  rw [e2, ← Complex.ofReal_exp]

/-- Norm of the contour exponential on the imaginary axis. -/
private lemma norm_exp_contour_I_xv3a {η : ℝ} (y : ℝ) :
    ‖Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ)))‖
      = Real.exp (-(2 * Real.pi * η * y)) := by
  rw [exp_contour_eq_ofReal_exp_xv3a, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- `Real.exp (-(2 * π * (η - 1) * Y)) → 0` for `η > 1`. -/
private lemma tendsto_exp_neg_two_pi_xv3a {η : ℝ} (hη : 1 < η) :
    Filter.Tendsto (fun Y : ℝ => Real.exp (-(2 * Real.pi * (η - 1) * Y)))
    Filter.atTop (nhds 0) := by
  have hk : (0:ℝ) < 2 * Real.pi * (η - 1) := by
    have h0 : 0 < η - 1 := by linarith
    positivity
  have h1 : Filter.Tendsto (fun Y : ℝ => -(2 * Real.pi * (η - 1)) * Y)
      Filter.atTop Filter.atBot := by
    have hneg : -(2 * Real.pi * (η - 1)) < 0 := by linarith
    exact (Filter.tendsto_const_mul_atBot_of_neg hneg).mpr Filter.tendsto_id
  have h2 := Real.tendsto_exp_atBot.comp h1
  exact h2.congr (fun Y => by
    show Real.exp (-(2 * Real.pi * (η - 1)) * Y) = Real.exp (-(2 * Real.pi * (η - 1) * Y))
    rw [show -(2 * Real.pi * (η - 1) * Y) = -(2 * Real.pi * (η - 1)) * Y from by ring])

/-- Top edge of rectangle 1 tends to `0` as `Y → ∞` (`0 ≤ R` fixed). -/
private lemma top_edge_tendsto_xv3a {η : ℝ} (hη : 1 < η) {R : ℝ} (hR : 0 ≤ R) :
    Filter.Tendsto (fun Y : ℝ => ∫ x in (0:ℝ)..R,
      (1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
          Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I)))
    Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (a := fun Y : ℝ =>
      (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R) ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Y hY
    show ‖∫ x in (0:ℝ)..R,
        (1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
            Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))‖
        ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2) ?_).trans ?_
    · intro x hx
      have hY0 : (0:ℝ) < Y := by linarith
      have hY2 : (1:ℝ) ≤ Y ^ 2 := by nlinarith
      have hy2pos : (0:ℝ) < Y ^ 2 := by positivity
      rw [Set.uIoc_of_le hR] at hx
      obtain ⟨hx0, hxR⟩ := hx
      have hx00 : (0:ℝ) ≤ x := hx0.le
      have hz : (x:ℂ) + (Y:ℂ) * Complex.I ∈ ℂ_ℤ :=
        iy_add_mem_integerComplement_xv3a (R := x) (y := Y) hY0
      have hre : ((x:ℂ) + (Y:ℂ) * Complex.I).re = x := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : ((x:ℂ) + (Y:ℂ) * Complex.I).im = Y := by
        simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : 0 ≤ ((x:ℂ) + (Y:ℂ) * Complex.I).re := by rw [hre]; exact hx00
      have hb := belam_sub_one_bound_xv3a (z := (x:ℂ) + (Y:ℂ) * Complex.I) hzR hz
      rw [him, abs_of_pos hY0] at hb
      have hsq : Y ^ 2 ≤ ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]; nlinarith [sq_nonneg x]
      have hexp := norm_exp_contour_xv3a (η := η) x Y
      rw [Complex.norm_mul, hexp]
      have h1 : Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * η * Y)
          = Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖(1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1)‖
              * Real.exp (-2 * Real.pi * η * Y)
          ≤ ((8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * Y) / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * Y) :=
            mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = (8 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * η * Y))
              / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by ring
        _ = (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y))
              / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by rw [h1]
        _ ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hy2pos hsq
    · have e : |R - (0:ℝ)| = R := by simp [abs_of_nonneg hR]
      rw [e]
  · have hexp := tendsto_exp_neg_two_pi_xv3a hη
    have hKe : Filter.Tendsto (fun Y : ℝ =>
        (8 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)))
        Filter.atTop (nhds 0) := by
      simpa using hexp.const_mul ((8 / Real.pi ^ 2) * R)
    refine squeeze_zero' ?_ ?_ hKe
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with Y hY
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with Y hY
      have hY2 : (1:ℝ) ≤ Y ^ 2 := by nlinarith
      have hA : (0:ℝ) ≤ (8 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by
        positivity
      have e : (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R
          = ((8 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * (Y ^ 2)⁻¹ := by
        field_simp
      rw [e]
      calc ((8 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * (Y ^ 2)⁻¹
          ≤ ((8 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ hA
            exact inv_le_one_of_one_le₀ hY2
        _ = (8 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by ring

/-- Top edge of rectangle 2 tends to `0` as `Y → ∞` (`0 ≤ R` fixed). -/
private lemma top_edge_tendsto_add_xv3a {η : ℝ} (hη : 1 < η) {R : ℝ} (hR : 0 ≤ R) :
    Filter.Tendsto (fun Y : ℝ => ∫ x in (-R:ℝ)..0,
      (1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
          Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I)))
    Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (a := fun Y : ℝ =>
      (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R) ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with Y hY
    show ‖∫ x in (-R:ℝ)..0,
        (1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
            Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((x : ℂ) + (Y : ℂ) * Complex.I))‖
        ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2) ?_).trans ?_
    · intro x hx
      have hY0 : (0:ℝ) < Y := by linarith
      have hY2 : (1:ℝ) ≤ Y ^ 2 := by nlinarith
      have hy2pos : (0:ℝ) < Y ^ 2 := by positivity
      rw [Set.uIoc_of_le (by linarith : (-R : ℝ) ≤ 0)] at hx
      obtain ⟨hx0, hxR⟩ := hx
      have hx00 : x ≤ (0:ℝ) := hxR
      have hz : (x:ℂ) + (Y:ℂ) * Complex.I ∈ ℂ_ℤ :=
        iy_add_mem_integerComplement_xv3a (R := x) (y := Y) hY0
      have hre : ((x:ℂ) + (Y:ℂ) * Complex.I).re = x := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : ((x:ℂ) + (Y:ℂ) * Complex.I).im = Y := by
        simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : ((x:ℂ) + (Y:ℂ) * Complex.I).re ≤ 0 := by rw [hre]; exact hx00
      have hb := belam_add_one_bound_xv3a (z := (x:ℂ) + (Y:ℂ) * Complex.I) hz hzR
      rw [him, abs_of_pos hY0] at hb
      have hsq : Y ^ 2 ≤ ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]; nlinarith [sq_nonneg x]
      have hexp := norm_exp_contour_xv3a (η := η) x Y
      rw [Complex.norm_mul, hexp]
      have h1 : Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * η * Y)
          = Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by
        rw [← Real.exp_add]
        ring_nf
      calc ‖(1 + 2 * ((x : ℂ) + (Y : ℂ) * Complex.I) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((x : ℂ) + (Y : ℂ) * Complex.I)) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((x : ℂ) + (Y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1)‖
              * Real.exp (-2 * Real.pi * η * Y)
          ≤ ((10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * Y) / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * Y) :=
            mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = (10 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * Y) * Real.exp (-2 * Real.pi * η * Y))
              / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by ring
        _ = (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y))
              / ‖(x:ℂ) + (Y:ℂ) * Complex.I‖ ^ 2 := by rw [h1]
        _ ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hy2pos hsq
    · have e : |(0:ℝ) - (-R)| = R := by simp [abs_of_nonneg hR]
      rw [e]
  · have hexp := tendsto_exp_neg_two_pi_xv3a hη
    have hKe : Filter.Tendsto (fun Y : ℝ =>
        (10 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)))
        Filter.atTop (nhds 0) := by
      simpa using hexp.const_mul ((10 / Real.pi ^ 2) * R)
    refine squeeze_zero' ?_ ?_ hKe
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with Y hY
      positivity
    · filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with Y hY
      have hY2 : (1:ℝ) ≤ Y ^ 2 := by nlinarith
      have hA : (0:ℝ) ≤ (10 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by
        positivity
      have e : (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) / Y ^ 2 * R
          = ((10 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * (Y ^ 2)⁻¹ := by
        field_simp
      rw [e]
      calc ((10 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * (Y ^ 2)⁻¹
          ≤ ((10 / Real.pi ^ 2) * R) * Real.exp (-(2 * Real.pi * (η - 1) * Y)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ hA
            exact inv_le_one_of_one_le₀ hY2
        _ = (10 / Real.pi ^ 2) * R * Real.exp (-(2 * Real.pi * (η - 1) * Y)) := by ring

/-- Left edge of rectangle 1 (the imaginary axis) tends to the `K₂` integral as `Y → ∞`. -/
private lemma left_edge_tendsto_sub_xv3a {η : ℝ} (hη : 1 < η) :
    Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
    Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_belam_sub_one_exp_xv3a hη) Filter.tendsto_id

/-- Left edge of rectangle 2 (the imaginary axis) tends to the `K₃` integral as `Y → ∞`. -/
private lemma left_edge_tendsto_add_xv3a {η : ℝ} (hη : 1 < η) :
    Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
    Filter.atTop (nhds (∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_belam_add_one_exp_xv3a hη) Filter.tendsto_id

/-! ### Real-line theory (tag xv3a) -/

private lemma b_c_ofReal_xv3a (x : ℝ) :
    (1 + 2 * (Complex.sin (↑Real.pi * (x : ℂ)) / ↑Real.pi) ^ 2 *
        (1 / (x : ℂ) - ∑' n : ℕ, ((x : ℂ) + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))
      = ((1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
          (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) : ℝ) : ℂ) := by
  have hq : (∑' n : ℕ, (((x : ℂ) + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))
      = ((∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have hcast : ((x : ℂ) + ((n + 1 : ℕ) : ℂ)) = (((x + (n + 1 : ℕ) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    push_cast
    rfl
  rw [hq, sin_pi_ofReal_xv3a]
  push_cast
  ring

private lemma reflection_real_xv3a {x : ℝ} (hx : x ∉ Set.range ((↑) : ℤ → ℝ)) :
    (1 + 2 * (Real.sin (Real.pi * (-x)) / Real.pi) ^ 2 *
        (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      = -(1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
          (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
        + 2 * (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by
  have hz : ((x : ℂ)) ∈ ℂ_ℤ := by
    intro hcls
    apply hx
    obtain ⟨n, hn⟩ := hcls
    refine ⟨n, ?_⟩
    have h4 : ((n : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
      rw [show ((n : ℝ) : ℂ) = ((n : ℤ) : ℂ) by push_cast; ring, hn]
    exact Complex.ofReal_injective h4
  have hneg : (-x) ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨n, hn⟩
    apply hx
    refine ⟨-n, by push_cast; linarith [hn]⟩
  apply Complex.ofReal_injective
  have hR := reflection_xv3a hz
  push_cast at hR
  push_cast
  rw [hR]

private lemma g_c_ofReal_xv3a (x : ℝ) :
    ((1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)
      = 1 / (x : ℂ) - ∑' n : ℕ, ((x : ℂ) + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2 := by
  have hq : (∑' n : ℕ, (((x : ℂ) + ((n + 1 : ℕ) : ℂ))⁻¹ ^ 2))
      = ((∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have hcast : ((x : ℂ) + ((n + 1 : ℕ) : ℂ)) = (((x + (n + 1 : ℕ) : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    push_cast
    rfl
  rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, hq]

private lemma g_tail_ofReal_xv3a (x : ℝ) :
    ((∑' n : ℕ, ((x + (n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (x + (n + 2 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
      = ∑' n : ℕ, 1 / (((x : ℂ) + ((n + 1 : ℕ) : ℂ)) ^ 2 * ((x : ℂ) + ((n + 2 : ℕ) : ℂ))) := by
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have hcast1 : ((x : ℂ) + ((n + 1 : ℕ) : ℂ)) = (((x + (n + 1 : ℕ) : ℝ)) : ℂ) := by
    push_cast
    ring
  have hcast2 : ((x : ℂ) + ((n + 2 : ℕ) : ℂ)) = (((x + (n + 2 : ℕ) : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hcast1, hcast2, one_div, mul_inv, inv_pow]
  push_cast
  rfl

/-- `0 ≤ G(x)` for `x > 0` (termwise comparison with the telescoping `1/(x+n) - 1/(x+n+1)`). -/
private lemma g_real_nonneg_xv3a {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  have hxn : ∀ n : ℕ, (0:ℝ) < x + (n : ℝ) := fun n => by positivity
  have hxn1 : ∀ n : ℕ, (0:ℝ) < x + ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  have hle : ∀ n : ℕ, (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ (x + (n : ℝ))⁻¹ - (x + ((n + 1 : ℕ) : ℝ))⁻¹ := by
    intro n
    have e : (x + (n : ℝ))⁻¹ - (x + ((n + 1 : ℕ) : ℝ))⁻¹
        = 1 / ((x + (n : ℝ)) * (x + ((n + 1 : ℕ) : ℝ))) := by
      rw [inv_sub_inv (hxn n).ne' (hxn1 n).ne']
      have h1 : (x + ((n + 1 : ℕ) : ℝ)) - (x + (n : ℝ)) = 1 := by push_cast; ring
      rw [h1]
    calc (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 = 1 / (x + ((n + 1 : ℕ) : ℝ)) ^ 2 := by rw [inv_pow, one_div]
      _ ≤ 1 / ((x + (n : ℝ)) * (x + ((n + 1 : ℕ) : ℝ))) := by
          apply one_div_le_one_div_of_le (by positivity)
          have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
          have hge : (x + (n : ℝ)) ≤ (x + ((n + 1 : ℕ) : ℝ)) := by linarith
          nlinarith [hxn n, hxn1 n]
      _ = (x + (n : ℝ))⁻¹ - (x + ((n + 1 : ℕ) : ℝ))⁻¹ := e.symm
  have hp : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
    have h2 : Summable fun n : ℕ => ((n : ℝ))⁻¹ ^ 2 :=
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).congr (fun n => (inv_pow _ _).symm)
    exact (summable_nat_add_iff 1 (f := fun n : ℕ => ((n : ℝ))⁻¹ ^ 2)).mpr h2
  have hfsum : Summable fun n : ℕ => (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hp
    intro n
    have h1 : ((n + 1 : ℕ) : ℝ) ≤ x + ((n + 1 : ℕ) : ℝ) := by linarith
    have h2 : (x + ((n + 1 : ℕ) : ℝ))⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) h1
    exact pow_le_pow_left₀ (by positivity) h2 2
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ 1 / x := by
    intro N
    have htel : ∑ n ∈ Finset.range N, ((x + (n : ℝ))⁻¹ - (x + ((n + 1 : ℕ) : ℝ))⁻¹)
        = (x + (0 : ℝ))⁻¹ - (x + (N : ℝ))⁻¹ := by
      have h := Finset.sum_range_sub' (fun k => (x + (k : ℝ))⁻¹) N
      simpa using h
    calc ∑ n ∈ Finset.range N, (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2
        ≤ ∑ n ∈ Finset.range N, ((x + (n : ℝ))⁻¹ - (x + ((n + 1 : ℕ) : ℝ))⁻¹) :=
          Finset.sum_le_sum fun n _ => hle n
      _ = (x + (0 : ℝ))⁻¹ - (x + (N : ℝ))⁻¹ := htel
      _ = 1 / x - (x + (N : ℝ))⁻¹ := by rw [add_zero, one_div]
      _ ≤ 1 / x := by
          have h2 : (0:ℝ) ≤ (x + (N : ℝ))⁻¹ := inv_nonneg.mpr (by positivity)
          linarith
  have hQle : ∑' n : ℕ, (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ 1 / x := by
    have hlim := hfsum.hasSum.tendsto_sum_nat
    exact le_of_tendsto hlim (Filter.Eventually.of_forall hpart)
  linarith

/-- `0 ≤ G(x) ≤ 1/(x(x+1))` for `x > 0` (upper bound via the telescoped identity). -/
private lemma g_real_le_xv3a {x : ℝ} (hx : 0 < x) :
    1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / (x * (x + 1)) := by
  have hne0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hne1 : (x : ℂ) + 1 ≠ 0 := by
    intro h0
    have h := congrArg Complex.re h0
    simp [Complex.add_re] at h
    linarith
  have hzR : 0 ≤ ((x : ℂ)).re := by simp [Complex.ofReal_re, le_of_lt hx]
  have hid := g_ident_xv3a hne0 hne1 hzR
  rw [← g_c_ofReal_xv3a x, ← g_tail_ofReal_xv3a x] at hid
  have hcast : ((1 : ℂ) / ((x : ℂ) * ((x : ℂ) + 1))) = (((1 / (x * (x + 1))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul]
    push_cast
    ring
  rw [hcast, ← Complex.ofReal_sub] at hid
  have hid' : (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      = 1 / (x * (x + 1)) - ∑' n : ℕ, ((x + (n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (x + (n + 2 : ℕ) : ℝ)⁻¹ :=
    Complex.ofReal_injective hid
  have htail_nn : (0 : ℝ) ≤ ∑' n : ℕ, ((x + (n + 1 : ℕ) : ℝ))⁻¹ ^ 2 * (x + (n + 2 : ℕ) : ℝ)⁻¹ :=
    tsum_nonneg fun n => by positivity
  rw [hid']
  linarith [htail_nn]

/-- `0 ≤ G(-x) ≤ 1/x²` on the left half-line (via `g_real_le` and `x(x+1)` growth). -/
private lemma g_real_neg_le_xv3a {x : ℝ} (hx : 0 < x) :
    1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / x ^ 2 := by
  have h := g_real_le_xv3a hx
  have hx1 : (0:ℝ) < x * (x + 1) := by positivity
  have h2 : 1 / (x * (x + 1)) ≤ 1 / x ^ 2 := by
    rw [div_le_div_iff₀ hx1 (by positivity)]
    nlinarith [hx, sq_nonneg x]
  exact le_trans h h2

/-- The real reflection identity for `x < 0`, non-integer: `B(x) = -1 + 2(sin²/π²)(1/x² - G(-x))`. -/
private lemma b_real_neg_xv3a {x : ℝ} (hx : x < 0) (hxni : x ∉ Set.range ((↑) : ℤ → ℝ)) :
    1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      = -1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x ^ 2 - (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
  have h := reflection_real_xv3a (show (-x) ∉ Set.range ((↑) : ℤ → ℝ) from by
    rintro ⟨m, hm⟩
    apply hxni
    exact ⟨-m, by push_cast at hm ⊢; linarith⟩)
  rw [neg_neg] at h
  have e1' : (Real.sin (Real.pi * -x) / Real.pi) ^ 2
      = (Real.sin (Real.pi * x) / Real.pi) ^ 2 := by
    rw [mul_neg, Real.sin_neg, div_pow, div_pow, neg_pow_two]
  have e2' : (Real.sin (Real.pi * -x) / (Real.pi * -x)) ^ 2
      = (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by
    rw [mul_neg, Real.sin_neg, neg_div_neg_eq]
  rw [e1', e2'] at h
  have e3 : (-1 : ℝ) + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
      (1 / x ^ 2 - (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
    = -(1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      + 2 * (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2 := by
    rw [div_pow, div_pow]
    field_simp [show x ≠ 0 from ne_of_lt hx]
    ring
  rw [e3]
  exact h

private lemma exists_pos_dist_int_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∃ r > 0, ∀ x : ℝ, |x - x₀| < r → x ∉ Set.range ((↑) : ℤ → ℝ) := by
  have hm : x₀ ≠ ((⌊x₀⌋ : ℤ) : ℝ) := fun h => hx ⟨⌊x₀⌋, h.symm⟩
  have hmc : x₀ ≠ ((⌈x₀⌉ : ℤ) : ℝ) := fun h => hx ⟨⌈x₀⌉, h.symm⟩
  have h1 : (0 : ℝ) < x₀ - ((⌊x₀⌋ : ℤ) : ℝ) :=
    lt_of_le_of_ne' (sub_nonneg.mpr (Int.floor_le x₀)) fun h => hm (by linarith)
  have h2 : (0 : ℝ) < ((⌈x₀⌉ : ℤ) : ℝ) - x₀ :=
    lt_of_le_of_ne' (sub_nonneg.mpr (Int.le_ceil x₀)) fun h => hmc (by linarith)
  have hmin : 0 < min (x₀ - ((⌊x₀⌋ : ℤ) : ℝ)) (((⌈x₀⌉ : ℤ) : ℝ) - x₀) := lt_min h1 h2
  refine ⟨min (x₀ - ((⌊x₀⌋ : ℤ) : ℝ)) (((⌈x₀⌉ : ℤ) : ℝ) - x₀) / 2, half_pos hmin, ?_⟩
  rintro x hx' ⟨k, rfl⟩
  have hxc : |x₀ - (k : ℝ)| < min (x₀ - ((⌊x₀⌋ : ℤ) : ℝ)) (((⌈x₀⌉ : ℤ) : ℝ) - x₀) / 2 := by
    rwa [abs_sub_comm] at hx'
  rcases lt_or_ge k (⌊x₀⌋ + 1) with hk | hk
  · have hkR : (k : ℝ) ≤ ((⌊x₀⌋ : ℤ) : ℝ) := by exact_mod_cast (by omega : k ≤ ⌊x₀⌋)
    have hnn : (0:ℝ) ≤ x₀ - (k : ℝ) := by
      have hfloor := Int.floor_le x₀
      linarith
    rw [abs_of_nonneg hnn] at hxc
    have h3 : min (x₀ - ((⌊x₀⌋ : ℤ) : ℝ)) (((⌈x₀⌉ : ℤ) : ℝ) - x₀) ≤ x₀ - ((⌊x₀⌋ : ℤ) : ℝ) :=
      min_le_left _ _
    linarith
  · have hk' : ⌈x₀⌉ ≤ k := by
      rw [(Int.ceil_eq_floor_add_one_iff_notMem x₀).mpr hx]
      exact hk
    have hkR : ((⌈x₀⌉ : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
    have hnn : x₀ - (k : ℝ) ≤ 0 := by
      have hceil := Int.le_ceil x₀
      linarith
    rw [abs_of_nonpos hnn] at hxc
    have h3 : min (x₀ - ((⌊x₀⌋ : ℤ) : ℝ)) (((⌈x₀⌉ : ℤ) : ℝ) - x₀) ≤ ((⌈x₀⌉ : ℤ) : ℝ) - x₀ :=
      min_le_right _ _
    linarith

private lemma exists_closedBall_avoid_int_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∃ r > 0, ∀ x ∈ Metric.closedBall x₀ (r / 2), x ∉ Set.range ((↑) : ℤ → ℝ) := by
  obtain ⟨r, hr, hav⟩ := exists_pos_dist_int_xv3a hx
  refine ⟨r, hr, fun x hx' => hav x ?_⟩
  have h1 := Metric.mem_closedBall.mp hx'
  rw [Real.dist_eq] at h1
  exact lt_of_le_of_lt h1 (half_lt_self hr)

private lemma continuousOn_q_xv3a {K : Set ℝ} (hKc : IsCompact K)
    (hK : ∀ x ∈ K, ∀ n : ℕ, x + ((n + 1 : ℕ) : ℝ) ≠ 0) :
    ContinuousOn (fun x : ℝ => ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact continuousOn_empty _
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
  have hRn : ∀ x ∈ K, |x| ≤ R := fun x hx => by
    have h := hR x hx
    rwa [Real.norm_eq_abs] at h
  set N : ℕ := ⌈2 * (R + 1)⌉₊ + 1 with hNdef
  have hN : (2 * (R + 1)) ≤ (N : ℝ) := by
    have h := Nat.le_ceil (2 * (R + 1))
    have h2 : (⌈2 * (R + 1)⌉₊ : ℝ) ≤ ((⌈2 * (R + 1)⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    rw [hNdef]; exact h.trans h2
  have hpos : ∀ n : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d ≤ |x + (n + 1 : ℕ)| := by
    intro n
    have hfc : ContinuousOn (fun w : ℝ => |w + (n + 1 : ℕ)|) K := by fun_prop
    obtain ⟨d, hdK, hdle⟩ := (hKc.image_of_continuousOn hfc).exists_isLeast (hne.image _)
    obtain ⟨w₀, hw₀K, hw₀d⟩ := hdK
    have hw₀0 : w₀ + ((n + 1 : ℕ) : ℝ) ≠ 0 := hK w₀ hw₀K n
    have hdpos : 0 < d := by
      rw [← hw₀d]
      exact abs_pos.mpr (by
        intro h
        apply hw₀0
        linarith)
    exact ⟨d, hdpos, fun z hz => hdle ⟨z, hz, rfl⟩⟩
  choose df hdp hdle using hpos
  set s : Set ℕ := {n : ℕ | n ≤ N} with hsdef
  have hsfin : s.Finite := by
    apply Set.Finite.subset (Finset.Iic N).finite_toSet
    intro n hn
    simp [hsdef] at hn ⊢
    exact hn
  have hsne : s.Nonempty := ⟨0, by simp [hsdef]⟩
  obtain ⟨n0, hn0S, hn0min⟩ := Set.exists_min_image _ df hsfin hsne
  set d0 : ℝ := df n0 with hd0def
  have hd0 : 0 < d0 := hdp n0
  have hd0le : ∀ n ∈ s, d0 ≤ df n := by
    intro n hn
    exact hn0min n hn
  refine continuousOn_tsum (u := fun n : ℕ => (if n + 1 ≤ N then (d0⁻¹) ^ 2 else 0) + 4 / (((n : ℝ) + 1) ^ 2))
    (fun n : ℕ => ?_) ?_ ?_
  · have hdp' := hdp n
    have hdle' := hdle n
    have hcont : ContinuousOn (fun x : ℝ => (x + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2) K := by
      have h1 : ContinuousOn (fun x : ℝ => x + ((n + 1 : ℕ) : ℝ)) K := by fun_prop
      have h2 : ContinuousOn (fun x : ℝ => (x + ((n + 1 : ℕ) : ℝ))⁻¹) K :=
        h1.inv₀ (fun x hx => abs_ne_zero.mp (ne_of_gt (lt_of_lt_of_le hdp' (hdle' x hx))))
      exact h2.pow 2
    exact hcont
  · have hsum1 : Summable fun n : ℕ => (if n + 1 ≤ N then (d0⁻¹) ^ 2 else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.Iic N)
      intro n hn
      have hn' : n > N := by
        by_contra h'
        push_neg at h'
        exact hn (Finset.mem_Iic.mpr h')
      have hnot : ¬ (n + 1 ≤ N) := by omega
      rw [if_neg hnot]
    have hsum2 : Summable fun n : ℕ => (4 : ℝ) / (((n : ℝ) + 1) ^ 2) := by
      have h2 := (summable_nat_add_iff 1 (f := fun m : ℕ => ((m : ℝ) ^ 2)⁻¹)).mpr
        ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num))
      have h3 : (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) = fun n : ℕ => ((n : ℝ) + 1)⁻¹ ^ 2 := by
        funext n
        push_cast
        rw [inv_pow]
      rw [h3] at h2
      exact (h2.mul_left (4 : ℝ)).congr fun n => by rw [div_eq_mul_inv, inv_pow]
    exact hsum1.add hsum2
  · intro n x hx
    by_cases hnN : n + 1 ≤ N
    · have hnmem : n ∈ s := by
        simp [hsdef]
        omega
      have hge : d0 ≤ df n := hd0le n hnmem
      have habs : d0 ≤ |x + ((n + 1 : ℕ) : ℝ)| := le_trans hge (hdle n x hx)
      have hpos2 : (0 : ℝ) < |x + ((n + 1 : ℕ) : ℝ)| := lt_of_lt_of_le hd0 habs
      rw [Real.norm_eq_abs, abs_pow, abs_inv, if_pos hnN]
      have hinv : |x + ((n + 1 : ℕ) : ℝ)|⁻¹ ≤ d0⁻¹ := inv_anti₀ hd0 habs
      calc |x + ((n + 1 : ℕ) : ℝ)|⁻¹ ^ 2 ≤ d0⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hinv 2
        _ ≤ (d0⁻¹) ^ 2 + 4 / (((n : ℝ) + 1) ^ 2) := by
            exact le_add_of_nonneg_right (by positivity)
    · have hxR := hRn x hx
      have habs : |x + ((n + 1 : ℕ) : ℝ)| ≥ ((n + 1 : ℕ) : ℝ) - R := by
        have h1 : |x + ((n + 1 : ℕ) : ℝ)| ≥ x + ((n + 1 : ℕ) : ℝ) := le_abs_self _
        have h4 : x ≥ -|x| := neg_abs_le x
        linarith
      have hge2 : ((n + 1 : ℕ) : ℝ) ≥ 2 * (R + 1) := by
        have h5 : ¬ (n + 1 ≤ N) := hnN
        have h6 : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega)
        calc 2 * (R + 1) ≤ (N : ℝ) := hN
          _ ≤ (n + 1 : ℕ) := h6
      obtain ⟨w₀, hw₀⟩ := hne
      have hR0 : (0:ℝ) ≤ R := le_trans (by positivity : (0:ℝ) ≤ ‖w₀‖) (hR w₀ hw₀)
      have hn2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by linarith [hge2, hR0]
      have hdiv : ((n + 1 : ℕ) : ℝ) - R ≥ (((n + 1 : ℕ) : ℝ)) / 2 := by
        have h6 : R ≤ ((n + 1 : ℕ) : ℝ) / 2 - 1 := by linarith [hge2, hR0]
        linarith
      have habs2 : |x + ((n + 1 : ℕ) : ℝ)| ≥ (((n + 1 : ℕ) : ℝ)) / 2 := by linarith [habs, hdiv]
      have habspos : (0:ℝ) < |x + ((n + 1 : ℕ) : ℝ)| :=
        lt_of_lt_of_le (by positivity) habs2
      have hp2 : (0:ℝ) < 2 / ((n + 1 : ℕ) : ℝ) := by positivity
      have h7 : (2 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity : (0:ℝ) < ((n + 1 : ℕ) : ℝ)) (by positivity)]
        nlinarith [hn2]
      have hinv : |x + ((n + 1 : ℕ) : ℝ)|⁻¹ ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
        have h1 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        rw [le_div_iff₀ h1, inv_mul_le_iff₀ habspos]
        linarith [habs2]
      rw [Real.norm_eq_abs, abs_pow, abs_inv, if_neg hnN, zero_add]
      have h10 : |x + ((n + 1 : ℕ) : ℝ)|⁻¹ ^ 2 ≤ (2 / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      have e2 : (2 / ((n + 1 : ℕ) : ℝ)) ^ 2 = 4 / (((n : ℝ) + 1) ^ 2) := by
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 from by norm_num]
        congr 2
        push_cast
        ring
      rwa [e2] at h10

/-- A punctured limit converges on the whole neighborhood when the point value agrees. -/
private lemma punctured_tendsto_nhds_xv3a {f : ℝ → ℝ} {j c : ℝ}
    (h1 : Filter.Tendsto f (nhdsWithin j {j}ᶜ) (nhds c)) (h2 : f j = c) :
    Filter.Tendsto f (nhds j) (nhds c) := by
  have heq : nhds j = nhdsWithin j {j}ᶜ ⊔ pure j := by
    apply le_antisymm
    · intro U hU
      rw [Filter.mem_sup] at hU
      obtain ⟨hV, hW⟩ := hU
      obtain ⟨t, ht, htU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
      have hju : j ∈ U := Filter.mem_pure.mp hW
      have htU' : t ⊆ U := by
        intro y hy
        by_cases hyj : y = j
        · rw [hyj]; exact hju
        · exact htU ⟨hy, by simpa [Set.mem_compl_singleton_iff] using hyj⟩
      exact Filter.mem_of_superset ht htU'
    · intro U hU
      rw [Filter.mem_sup]
      exact ⟨mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨U, hU, Set.inter_subset_left⟩,
        Filter.mem_pure.mpr (mem_of_mem_nhds hU)⟩
  rw [heq]
  refine Filter.Tendsto.sup h1 ?_
  exact h2 ▸ tendsto_pure_nhds f j

/-- `Q(x) = Σ' n, (x + (n+1))⁻¹^2` continuous off the negative integers and `0`. -/
private lemma continuousAt_q_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ContinuousAt (fun x : ℝ => ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) x₀ := by
  obtain ⟨r, hr, hav⟩ := exists_closedBall_avoid_int_xv3a hx
  have hK : ∀ x ∈ Metric.closedBall x₀ (r / 2), ∀ n : ℕ, x + ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    intro x hx' n h0
    apply hav x hx'
    refine ⟨-((n : ℤ) + 1), ?_⟩
    push_cast at h0 ⊢
    linarith [h0]
  have h := (continuousOn_q_xv3a (K := Metric.closedBall x₀ (r / 2))
    (isCompact_closedBall _ _) hK).continuousAt (Metric.closedBall_mem_nhds x₀ (half_pos hr))
  exact h

private lemma continuousAt_q_zero_xv3a :
    ContinuousAt (fun x : ℝ => ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) 0 := by
  have hK : ∀ x ∈ Set.Icc (-1/2 : ℝ) 1, ∀ n : ℕ, x + ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    intro x hx n h0
    have h1 : (1:ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have h2 : -1/2 ≤ x := hx.1
    linarith
  have h := (continuousOn_q_xv3a (K := Set.Icc (-1/2 : ℝ) 1) isCompact_Icc hK).continuousAt
    (Icc_mem_nhds (show -1/2 < (0:ℝ) by norm_num) (show (0:ℝ) < 1 by norm_num))
  simpa using h

private lemma continuousAt_g_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ContinuousAt (fun x : ℝ => 1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) x₀ := by
  have hne : x₀ ≠ 0 := fun h => hx ⟨0, by simp [h]⟩
  exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x₀).div continuousAt_id hne).sub
    (continuousAt_q_xv3a hx)

private lemma continuousAt_b_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ContinuousAt (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
      * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) x₀ := by
  have hc := continuousAt_g_xv3a hx
  have h1 : ContinuousAt (fun x : ℝ => (Real.sin (Real.pi * x) / Real.pi) ^ 2) x₀ :=
    (((Real.continuous_sin.comp
      ((continuous_const : Continuous fun _ : ℝ => Real.pi).mul continuous_id)).div_const
        Real.pi).pow 2).continuousAt
  exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) x₀).add
    (((continuousAt_const : ContinuousAt (fun _ : ℝ => (2:ℝ)) x₀).mul h1).mul hc)

private lemma continuousAt_q_of_gt_xv3a {x₀ : ℝ} (hx : 0 < x₀) :
    ContinuousAt (fun x : ℝ => ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) x₀ := by
  have hK : ∀ x ∈ Set.Icc (x₀ / 2) (x₀ + 1), ∀ n : ℕ, x + ((n + 1 : ℕ) : ℝ) ≠ 0 := by
    intro x hx' n h0
    have h3 : x ≥ x₀ / 2 := hx'.1
    have h1 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have h := (continuousOn_q_xv3a (K := Set.Icc (x₀ / 2) (x₀ + 1)) isCompact_Icc hK).continuousAt
    (Icc_mem_nhds (show x₀ / 2 < x₀ by linarith) (show x₀ < x₀ + 1 by linarith))
  simpa using h

private lemma tendsto_sin_pi_sq_of_vertex_xv3a {j : ℤ} :
    Filter.Tendsto (fun x : ℝ => Real.sin (Real.pi * (x - j)) ^ 2) (nhds (j : ℝ)) (nhds 0) := by
  have hcont : ContinuousAt (fun x : ℝ => Real.sin (Real.pi * (x - j))) (j : ℝ) :=
    (Real.continuous_sin.comp ((continuous_const : Continuous fun _ : ℝ => Real.pi).mul
      (continuous_id.sub continuous_const))).continuousAt
  have h0 : Real.sin (Real.pi * ((j : ℝ) - j)) = 0 := by simp
  have h1 := hcont.tendsto
  rw [show Real.sin (Real.pi * ((j : ℝ) - j)) = (0 : ℝ) from by simp] at h1
  simpa using h1.pow 2

private lemma tendsto_sin_pi_sq_of_int_xv3a {j : ℤ} :
    Filter.Tendsto (fun x : ℝ => Real.sin (Real.pi * x) ^ 2) (nhds (j : ℝ)) (nhds 0) := by
  have hEq : (fun x : ℝ => Real.sin (Real.pi * x) ^ 2)
      = fun x : ℝ => (((-1 : ℝ) ^ j) * Real.sin (Real.pi * (x - j))) ^ 2 := by
    funext x
    congr 1
    have h3 : Real.pi * x = Real.pi * ((x : ℝ) - j) + j * Real.pi := by
      push_cast
      ring
    rw [h3, Real.sin_add, Real.sin_int_mul_pi, Real.cos_int_mul_pi, mul_zero, add_zero,
      mul_comm]
  rw [hEq]
  have h6 : (fun x : ℝ => (((-1 : ℝ) ^ j) * Real.sin (Real.pi * (x - j))) ^ 2)
      = fun x : ℝ => ((-1 : ℝ) ^ j) ^ 2 * Real.sin (Real.pi * (x - j)) ^ 2 := by
    funext x
    rw [mul_pow]
  rw [h6]
  have h7 := (tendsto_sin_pi_sq_of_vertex_xv3a (j := j)).const_mul (((-1 : ℝ) ^ j) ^ 2)
  simpa using h7

private lemma tendsto_sinc_sq_of_int_xv3a {j : ℤ} :
    Filter.Tendsto (fun x : ℝ => (Real.sin (Real.pi * x) / Real.pi) ^ 2) (nhds (j : ℝ)) (nhds 0) := by
  have hsin := tendsto_sin_pi_sq_of_int_xv3a (j := j)
  have hsin2 := hsin.div_const (Real.pi ^ 2)
  have e : (fun x : ℝ => (Real.sin (Real.pi * x) / Real.pi) ^ 2)
      = fun x : ℝ => Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2 := by
    funext x
    rw [div_pow]
  rw [zero_div] at hsin2
  exact e ▸ hsin2

/-- `B(x) → 1` as `x → j`, `j ≥ 1` an integer. -/
private lemma tendsto_b_of_pos_int_xv3a {j : ℤ} (hj : 0 < j) :
    Filter.Tendsto (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      (nhds (j : ℝ)) (nhds 1) := by
  have hsin2 := tendsto_sinc_sq_of_int_xv3a (j := j)
  have h2 : Filter.Tendsto (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2)
      (nhds (j : ℝ)) (nhds 0) := by
    simpa using hsin2.const_mul 2
  have hG : ContinuousAt (fun x : ℝ => 1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      (j : ℝ) := by
    have hne : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
    exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) (j : ℝ)).div continuousAt_id hne
      |>.sub (continuousAt_q_of_gt_xv3a (x₀ := (j : ℝ)) (by exact_mod_cast hj))
  have h3 := h2.mul hG.tendsto
  simpa [mul_zero, add_zero] using Filter.Tendsto.const_add (1 : ℝ) h3

private lemma bfun_pos_int_xv3a {j : ℤ} (hj : 0 < j) : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (j : ℝ) = 1 := by
  rw [bfun_at_int_xv3a, ite_eq_right hj.ne', show (Int.sign j : ℤ) = 1 from Int.sign_eq_one_of_pos hj]
  norm_num

private lemma bfun_zero_xv3a : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (0 : ℝ) = 1 := by
  have h := bfun_at_int_xv3a (0 : ℤ)
  simpa using h

private lemma bfun_neg_int_xv3a {j : ℤ} (hj : j < 0) : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (j : ℝ) = -1 := by
  rw [bfun_at_int_xv3a, ite_eq_right hj.ne, show (Int.sign j : ℤ) = -1 from Int.sign_eq_neg_one_of_neg hj]
  norm_num

/-- `x ∉ ℤ` eventually holds near an integer (punctured). -/
private lemma eventuallyEq_bfun_of_not_mem_int_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ∀ᶠ x in nhds x₀, (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x
      = 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
  obtain ⟨r, hr, hav⟩ := exists_closedBall_avoid_int_xv3a hx
  filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hr)] with x hx'
  have hxnij : x ∉ Set.range ((↑) : ℤ → ℝ) := hav x hx'
  have hxnij2 : ¬(∃ m : ℤ, ((m : ℝ) = x)) := fun h => hxnij h
  exact dite_eq_right hxnij2

private lemma not_mem_int_of_mem_ball_of_int_xv3a {j : ℤ} {x : ℝ} (hxj : x ≠ (j : ℝ))
    (hxball : x ∈ Metric.ball (j : ℝ) (1/2)) : x ∉ Set.range ((↑) : ℤ → ℝ) := by
  intro hcls
  obtain ⟨k, hk⟩ := hcls
  have h1 : |x - (j : ℝ)| < 1/2 := by
    have h2 := Metric.mem_ball.mp hxball
    rwa [Real.dist_eq] at h2
  have h10 : |((k - j : ℤ) : ℝ)| < 1/2 := by
    have e : ((k - j : ℤ) : ℝ) = (k : ℝ) - (j : ℝ) := by push_cast; ring
    rw [e]
    rwa [← hk] at h1
  have h11 : |((k - j : ℤ) : ℝ)| < 1 := by linarith [h10]
  have h12 : |k - j| < 1 := by exact_mod_cast h11
  have h13 : |k - j| = 0 := by
    by_contra h15
    have h16 : 1 ≤ |k - j| := Int.one_le_abs (abs_ne_zero.mp h15)
    omega
  have h17 : k - j = 0 := abs_eq_zero.mp h13
  have h18 : x = (j : ℝ) := by
    have h19 : k = j := by omega
    rw [← hk, h19]
  exact hxj h18

private lemma tendsto_bfun_of_pos_int_xv3a {j : ℤ} (hj : 0 < j) :
    Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ) (nhds 1) := by
  have hB' := (tendsto_b_of_pos_int_xv3a hj).mono_left (nhdsWithin_le_nhds (s := {(j : ℝ)}ᶜ))
  have hEq : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) =ᶠ[nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ] (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
    have hball : Metric.ball (j : ℝ) (1/2) ∈ nhds (j : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
    have hball' : Metric.ball (j : ℝ) (1/2) ∩ {(j : ℝ)}ᶜ ∈ nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ hball
    filter_upwards [hball'] with x hx
    obtain ⟨hxball, hxj⟩ := hx
    have hxnij := not_mem_int_of_mem_ball_of_int_xv3a hxj hxball
    have hxnij2 : ¬(∃ m : ℤ, ((m : ℝ) = x)) := fun h => hxnij h
    exact dite_eq_right hxnij2
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) hB'

private lemma tendsto_bfun_of_neg_int_xv3a {j : ℤ} (hj : j < 0) :
    Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ) (nhds (-1)) := by
  have hsin2 := tendsto_sinc_sq_of_int_xv3a (j := j)
  have hsin2' := hsin2.mono_left (nhdsWithin_le_nhds (s := {(j : ℝ)}ᶜ))
  have hG : ContinuousAt (fun x : ℝ => 1 / x ^ 2 - (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) (j : ℝ) := by
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne
    refine ContinuousAt.sub ?_ ?_
    · exact (continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) (j : ℝ)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hj0)
    · have hneg : ContinuousAt (fun x : ℝ => -x) (j : ℝ) := continuousAt_id.neg
      have hpos : (0:ℝ) < -(j : ℝ) := by exact_mod_cast (neg_pos.mpr hj)
      have h1 : ContinuousAt (fun y : ℝ => 1 / y - ∑' n : ℕ, (y + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) (-(j : ℝ)) :=
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1:ℝ)) (-(j:ℝ))).div continuousAt_id hpos.ne').sub
          (continuousAt_q_of_gt_xv3a hpos)
      exact h1.comp hneg
  have hG' := hG.tendsto.mono_left (nhdsWithin_le_nhds (s := {(j : ℝ)}ᶜ))
  have h3 := (hsin2'.const_mul (2:ℝ)).mul hG'
  have hlim : Filter.Tendsto (fun x : ℝ => -1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x ^ 2 - (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)))
      (nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ) (nhds (-1)) := by
    have h4 := Filter.Tendsto.const_add (-1 : ℝ) h3
    simpa [mul_zero, add_zero] using h4
  have hcongr : (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) =ᶠ[nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ]
      (fun x : ℝ => -1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x ^ 2 - (1 / (-x) - ∑' n : ℕ, ((-x) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := by
    have hball : Metric.ball (j : ℝ) (1/2) ∈ nhds (j : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
    have hball' : Metric.ball (j : ℝ) (1/2) ∩ {(j : ℝ)}ᶜ ∈ nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ hball
    filter_upwards [hball'] with x hx
    obtain ⟨hxball, hxj⟩ := hx
    have hxnij : x ∉ Set.range ((↑) : ℤ → ℝ) := not_mem_int_of_mem_ball_of_int_xv3a hxj hxball
    have hjle : (j : ℝ) ≤ -1 := by
      have : j ≤ -1 := by omega
      exact_mod_cast this
    have hdist := Metric.mem_ball.mp hxball
    rw [Real.dist_eq] at hdist
    have hxlt : x < 0 := by
      have h2 := (abs_lt.mp hdist).2
      linarith
    exact b_real_neg_xv3a hxlt hxnij
  have hform : Filter.Tendsto (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      (nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ) (nhds (-1)) :=
    Filter.Tendsto.congr' (Filter.EventuallyEq.symm hcongr) hlim
  have hEq : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) =ᶠ[nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ] (fun x : ℝ => 1 +
      2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
    have hball : Metric.ball (j : ℝ) (1/2) ∈ nhds (j : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
    have hball' : Metric.ball (j : ℝ) (1/2) ∩ {(j : ℝ)}ᶜ ∈ nhdsWithin (j : ℝ) {(j : ℝ)}ᶜ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ hball
    filter_upwards [hball'] with x hx
    obtain ⟨hxball, hxj⟩ := hx
    have hxnij := not_mem_int_of_mem_ball_of_int_xv3a hxj hxball
    have hxnij2 : ¬(∃ m : ℤ, ((m : ℝ) = x)) := fun h => hxnij h
    exact dite_eq_right hxnij2
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) hform

private lemma tendsto_bfun_zero_xv3a :
    Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hQcont := continuousAt_q_zero_xv3a
  have hQb : ∀ᶠ x in nhds (0 : ℝ),
      |∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2|
        ≤ |∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1 := by
    have h3 := Metric.tendsto_nhds.mp hQcont.abs.tendsto 1 zero_lt_one
    filter_upwards [h3] with x hx
    rw [Real.dist_eq, abs_lt] at hx
    linarith
  have hQb' := hQb.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hsinle : ∀ x : ℝ, |Real.sin (Real.pi * x)| ≤ Real.pi * |x| := by
    intro x
    have h1 := Real.abs_sin_le_abs (x := Real.pi * x)
    rwa [abs_mul, abs_of_pos Real.pi_pos] at h1
  have hsin2 : Filter.Tendsto (fun x : ℝ => (Real.sin (Real.pi * x) / Real.pi) ^ 2)
      (nhds (0 : ℝ)) (nhds 0) := by
    have hsinpi : Filter.Tendsto (fun x : ℝ => Real.sin (Real.pi * x)) (nhds (0 : ℝ)) (nhds 0) := by
      have h : Continuous (fun x : ℝ => Real.sin (Real.pi * x)) := by fun_prop
      have h0 := h.tendsto (0 : ℝ)
      simpa using h0
    have hsin20 : Filter.Tendsto (fun x : ℝ => Real.sin (Real.pi * x) ^ 2)
        (nhds (0 : ℝ)) (nhds 0) := by
      simpa using hsinpi.pow 2
    have hsin2' := hsin20.div_const (Real.pi ^ 2)
    have e : (fun x : ℝ => Real.sin (Real.pi * x) ^ 2 / Real.pi ^ 2)
        = fun x : ℝ => (Real.sin (Real.pi * x) / Real.pi) ^ 2 := by
      funext x
      rw [div_pow]
    rw [e, zero_div] at hsin2'
    exact hsin2'
  have hsin2' := hsin2.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hbound : ∀ x : ℝ, x ≠ 0 →
      ‖2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x)‖ ≤ 2 * |x| := by
    intro x hx0
    have h2 : |Real.sin (Real.pi * x) / Real.pi| ≤ |x| := by
      rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ (by positivity : (0:ℝ) < Real.pi),
        mul_comm |x| Real.pi]
      exact hsinle x
    have h3 : |Real.sin (Real.pi * x) / Real.pi| ^ 2 ≤ |x| ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    have h4 : ‖2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x)‖
        = 2 * |Real.sin (Real.pi * x) / Real.pi| ^ 2 * |x|⁻¹ := by
      rw [norm_mul, norm_mul, norm_pow, norm_div, norm_div,
        show ‖(2 : ℝ)‖ = 2 from by simp]
      simp only [Real.norm_eq_abs, abs_one, one_div, abs_div, abs_of_pos Real.pi_pos]
    rw [h4]
    have hx0pos : (0:ℝ) < |x| := abs_pos.mpr hx0
    calc 2 * |Real.sin (Real.pi * x) / Real.pi| ^ 2 * |x|⁻¹
        ≤ 2 * |x| ^ 2 * |x|⁻¹ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by norm_num)) (inv_nonneg.mpr hx0pos.le)
      _ = 2 * |x| := by
          calc 2 * |x| ^ 2 * |x|⁻¹ = 2 * |x| * (|x| * |x|⁻¹) := by ring
            _ = 2 * |x| := by rw [mul_inv_cancel₀ (ne_of_gt hx0pos), mul_one]
  have h2 : Filter.Tendsto (fun x : ℝ => 2 * |x|) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hcont : ContinuousAt (fun x : ℝ => 2 * |x|) (0 : ℝ) :=
        continuousAt_const.mul continuous_abs.continuousAt
      have h := hcont.tendsto
      simpa using h.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hT1 : Filter.Tendsto (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (f := fun x : ℝ => ‖2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x)‖)
        (g := fun x : ℝ => 2 * |x|)
        (fun x => norm_nonneg _)
        (fun x => by
          by_cases hx0 : x = 0
          · subst hx0; simp
          · exact hbound x hx0)
        h2)
  have hT2 : Filter.Tendsto (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hM : ∀ᶠ x in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ‖(∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)‖
          ≤ |∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1 := by
      filter_upwards [hQb'] with x hx
      exact hx
    have hM2 : ∀ᶠ x in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ‖2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
          * ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2‖
        ≤ 2 * (|∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1)
            * (Real.sin (Real.pi * x) / Real.pi) ^ 2 := by
      filter_upwards [hM] with x hx
      rw [norm_mul, norm_mul, show ‖(2 : ℝ)‖ = 2 from by simp, norm_pow, Real.norm_eq_abs]
      have hx2 : 0 ≤ (Real.sin (Real.pi * x) / Real.pi) ^ 2 := by positivity
      calc 2 * |Real.sin (Real.pi * x) / Real.pi| ^ 2 * ‖(∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)‖
          ≤ 2 * |Real.sin (Real.pi * x) / Real.pi| ^ 2 *
              (|∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1) :=
            mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 2 * (|∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1)
              * (Real.sin (Real.pi * x) / Real.pi) ^ 2 := by
            rw [sq_abs]
            ring
    have hM3 : Filter.Tendsto (fun x : ℝ => 2 * (|∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1)
        * (Real.sin (Real.pi * x) / Real.pi) ^ 2)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h := hsin2'.const_mul (2 * (|∑' n : ℕ, ((0 : ℝ) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2| + 1))
      rwa [mul_zero] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Filter.Eventually.of_forall fun x => norm_nonneg _) hM2 hM3)
  have hEq : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) =ᶠ[nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ] (fun x : ℝ => 1 +
      2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
        * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
    have hball' : Metric.ball (0 : ℝ) (1/2) ∩ {(0 : ℝ)}ᶜ ∈ nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ := by
      rw [Set.inter_comm]
      exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hball'] with x hx
    obtain ⟨hxball, hxj⟩ := hx
    have hx0 : x ≠ (0 : ℝ) := Set.mem_compl_singleton_iff.mp hxj
    have hxnij : x ∉ Set.range ((↑) : ℤ → ℝ) := by
      have hball0 : x ∈ Metric.ball ((0 : ℤ) : ℝ) (1 / 2) := by
        push_cast
        exact hxball
      exact not_mem_int_of_mem_ball_of_int_xv3a (j := 0) (by exact_mod_cast hx0) hball0
    have hxnij2 : ¬(∃ m : ℤ, ((m : ℝ) = x)) := fun h => hxnij h
    exact dite_eq_right hxnij2
  have hsub : Filter.Tendsto (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
    have hsum := hT1.sub hT2
    have e : (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x)
        - 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2
          * ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
        = (fun x : ℝ => 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
            (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
      funext x
      ring
    rwa [e, sub_zero] at hsum
  have h3 : Filter.Tendsto (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (1 + 0)) := Filter.Tendsto.const_add (1 : ℝ) hsub
  have h4 : Filter.Tendsto (fun x : ℝ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 *
        (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 1) := by
    simpa using h3
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) h4


private lemma continuousAt_bfun_nonint_xv3a {x₀ : ℝ} (hx : x₀ ∉ Set.range ((↑) : ℤ → ℝ)) :
    ContinuousAt (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x₀ :=
  (continuousAt_b_xv3a hx).congr_of_eventuallyEq (eventuallyEq_bfun_of_not_mem_int_xv3a hx)

private lemma continuousAt_bfun_zero_xv3a :
    ContinuousAt (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) 0 := by
  have h := punctured_tendsto_nhds_xv3a tendsto_bfun_zero_xv3a bfun_zero_xv3a
  show Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhds (0 : ℝ)) (nhds (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)))) 0))
  rw [bfun_zero_xv3a]
  exact h

private lemma continuousAt_bfun_pos_int_xv3a {j : ℤ} (hj : 0 < j) :
    ContinuousAt (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (j : ℝ) := by
  have h := punctured_tendsto_nhds_xv3a (tendsto_bfun_of_pos_int_xv3a hj) (bfun_pos_int_xv3a hj)
  show Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhds (j : ℝ)) (nhds (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)))) (j : ℝ)))
  rw [bfun_pos_int_xv3a hj]
  exact h

private lemma continuousAt_bfun_neg_int_xv3a {j : ℤ} (hj : j < 0) :
    ContinuousAt (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (j : ℝ) := by
  have h := punctured_tendsto_nhds_xv3a (tendsto_bfun_of_neg_int_xv3a hj) (bfun_neg_int_xv3a hj)
  show Filter.Tendsto (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (nhds (j : ℝ)) (nhds (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)))) (j : ℝ)))
  rw [bfun_neg_int_xv3a hj]
  exact h

private lemma continuous_bfun_xv3a :
    Continuous (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨j, rfl⟩ := hx
    by_cases hj : j = 0
    · subst hj; simpa using continuousAt_bfun_zero_xv3a
    · rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · exact continuousAt_bfun_neg_int_xv3a hjlt
      · exact continuousAt_bfun_pos_int_xv3a hjgt
  · exact continuousAt_bfun_nonint_xv3a hx

/-- For `u ≥ 1`, `|B(u) − 1| ≤ (2/π²)/u²` (with `Bfun u = 1` at positive integers). -/
private lemma abs_bfun_sub_one_le_xv3a {u : ℝ} (hu : 1 ≤ u) :
    |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1| ≤ (2 / Real.pi ^ 2) / u ^ 2 := by
  have hu0 : (0:ℝ) < u := zero_lt_one.trans_le hu
  by_cases hzi : u ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨j, rfl⟩ := hzi
    have hj : (0:ℤ) < j := by
      have h1 : (1:ℝ) ≤ (j : ℝ) := by exact_mod_cast hu
      exact_mod_cast h1
    rw [bfun_pos_int_xv3a hj]
    simp only [sub_self, abs_zero]
    positivity
  · have hform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
        (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
      dite_eq_right (fun h => hzi h)
    rw [hform]
    have hGpos : 0 ≤ 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := g_real_nonneg_xv3a hu0
    have hGub : 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / (u * (u + 1)) := g_real_le_xv3a hu0
    have h2 : 1 / (u * (u + 1)) ≤ 1 / u ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hu, hu0, sq_nonneg u]
    have hsin : |(Real.sin (Real.pi * u) / Real.pi) ^ 2| ≤ 1 / Real.pi ^ 2 := by
      rw [abs_pow, abs_div, abs_of_pos Real.pi_pos, div_pow,
        div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < Real.pi ^ 2)]
      exact (pow_le_pow_left₀ (by positivity) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2)
    have hsinnonneg : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
    have hstep : 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
          (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) - 1
        = 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
            (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by ring
    rw [hstep, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsinnonneg) hGpos)]
    calc 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
            (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
        ≤ 2 * (1 / Real.pi ^ 2) * (1 / (u * (u + 1))) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rwa [abs_of_nonneg hsinnonneg] at hsin
          · exact le_trans hGub le_rfl
          · exact hGpos
          · positivity
      _ ≤ (2 / Real.pi ^ 2) / u ^ 2 := by
          have e : 2 * (1 / Real.pi ^ 2) * (1 / (u * (u + 1)))
              = (2 / Real.pi ^ 2) / (u * (u + 1)) := by
            field_simp
          rw [e]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith [hu, hu0]

/-- For `u ≤ -1`, `|B(u) + 1| ≤ (2/π²)/u²` (with `Bfun u = -1` at negative integers). -/
private lemma abs_bfun_add_one_le_xv3a {u : ℝ} (hu : u ≤ -1) :
    |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u + 1| ≤ (2 / Real.pi ^ 2) / u ^ 2 := by
  have hu0 : u < 0 := lt_of_le_of_lt hu (by norm_num)
  by_cases hzi : u ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨j, rfl⟩ := hzi
    have hj : (j : ℤ) < 0 := by
      have h1 : (j : ℝ) ≤ -1 := hu
      have h2 : (j : ℤ) ≤ -1 := by exact_mod_cast h1
      omega
    rw [bfun_neg_int_xv3a hj]
    simp only [neg_add_cancel, abs_zero]
    positivity
  · have hform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = -1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
        (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
      have hxnij : u ∉ Set.range ((↑) : ℤ → ℝ) := hzi
      have h1 := b_real_neg_xv3a hu0 hxnij
      -- b_real_neg_xv3a rewrites formula into -1 + ...
      have h2 : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
          (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hzi h)
      rw [h2, h1]
    rw [hform]
    have hminus : 0 ≤ 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
      have h := g_real_neg_le_xv3a (show (0:ℝ) < -u by linarith)
      have e : (-u) ^ 2 = u ^ 2 := by ring
      rw [e] at h
      linarith
    have hub : 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 / u ^ 2 :=
      sub_le_self _ (g_real_nonneg_xv3a (show (0:ℝ) < -u by linarith))
    have hsin : |(Real.sin (Real.pi * u) / Real.pi) ^ 2| ≤ 1 / Real.pi ^ 2 := by
      rw [abs_pow, abs_div, abs_of_pos Real.pi_pos, div_pow,
        div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < Real.pi ^ 2)]
      exact (pow_le_pow_left₀ (by positivity) (Real.abs_sin_le_one _) 2).trans_eq (one_pow 2)
    have hsinnonneg : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
    have hstep : -1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
          (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) + 1
        = 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
            (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by ring
    rw [hstep, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsinnonneg) hminus)]
    calc 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
            (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
        ≤ 2 * (1 / Real.pi ^ 2) * (1 / u ^ 2) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            rwa [abs_of_nonneg hsinnonneg] at hsin
          · exact hub
          · exact hminus
          · positivity
      _ = (2 / Real.pi ^ 2) / u ^ 2 := by
          field_simp



/-- `B(u) ≥ 1` for `u ≥ 0` (from the formula, sign fixed at integers). -/
private lemma bfun_ge_one_of_nonneg_xv3a {u : ℝ} (hu : 0 ≤ u) :
    1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u := by
  by_cases hzi : u ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨j, rfl⟩ := hzi
    have hj : (0:ℤ) ≤ j := by exact_mod_cast hu
    rcases eq_or_lt_of_le hj with hj0 | hjpos
    · subst hj0
      simpa using bfun_zero_xv3a
    · rw [bfun_pos_int_xv3a hjpos]
  · have huform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
        (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hzi h)
    rcases eq_or_lt_of_le hu with hu0 | hupos
    · have e : u = 0 := hu0.symm
      subst e
      rw [bfun_zero_xv3a]
    · have hG := g_real_nonneg_xv3a hupos
      have hsin : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
      rw [huform]
      nlinarith [hG, hsin]

/-- `B(u) ≥ -1` for `u ≤ 0`. -/
private lemma bfun_ge_neg_one_xv3a {u : ℝ} (hu : u ≤ 0) :
    -1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u := by
  rcases le_or_gt u 0 with hu0 | hu0pos
  · by_cases hzi : u ∈ Set.range ((↑) : ℤ → ℝ)
    · obtain ⟨j, rfl⟩ := hzi
      have hj : (j : ℤ) ≤ 0 := by exact_mod_cast hu0
      rcases eq_or_lt_of_le hj with hj0 | hjneg
      · subst hj0
        simpa using bfun_zero_xv3a
      · rw [bfun_neg_int_xv3a hjneg]
    · have huform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
          (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hzi h)
      have hu0' : u < 0 := lt_of_le_of_ne hu0 (by
        rintro rfl
        exact hzi ⟨0, by simp⟩)
      have hformneg : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = -1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
          (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
        rw [huform, b_real_neg_xv3a hu0' hzi]
      rw [hformneg]
      have hminus : 0 ≤ 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
        have h := g_real_neg_le_xv3a (show (0:ℝ) < -u by linarith)
        have e : (-u) ^ 2 = u ^ 2 := by ring
        rw [e] at h
        linarith
      have hsin : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
      nlinarith [hminus, hsin]
  · have h := bfun_ge_one_of_nonneg_xv3a hu0pos.le
    linarith

/-- `|B(u)| ≤ 3` everywhere. -/
private lemma abs_bfun_le_three_xv3a (u : ℝ) : |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u| ≤ 3 := by
  rcases le_or_gt 1 u with hu | hu
  · have h := abs_bfun_sub_one_le_xv3a hu
    have h1 : (2 / Real.pi ^ 2) / u ^ 2 ≤ 1 := by
      have hpi2 : (2:ℝ) / Real.pi ^ 2 ≤ 1 :=
        (div_le_one (by positivity : (0:ℝ) < Real.pi ^ 2)).mpr (by nlinarith [Real.pi_gt_three])
      have hu2 : (1:ℝ) ≤ u ^ 2 := by nlinarith
      rw [div_le_one (sq_pos_of_ne_zero (show u ≠ 0 from by linarith))]
      linarith
    calc |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u| = |((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1) + 1| := by congr 1; ring
      _ ≤ |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1| + |(1:ℝ)| := abs_add_le _ _
      _ ≤ (2 / Real.pi ^ 2) / u ^ 2 + 1 := by rw [abs_one]; gcongr
      _ ≤ 3 := by linarith
  · -- u < 1
    rcases le_or_gt (-1 : ℝ) u with hu2 | hu2
    · -- -1 ≤ u, u < 1
      by_cases hzi : u ∈ Set.range ((↑) : ℤ → ℝ)
      · obtain ⟨j, rfl⟩ := hzi
        have hj2 : j = -1 ∨ j = 0 ∨ j = 1 := by
          have h1 : -1 ≤ (j : ℝ) ∧ (j : ℝ) < 1 := ⟨hu2, hu⟩
          have h2 : (-1 : ℤ) ≤ j ∧ j < 1 := by exact_mod_cast h1
          omega
        rcases hj2 with rfl | rfl | rfl
        · rw [bfun_neg_int_xv3a (by norm_num : (-1 : ℤ) < 0)]
          norm_num
        · rw [bfun_at_int_xv3a]
          simp
        · rw [bfun_pos_int_xv3a (by norm_num : (0:ℤ) < 1)]
          norm_num
      · have huform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
            (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hzi h)
        rcases le_or_gt 0 u with hu0 | hu0pos
        · rcases eq_or_lt_of_le hu0 with hu0' | hupos
          · have e : u = 0 := hu0'.symm
            subst e
            rw [bfun_zero_xv3a]
            norm_num
          · have hG := g_real_le_xv3a hupos
            have hGpos : 0 ≤ 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := g_real_nonneg_xv3a hupos
            have hGub : 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / (u * (u + 1)) := hG
            have hsin : (Real.sin (Real.pi * u) / Real.pi) ^ 2 ≤ u ^ 2 := by
              have h1 : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
                have h2 := Real.abs_sin_le_abs (x := Real.pi * u)
                rwa [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hupos] at h2
              have h1' : Real.sin (Real.pi * u) ^ 2 ≤ (Real.pi * u) ^ 2 := by
                rw [← sq_abs (Real.sin (Real.pi * u))]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
              rw [div_pow, div_le_iff₀ (by positivity : (0:ℝ) < Real.pi ^ 2)]
              nlinarith [h1']
            have hsinpow : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
            have hformbound : 0 ≤ 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := mul_nonneg (mul_nonneg (by norm_num) hsinpow) hGpos
            have h1 : 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                  (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)
                ≤ 2 * u ^ 2 * (1 / (u * (u + 1))) := by
              have h2 : 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 ≤ 2 * u ^ 2 := by linarith [hsin]
              have h3 : 0 ≤ 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 := hGpos
              have h4 : 0 ≤ 1 / (u * (u + 1)) := by positivity
              have h5 : 0 ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := hsinpow
              have h6 : 1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 / (u * (u + 1)) := hGub
              nlinarith [h2, h3, h4, h5, h6]
            have e1 : 2 * u ^ 2 / (u * (u + 1)) ≤ 2 * u ^ 2 / u ^ 2 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              nlinarith [hupos]
            have e2 : 2 * u ^ 2 / u ^ 2 = 2 := by
              field_simp [show u ≠ 0 from ne_of_gt hupos]
            calc |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u|
                = 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                    (1 / u - ∑' n : ℕ, (u + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
                  rw [huform, abs_of_nonneg (by linarith [hformbound])]
              _ ≤ 1 + 2 * u ^ 2 * (1 / (u * (u + 1))) := by linarith
              _ = 1 + 2 * u ^ 2 / (u * (u + 1)) := by ring
              _ ≤ 1 + 2 * u ^ 2 / u ^ 2 := by linarith
              _ = 3 := by rw [e2]; norm_num
        · -- u < 0
          have hu0' : u < 0 := hu0pos
          have hformneg : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u = -1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
              (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
            rw [huform, b_real_neg_xv3a hu0' hzi]
          have hminus : 0 ≤ 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := by
            have h := g_real_neg_le_xv3a (show (0:ℝ) < -u by linarith)
            have e : (-u) ^ 2 = u ^ 2 := by ring
            rw [e] at h
            linarith
          have hsinpow : (0:ℝ) ≤ (Real.sin (Real.pi * u) / Real.pi) ^ 2 := by positivity
          have hsin1 : |Real.sin (Real.pi * u)| ≤ Real.pi * |u| := by
            have h2 := Real.abs_sin_le_abs (x := Real.pi * u)
            rwa [abs_mul, abs_of_pos Real.pi_pos] at h2
          have hsin : (Real.sin (Real.pi * u) / Real.pi) ^ 2 ≤ u ^ 2 := by
            have h2 : |Real.sin (Real.pi * u) / Real.pi| ≤ |u| := by
              rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ (by positivity : (0:ℝ) < Real.pi)]
              linarith [Real.pi_pos]
            rw [← sq_abs u, ← sq_abs (Real.sin (Real.pi * u) / Real.pi)]
            exact pow_le_pow_left₀ (abs_nonneg _) h2 2
          have hformbound : 0 ≤ 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
              (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) :=
            mul_nonneg (mul_nonneg (by norm_num) hsinpow) hminus
          have h1 : 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))
              ≤ 2 * u ^ 2 * (1 / u ^ 2) := by
            have h2 : 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 ≤ 2 * u ^ 2 := by linarith [hsin]
            have h3 : 0 ≤ 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := hminus
            have h4 : 1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 1 / u ^ 2 := by
              have h5 := g_real_nonneg_xv3a (show (0:ℝ) < -u by linarith)
              linarith [hminus]
            nlinarith [h2, h3, h4]
          have e2 : 2 * u ^ 2 * (1 / u ^ 2) = 2 := by
            field_simp [show u ≠ 0 from ne_of_lt hu0']
          calc |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u|
              = |-1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                  (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))| := by rw [← hformneg]
            _ ≤ 1 + 2 * (Real.sin (Real.pi * u) / Real.pi) ^ 2 *
                  (1 / u ^ 2 - (1 / (-u) - ∑' n : ℕ, ((-u) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)) := by
                rw [abs_le]
                constructor <;> nlinarith [hformbound]
              _ ≤ 1 + 2 * u ^ 2 * (1 / u ^ 2) := by linarith
              _ = 3 := by rw [e2]; norm_num
    · -- u < -1
      have h := abs_bfun_add_one_le_xv3a hu2.le
      have h1 : (2 / Real.pi ^ 2) / u ^ 2 ≤ 1 := by
        have hpi2 : (2:ℝ) / Real.pi ^ 2 ≤ 1 :=
          (div_le_one (by positivity : (0:ℝ) < Real.pi ^ 2)).mpr (by nlinarith [Real.pi_gt_three])
        have hu2' : (1:ℝ) ≤ u ^ 2 := by nlinarith [hu2]
        rw [div_le_one (sq_pos_of_ne_zero (show u ≠ 0 from by linarith))]
        linarith
      calc |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u| = |((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u + 1) - 1| := by congr 1; ring
        _ ≤ |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u + 1| + |(1:ℝ)| := abs_sub _ _
        _ ≤ (2 / Real.pi ^ 2) / u ^ 2 + 1 := by rw [abs_one]; gcongr
        _ ≤ 3 := by linarith

/-- The Selberg weight `S(x) = (B(δ(x-a)) + B(δ(b-x)))/2` is continuous. -/
private lemma continuous_sfun_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) :
    Continuous (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) := by
  rw [continuous_iff_continuousAt]
  intro x
  have g1 : Continuous (fun x : ℝ => δ * (x - ((M + 1 : ℤ) : ℝ))) :=
    (continuous_id.sub continuous_const).const_mul δ
  have g2 : Continuous (fun x : ℝ => δ * (((M + N : ℤ) : ℝ) - x)) :=
    (continuous_const.sub continuous_id).const_mul δ
  have h1 : ContinuousAt (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) x :=
    (continuous_bfun_xv3a.comp g1).continuousAt
  have h2 : ContinuousAt (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x :=
    (continuous_bfun_xv3a.comp g2).continuousAt
  exact (continuousAt_const.mul h1).add (continuousAt_const.mul h2)

/-- `S(x) ≥ 0` everywhere (needs `N ≥ 1` so one of the arguments is nonnegative). -/
private lemma sfun_nonneg_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) (x : ℝ) :
    0 ≤ (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x := by
  have hNM : ((M + N : ℤ) : ℝ) ≥ ((M + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : M + N ≥ M + 1)
  by_cases hx : x ≤ ((M + 1 : ℤ) : ℝ)
  · have h1 : ((M + N : ℤ) : ℝ) - x ≥ 0 := by linarith
    have hv : 0 ≤ δ * (((M + N : ℤ) : ℝ) - x) := by positivity
    have h2 : 1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) := bfun_ge_one_of_nonneg_xv3a hv
    have h3 : -1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) :=
      bfun_ge_neg_one_xv3a (by nlinarith [hδ])
    nlinarith
  · have h1 : x ≥ ((M + 1 : ℤ) : ℝ) := le_of_not_ge hx
    have hu : 0 ≤ δ * (x - ((M + 1 : ℤ) : ℝ)) := by positivity
    have h2 : 1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) := bfun_ge_one_of_nonneg_xv3a hu
    have h3 : -1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) := by
      by_cases hx2 : x ≤ ((M + N : ℤ) : ℝ)
      · have hv : 0 ≤ δ * (((M + N : ℤ) : ℝ) - x) := by
          have h3' : ((M + N : ℤ) : ℝ) - x ≥ 0 := by linarith
          positivity
        have h4 := bfun_ge_one_of_nonneg_xv3a hv
        linarith
      · push_neg at hx2
        apply bfun_ge_neg_one_xv3a
        nlinarith [hδ]
    nlinarith

/-- `S(x) ≥ 1` on `[a, b]` with `a = M+1`, `b = M+N`. -/
private lemma sfun_ge_one_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ)
    {x : ℝ} (ha : ((M + 1 : ℤ) : ℝ) ≤ x) (hb : x ≤ ((M + N : ℤ) : ℝ)) :
    1 ≤ (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x := by
  have hδ' : 0 < δ := hδ
  have hu : 0 ≤ δ * (x - ((M + 1 : ℤ) : ℝ)) := by positivity
  have hv : 0 ≤ δ * (((M + N : ℤ) : ℝ) - x) := by positivity
  have h2 : 1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) := bfun_ge_one_of_nonneg_xv3a hu
  have h3 : 1 ≤ (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) := bfun_ge_one_of_nonneg_xv3a hv
  nlinarith

/-- `|S x| ≤ (1/π²)(1/u² + 1/v²)` on the right tail `x ≥ b + 1/δ`. -/
private lemma abs_sfun_tail_right_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    {x : ℝ} (hx : ((M + N : ℤ) : ℝ) + 1 / δ ≤ x) :
    |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x| ≤ (1 / Real.pi ^ 2) *
      (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hu : 1 ≤ δ * (x - ((M + 1 : ℤ) : ℝ)) := by
    have h1 : δ * ((((M + N : ℤ) : ℝ) + 1 / δ) - ((M + 1 : ℤ) : ℝ)) ≤ δ * (x - ((M + 1 : ℤ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith
    have h2 : δ * ((((M + N : ℤ) : ℝ) + 1 / δ) - ((M + 1 : ℤ) : ℝ)) = δ * ((N : ℝ) - 1) + 1 := by
      rw [show ((M + N : ℤ) : ℝ) + 1 / δ - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 + 1 / δ by linarith [hNM]]
      field_simp [hδ.ne']
    nlinarith [hMN, hδ]
  have hv : δ * (((M + N : ℤ) : ℝ) - x) ≤ -1 := by
    have h1 : δ * (((M + N : ℤ) : ℝ) - x) ≤ δ * (((M + N : ℤ) : ℝ) - (((M + N : ℤ) : ℝ) + 1 / δ)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith
    have h2 : δ * (((M + N : ℤ) : ℝ) - (((M + N : ℤ) : ℝ) + 1 / δ)) = -1 := by field_simp [hδ.ne']; ring
    linarith
  have h1 := abs_bfun_sub_one_le_xv3a hu
  have h2 := abs_bfun_add_one_le_xv3a hv
  have hexpand : (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x =
      (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1) := by ring
  rw [hexpand]
  have hsplit : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1)|
      ≤ (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1| := by
    have e1 : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1)| = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have e2 : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1)| = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1)|
        ≤ |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1)| + |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1)| := abs_add_le _ _
      _ = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1| := by rw [e1, e2]
  refine hsplit.trans ?_
  have hstep : (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) - 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) + 1|
      ≤ (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2)
        + (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left h1 (by norm_num)
    · apply mul_le_mul_of_nonneg_left h2 (by norm_num)
  refine hstep.trans ?_
  have hfin : (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2)
      + (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2)
      = (1 / Real.pi ^ 2) *
        (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by ring
  rw [hfin]

/-- `|S x| ≤ (2/(π²δ²)) / (x - b)²` on the right tail. -/
private lemma abs_sfun_tail_right_le_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    {x : ℝ} (hx : ((M + N : ℤ) : ℝ) + 1 / δ ≤ x) :
    |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (x - ((M + N : ℤ) : ℝ)) ^ 2 := by
  have h := abs_sfun_tail_right_xv3a hδ hN hx
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [show (1 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN, hNM]
  have h1d : (0 : ℝ) < 1 / δ := by positivity
  have hxb : 0 < x - ((M + N : ℤ) : ℝ) := by linarith [hx, h1d]
  have hxa : 0 < x - ((M + 1 : ℤ) : ℝ) := by linarith [hab, hxb]
  have hδx : 0 < δ := hδ
  have h1 : 1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 ≤ 1 / (δ * (x - ((M + N : ℤ) : ℝ))) ^ 2 := by
    have hpos : (0 : ℝ) < δ * (x - ((M + N : ℤ) : ℝ)) := mul_pos hδ hxb
    have hsq_le : δ * (x - ((M + N : ℤ) : ℝ)) ≤ δ * (x - ((M + 1 : ℤ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith
    have hqpos : (0 : ℝ) < δ * (x - ((M + 1 : ℤ) : ℝ)) := mul_pos hδ hxa
    exact div_le_div_of_nonneg_left zero_le_one
      (sq_pos_of_ne_zero (ne_of_gt hpos)) (sq_le_sq' (by linarith [hsq_le, hpos]) hsq_le)
  have hsq : (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2 = (δ * (x - ((M + N : ℤ) : ℝ))) ^ 2 := by ring
  calc |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x|
      ≤ (1 / Real.pi ^ 2) * (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := h
    _ ≤ (1 / Real.pi ^ 2) * (1 / (δ * (x - ((M + N : ℤ) : ℝ))) ^ 2 + 1 / (δ * (x - ((M + N : ℤ) : ℝ))) ^ 2) := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (add_le_add h1 (le_refl _)) (by positivity)
    _ = (2 / (Real.pi ^ 2 * δ ^ 2)) / (x - ((M + N : ℤ) : ℝ)) ^ 2 := by
        field_simp [(ne_of_gt Real.pi_pos), hδ.ne', (ne_of_gt hxb)]; ring

/-- `|S x| ≤ (1/π²)(1/u² + 1/v²)` on the left tail `x ≤ a − 1/δ`. -/
private lemma abs_sfun_tail_left_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    {x : ℝ} (hx : x ≤ ((M + 1 : ℤ) : ℝ) - 1 / δ) :
    |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x| ≤ (1 / Real.pi ^ 2) *
      (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have h1d : (0 : ℝ) < 1 / δ := by positivity
  have hv : 1 ≤ δ * (((M + N : ℤ) : ℝ) - x) := by
    have h1 : δ * (((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) - 1 / δ + 1 / δ) ≤ δ * (((M + N : ℤ) : ℝ) - x) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith [h1d]
    have h2 : δ * (((M + N : ℤ) : ℝ) - (((M + 1 : ℤ) : ℝ) - 1 / δ)) = δ * ((N : ℝ) - 1) + 1 := by
      rw [show ((M + N : ℤ) : ℝ) - (((M + 1 : ℤ) : ℝ) - 1 / δ) = (N : ℝ) - 1 + 1 / δ by linarith [hNM]]
      field_simp [hδ.ne']
    nlinarith [hMN, hδ]
  have hu : δ * (x - ((M + 1 : ℤ) : ℝ)) ≤ -1 := by
    have h1 : δ * (x - ((M + 1 : ℤ) : ℝ)) ≤ δ * ((((M + 1 : ℤ) : ℝ) - 1 / δ) - ((M + 1 : ℤ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith
    have h2 : δ * ((((M + 1 : ℤ) : ℝ) - 1 / δ) - ((M + 1 : ℤ) : ℝ)) = -1 := by field_simp [hδ.ne']; ring
    linarith
  have h1 := abs_bfun_add_one_le_xv3a hu
  have h2 := abs_bfun_sub_one_le_xv3a hv
  have hexpand : (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x =
      (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1) := by ring
  rw [hexpand]
  have hsplit : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1)|
      ≤ (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1| := by
    have e1 : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1)| = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    have e2 : |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1)| = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    calc |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1) + (1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1)|
        ≤ |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1)| + |(1 / 2) * ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1)| := abs_add_le _ _
      _ = (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1| := by rw [e1, e2]
  refine hsplit.trans ?_
  have hstep : (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + 1| + (1 / 2) * |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) - 1|
      ≤ (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2)
        + (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left h1 (by norm_num)
    · apply mul_le_mul_of_nonneg_left h2 (by norm_num)
  refine hstep.trans ?_
  have hfin : (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2)
      + (1 / 2) * ((2 / Real.pi ^ 2) / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2)
      = (1 / Real.pi ^ 2) *
        (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := by ring
  rw [hfin]

/-- `|S x| ≤ (2/(π²δ²)) / (a - x)²` on the left tail. -/
private lemma abs_sfun_tail_left_le_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    {x : ℝ} (hx : x ≤ ((M + 1 : ℤ) : ℝ) - 1 / δ) :
    |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) - x) ^ 2 := by
  have h := abs_sfun_tail_left_xv3a hδ hN hx
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [show (1 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN, hNM]
  have h1d : (0 : ℝ) < 1 / δ := by positivity
  have hax : 0 < ((M + 1 : ℤ) : ℝ) - x := by linarith [hx, h1d]
  have hbx : 0 < ((M + N : ℤ) : ℝ) - x := by linarith [hab, hax]
  have h1 : 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2 ≤ 1 / (δ * (((M + 1 : ℤ) : ℝ) - x)) ^ 2 := by
    have hpos : (0 : ℝ) < δ * (((M + 1 : ℤ) : ℝ) - x) := mul_pos hδ hax
    have hsq_le : δ * (((M + 1 : ℤ) : ℝ) - x) ≤ δ * (((M + N : ℤ) : ℝ) - x) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      linarith
    have hqpos : (0 : ℝ) < δ * (((M + N : ℤ) : ℝ) - x) := mul_pos hδ hbx
    exact div_le_div_of_nonneg_left zero_le_one
      (sq_pos_of_ne_zero (ne_of_gt hpos)) (sq_le_sq' (by linarith [hsq_le, hpos]) hsq_le)
  have hsq : (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 = (δ * (((M + 1 : ℤ) : ℝ) - x)) ^ 2 := by ring
  calc |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x|
      ≤ (1 / Real.pi ^ 2) * (1 / (δ * (x - ((M + 1 : ℤ) : ℝ))) ^ 2 + 1 / (δ * (((M + N : ℤ) : ℝ) - x)) ^ 2) := h
    _ ≤ (1 / Real.pi ^ 2) * (1 / (δ * (((M + 1 : ℤ) : ℝ) - x)) ^ 2 + 1 / (δ * (((M + 1 : ℤ) : ℝ) - x)) ^ 2) := by
        rw [hsq]
        exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _) h1) (by positivity)
    _ = (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) - x) ^ 2 := by
        field_simp [(ne_of_gt Real.pi_pos), hδ.ne', (ne_of_gt hax)]; ring

/-- `S` is integrable on `ℝ`. -/
private lemma integrable_sfun_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) :
    Integrable ((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)))) volume := by
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have h1d : (0:ℝ) < 1 / δ := by positivity
  have hcont := continuous_sfun_xv3a (M := M) (N := N) hδ
  have hright : IntegrableOn ((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)))) (Set.Ioi (((M + N : ℤ) : ℝ) + 1 / δ)) volume := by
    have hbase : IntegrableOn (fun x : ℝ => (x - ((M + N : ℤ) : ℝ)) ^ (-2 : ℝ)) (Set.Ioi (((M + N : ℤ) : ℝ) + 1 / δ)) volume :=
      integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := ((M + N : ℤ) : ℝ) + 1 / δ) (m := -((M + N : ℤ) : ℝ)) (by norm_num)
        (by linarith [h1d])
    have hbaseC : IntegrableOn (fun x : ℝ => (2 / (Real.pi ^ 2 * δ ^ 2)) * (x - ((M + N : ℤ) : ℝ)) ^ (-2 : ℝ)) (Set.Ioi (((M + N : ℤ) : ℝ) + 1 / δ)) volume :=
      hbase.const_mul _
    refine Integrable.mono' hbaseC (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Set.mem_Ioi] at hx
    have hxb : 0 < x - ((M + N : ℤ) : ℝ) := by linarith [hx, h1d]
    have hbound := abs_sfun_tail_right_le_xv3a hδ hN hx.le
    rw [Real.norm_eq_abs]
    calc |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (x - ((M + N : ℤ) : ℝ)) ^ 2 := hbound
      _ = (2 / (Real.pi ^ 2 * δ ^ 2)) * (x - ((M + N : ℤ) : ℝ)) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (le_of_lt hxb), Real.rpow_two]; ring
  have hleft : IntegrableOn ((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)))) (Set.Iio (((M + 1 : ℤ) : ℝ) - 1 / δ)) volume := by
    have hbase : IntegrableOn (fun y : ℝ => (y + ((M + 1 : ℤ) : ℝ)) ^ (-2 : ℝ)) (Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ))) volume :=
      integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := -(((M + 1 : ℤ) : ℝ) - 1 / δ)) (m := ((M + 1 : ℤ) : ℝ)) (by norm_num)
        (by linarith [h1d])
    have hbaseC : IntegrableOn (fun y : ℝ => (2 / (Real.pi ^ 2 * δ ^ 2)) * (y + ((M + 1 : ℤ) : ℝ)) ^ (-2 : ℝ)) (Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ))) volume :=
      hbase.const_mul _
    have hcomp : Continuous (fun y : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-y)) := hcont.comp continuous_neg
    have hleft' : IntegrableOn (fun y : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-y)) (Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ))) volume := by
      refine Integrable.mono' hbaseC (hcomp.aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [Set.mem_Ioi] at hy
      have hyx : -y ≤ ((M + 1 : ℤ) : ℝ) - 1 / δ := by linarith [hy, h1d]
      have hbound := abs_sfun_tail_left_le_xv3a hδ hN hyx
      have hpy : 0 < y + ((M + 1 : ℤ) : ℝ) := by linarith [hy, h1d]
      rw [Real.norm_eq_abs]
      calc |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-y)| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) - -y) ^ 2 := hbound
        _ = (2 / (Real.pi ^ 2 * δ ^ 2)) * (y + ((M + 1 : ℤ) : ℝ)) ^ (-2 : ℝ) := by
            rw [show ((M + 1 : ℤ) : ℝ) - -y = y + ((M + 1 : ℤ) : ℝ) by ring, Real.rpow_neg (le_of_lt hpy), Real.rpow_two]; ring
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at hleft'
    have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ)) = Set.Iio (((M + 1 : ℤ) : ℝ) - 1 / δ) := by
      ext x
      have h1 : (x ∈ (Homeomorph.neg ℝ) ⁻¹' Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ))) ↔
          (-x ∈ Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ))) := Iff.rfl
      rw [h1]
      simp only [Set.mem_Ioi, Set.mem_Iio]
      exact neg_lt_neg_iff
    have hfun : (fun y : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-y)) ∘ ⇑(Homeomorph.neg ℝ) = fun x : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x := by
      funext x
      show (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-(-x)) = (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x
      rw [neg_neg]
    have h'' := (MeasurableEmbedding.integrableOn_map_iff
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun y : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-y))
      (s := Set.Ioi (-(((M + 1 : ℤ) : ℝ) - 1 / δ)))).mp hleft'
    rwa [hpre, hfun] at h''
  have hmid : IntegrableOn ((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)))) (Set.Icc (((M + 1 : ℤ) : ℝ) - 1 / δ) (((M + N : ℤ) : ℝ) + 1 / δ)) volume :=
    hcont.integrableOn_Icc
  have hunion := hleft.union hmid
  rw [Set.Iio_union_Icc_eq_Iic (by linarith [h1d, hab])] at hunion
  have hunion2 := hunion.union hright
  rw [Set.Iic_union_Ioi] at hunion2
  rwa [integrableOn_univ] at hunion2

/-- `S` is summable on the integers. -/
private lemma summable_sfun_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) :
    Summable (fun n : ℤ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) := by
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have h1d : (0:ℝ) < 1 / δ := by positivity
  have hC2pos : (0 : ℝ) < 2 / (Real.pi ^ 2 * δ ^ 2) := by
    have hπ : (0:ℝ) < Real.pi := Real.pi_pos
    positivity
  have hSnonneg : ∀ y : ℝ, 0 ≤ (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) y := fun y => sfun_nonneg_xv3a hδ hN y
  have hnat : Summable (fun n : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) := by
    set m := Nat.ceil (max (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1)) + 1 with hmdef
    have hm₁ : ((M + N : ℤ) : ℝ) + 1 / δ ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (max (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1))
      have h2 : (Nat.ceil (max (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1)) : ℝ) ≤ (m : ℝ) := by
        rw [hmdef]; exact_mod_cast (Nat.le_succ _)
      linarith [h1, le_max_left (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1)]
    have hm₂ : 2 * |((M + N : ℤ) : ℝ)| + 1 ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (max (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1))
      have h2 : (Nat.ceil (max (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1)) : ℝ) ≤ (m : ℝ) := by
        rw [hmdef]; exact_mod_cast (Nat.le_succ _)
      linarith [h1, le_max_right (((M + N : ℤ) : ℝ) + 1 / δ) (2 * |((M + N : ℤ) : ℝ)| + 1)]
    have hmpos : 0 < m := by
      rw [hmdef]; omega
    have hstep : Summable (fun k : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((k + m : ℕ) : ℤ) : ℝ)) := by
      apply Summable.of_nonneg_of_le
      · intro k
        exact hSnonneg _
      · intro k
        have hkm : (k : ℝ) + (m : ℝ) ≤ ((k + m : ℕ) : ℝ) := by push_cast; linarith
        have ht : ((M + N : ℤ) : ℝ) + 1 / δ ≤ ((k + m : ℕ) : ℝ) := by linarith [hm₁, hkm]
        have hq : 2 * ((M + N : ℤ) : ℝ) + 1 ≤ ((k + m : ℕ) : ℝ) := by
          have hb : ((M + N : ℤ) : ℝ) ≤ |((M + N : ℤ) : ℝ)| := le_abs_self _
          linarith [hm₂, hkm]
        have hxb : 0 < ((k + m : ℕ) : ℝ) - ((M + N : ℤ) : ℝ) := by linarith [ht, h1d]
        have hbound := abs_sfun_tail_right_le_xv3a hδ hN ht
        have hcast : (((k + m : ℕ) : ℤ) : ℝ) = ((k + m : ℕ) : ℝ) := by push_cast; ring
        have hnpos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by
          have h1 : (0 : ℕ) < k + m := by omega
          exact_mod_cast h1
        have hhalf : ((k + m : ℕ) : ℝ) / 2 ≤ ((k + m : ℕ) : ℝ) - ((M + N : ℤ) : ℝ) := by linarith
        calc (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((k + m : ℕ) : ℤ) : ℝ)
            = (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((k + m : ℕ) : ℝ) := by rw [hcast]
          _ ≤ |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((k + m : ℕ) : ℝ)| := le_abs_self _
          _ ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((k + m : ℕ) : ℝ) - ((M + N : ℤ) : ℝ)) ^ 2 := hbound
          _ ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((k + m : ℕ) : ℝ) / 2) ^ 2 := by
              have hsq : (((k + m : ℕ) : ℝ) / 2) ^ 2 ≤ (((k + m : ℕ) : ℝ) - ((M + N : ℤ) : ℝ)) ^ 2 :=
                sq_le_sq' (by linarith [hhalf, hxb]) hhalf
              exact div_le_div_of_nonneg_left (le_of_lt hC2pos)
                (sq_pos_of_ne_zero (ne_of_gt (by positivity))) hsq
          _ = 4 * (2 / (Real.pi ^ 2 * δ ^ 2)) / ((k + m : ℕ) : ℝ) ^ 2 := by
              rw [div_pow, div_div]
              field_simp [(ne_of_gt hnpos)]
              ring
      · have hg0 := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
        have hg' := (summable_nat_add_iff m).mpr (hg0.mul_left (4 * (2 / (Real.pi ^ 2 * δ ^ 2))))
        convert hg' using 1
        ext k
        push_cast
        ring
    exact (summable_nat_add_iff (f := fun n : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) m).mp hstep
  have hneg : Summable (fun n : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((-(n : ℤ)) : ℝ)) := by
    set m := Nat.ceil (max (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1)) + 1 with hmdef
    have hm₁ : 1 / δ - ((M + 1 : ℤ) : ℝ) ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (max (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1))
      have h2 : (Nat.ceil (max (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1)) : ℝ) ≤ (m : ℝ) := by
        rw [hmdef]; exact_mod_cast (Nat.le_succ _)
      linarith [h1, le_max_left (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1)]
    have hm₂ : 2 * |((M + 1 : ℤ) : ℝ)| + 1 ≤ (m : ℝ) := by
      have h1 := Nat.le_ceil (max (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1))
      have h2 : (Nat.ceil (max (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1)) : ℝ) ≤ (m : ℝ) := by
        rw [hmdef]; exact_mod_cast (Nat.le_succ _)
      linarith [h1, le_max_right (1 / δ - ((M + 1 : ℤ) : ℝ)) (2 * |((M + 1 : ℤ) : ℝ)| + 1)]
    have hmpos : 0 < m := by
      rw [hmdef]; omega
    have hstep : Summable (fun k : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((-((k + m : ℕ) : ℤ)) : ℝ)) := by
      apply Summable.of_nonneg_of_le
      · intro k
        have hcast : ((-((k + m : ℕ) : ℤ)) : ℝ) = -((k + m : ℕ) : ℝ) := by
          push_cast; ring
        rw [hcast]
        exact hSnonneg _
      · intro k
        have hkm : (k : ℝ) + (m : ℝ) ≤ ((k + m : ℕ) : ℝ) := by push_cast; linarith
        have hcast : ((-((k + m : ℕ) : ℤ)) : ℝ) = -((k + m : ℕ) : ℝ) := by
          push_cast; ring
        have ht : -((k + m : ℕ) : ℝ) ≤ ((M + 1 : ℤ) : ℝ) - 1 / δ := by
          linarith [hm₁, hkm]
        have hbound := abs_sfun_tail_left_le_xv3a hδ hN (x := -((k + m : ℕ) : ℝ)) ht
        have hnpos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by
          have h1 : (0 : ℕ) < k + m := by omega
          exact_mod_cast h1
        have hhalf : ((k + m : ℕ) : ℝ) / 2 ≤ ((M + 1 : ℤ) : ℝ) + ((k + m : ℕ) : ℝ) := by
          have hb : -((M + 1 : ℤ) : ℝ) ≤ |((M + 1 : ℤ) : ℝ)| := neg_le_abs _
          linarith [hm₂, hkm]
        calc (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((-((k + m : ℕ) : ℤ)) : ℝ)
            = (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-((k + m : ℕ) : ℝ)) := by rw [hcast]
          _ ≤ |(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (-((k + m : ℕ) : ℝ))| := le_abs_self _
          _ ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) - -((k + m : ℕ) : ℝ)) ^ 2 := hbound
          _ = (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) + ((k + m : ℕ) : ℝ)) ^ 2 := by ring
          _ ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((k + m : ℕ) : ℝ) / 2) ^ 2 := by
              have hsq : (((k + m : ℕ) : ℝ) / 2) ^ 2 ≤ (((M + 1 : ℤ) : ℝ) + ((k + m : ℕ) : ℝ)) ^ 2 :=
                sq_le_sq' (by linarith [hhalf, hnpos]) hhalf
              exact div_le_div_of_nonneg_left (le_of_lt hC2pos)
                (sq_pos_of_ne_zero (ne_of_gt (by positivity))) hsq
          _ = 4 * (2 / (Real.pi ^ 2 * δ ^ 2)) / ((k + m : ℕ) : ℝ) ^ 2 := by
              rw [div_pow, div_div]
              field_simp [(ne_of_gt hnpos)]
              ring
      · have hg0 := Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num)
        have hg' := (summable_nat_add_iff m).mpr (hg0.mul_left (4 * (2 / (Real.pi ^ 2 * δ ^ 2))))
        convert hg' using 1
        ext k
        push_cast
        ring
    exact (summable_nat_add_iff (f := fun n : ℕ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((-(n : ℤ)) : ℝ)) m).mp hstep
  refine Summable.of_nat_of_neg hnat (hneg.congr (fun n => ?_))
  rw [Int.cast_neg]

/-- Reflection identity for the Selberg `B` function at non-integer real points:
`B(-s) + B(s) = 2 (sin πs / (πs))²`. -/
private lemma bfun_refl_xv3a {s : ℝ} (hs : s ≠ 0) :
    (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-s) = 2 * (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 - (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) s := by
  by_cases hzi : s ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨j, rfl⟩ := hzi
    have hj : j ≠ 0 := by
      rintro rfl
      apply hs
      simp
    have hsin : Real.sin (Real.pi * (j : ℝ)) = 0 := by
      rw [show Real.pi * (j : ℝ) = (j : ℝ) * Real.pi by ring]
      exact Real.sin_int_mul_pi j
    rcases lt_trichotomy j 0 with hjneg | hzeq | hjpos
    · rw [bfun_neg_int_xv3a hjneg]
      rw [show (-(↑j : ℝ)) = (((-j : ℤ)) : ℝ) by push_cast; ring]
      rw [bfun_pos_int_xv3a (by omega : 0 < -j)]
      rw [hsin]
      simp [Int.sign_neg]
    · omega
    · rw [bfun_pos_int_xv3a hjpos]
      rw [show (-(↑j : ℝ)) = (((-j : ℤ)) : ℝ) by push_cast; ring]
      rw [bfun_neg_int_xv3a (by omega : -j < 0)]
      rw [hsin]
      simp [Int.sign_neg]
  · -- noninteger case
    have hnzi : -s ∉ Set.range ((↑) : ℤ → ℝ) := by
      rintro ⟨j, hj⟩
      exact hzi ⟨-j, by push_cast at hj ⊢; linarith⟩
    have hsin : Real.sin (Real.pi * s) ≠ 0 := by
      intro h0
      rw [Real.sin_eq_zero_iff] at h0
      obtain ⟨k, hk⟩ := h0
      have hπne : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
      have h1 : s * Real.pi = (k : ℝ) * Real.pi := by linarith [hk]
      exact hzi ⟨k, mul_right_cancel₀ hπne h1.symm⟩
    have hcast : ((s : ℝ) : ℂ) ∉ Set.range ((↑) : ℤ → ℂ) := by
      rintro ⟨k, hk⟩
      have this : (k : ℝ) = s := by exact_mod_cast hk
      exact hzi ⟨k, this⟩
    -- split the integer tsum
    have h1 : Summable fun n : ℕ => 1 / ((s : ℂ) + ((n : ℂ) + 1)) ^ 2 := by
      have e1 : ∀ n : ℕ, (1 / ((s : ℂ) + ((n : ℂ) + 1)) ^ 2)
          = ((s : ℂ) + ((n : ℂ) + 1)) ^ (-1 - (1 : ℕ) : ℤ) := by
        intro n
        rw [show (-1 - (1 : ℕ) : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat, one_div]
      exact (aux_summable_add_xv3a (k := 1) (by norm_num) (s : ℂ)).congr (fun n => (e1 n).symm)
    have h2 : Summable fun n : ℕ => 1 / ((s : ℂ) - ((n : ℂ) + 1)) ^ 2 := by
      have e2 : ∀ n : ℕ, (1 / ((s : ℂ) - ((n : ℂ) + 1)) ^ 2)
          = ((s : ℂ) - ((n : ℂ) + 1)) ^ (-1 - (1 : ℕ) : ℤ) := by
        intro n
        rw [show (-1 - (1 : ℕ) : ℤ) = -(2 : ℤ) by norm_num, zpow_neg, zpow_ofNat, one_div]
      exact (aux_summable_sub_xv3a (k := 1) (by norm_num) (s : ℂ)).congr (fun n => (e2 n).symm)
    have h1' : Summable fun n : ℕ => 1 / ((s : ℂ) + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2 :=
      h1.congr (fun n => by push_cast; ring)
    have h2' : Summable fun n : ℕ => 1 / ((s : ℂ) + (((-((n : ℤ) + 1)) : ℤ) : ℂ)) ^ 2 :=
      h2.congr (fun n => by push_cast; ring)
    have hsplit := tsum_of_add_one_of_neg_add_one (f := fun n : ℤ =>
      1 / ((s : ℂ) + (n : ℂ)) ^ 2) h1' h2'
    -- hsplit : ∑' n : ℤ, (1 / (↑s + n) ^ 2) = ∑' n : ℕ, (1 / (↑s + (n+1)) ^ 2) + 1 / ↑s ^ 2
    --   + ∑' n : ℕ, (1 / (↑s - (n+1)) ^ 2)
    have hident := sin_sq_pi_eq_tsum_one_div_sq_int_xv3a (z := (s : ℂ)) hcast
    -- convert the two ℕ sums to real tsums
    have hsum_eq : (∑' n : ℕ, (1 / ((s : ℂ) + (((n : ℤ) + 1 : ℤ) : ℂ)) ^ 2))
        = ((∑' n : ℕ, (1 / (s + ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ)) : ℂ) := by
      push_cast
      apply tsum_congr
      intro n
      push_cast
      ring
    have hsum_eq' : (∑' n : ℕ, (1 / ((s : ℂ) + (((-((n : ℤ) + 1)) : ℤ) : ℂ)) ^ 2))
        = ((∑' n : ℕ, (1 / (s - ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ)) : ℂ) := by
      push_cast
      apply tsum_congr
      intro n
      push_cast
      ring
    have hsum_eq0 : (1 / (s : ℂ) ^ 2) = ((1 / s ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsplit, hsum_eq, hsum_eq'] at hident
    simp only [Int.cast_zero, add_zero] at hident
    rw [hsum_eq0] at hident
    -- rewrite the complex pieces of hident back to a real identity
    have hπsin : ((Real.pi : ℂ) ^ 2 / Complex.sin ((Real.pi : ℂ) * (s : ℂ)) ^ 2)
        = ((Real.pi ^ 2 / Real.sin (Real.pi * s) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hπsin] at hident
    -- hident : (↑(Real.pi ^ 2 / Real.sin (Real.pi * s) ^ 2))
    --   = ↑(1 / s ^ 2) + (↑q + ↑q')
    have hidentR : Real.pi ^ 2 / Real.sin (Real.pi * s) ^ 2
        = 1 / s ^ 2 + (∑' n : ℕ, (1 / (s + ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ))
          + (∑' n : ℕ, (1 / (s - ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ)) := by
      have h' : ((Real.pi ^ 2 / Real.sin (Real.pi * s) ^ 2 : ℝ) : ℂ)
          = ((1 / s ^ 2 + (∑' n : ℕ, (1 / (s + ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ))
              + (∑' n : ℕ, (1 / (s - ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ)) : ℝ) : ℂ) := by
        rw [hident]
        push_cast
        ring
      exact Complex.ofReal_inj.mp h'
    -- the Q sums as they appear in the dite lambda
    have hq' : (∑' n : ℕ, ((-s) + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2)
        = ∑' n : ℕ, (s - ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
      apply tsum_congr
      intro n
      rw [show (-s) + ((n + 1 : ℕ) : ℝ) = -(s - ((n + 1 : ℕ) : ℝ)) by push_cast; ring, inv_neg,
        neg_sq]
    -- rewrite the dite bodies
    have huform : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-s) = 1 + 2 * (Real.sin (Real.pi * -s) / Real.pi) ^ 2 *
        (1 / -s - ∑' n : ℕ, ((-s) + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hnzi h)
    have huform2 : (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) s = 1 + 2 * (Real.sin (Real.pi * s) / Real.pi) ^ 2 *
        (1 / s - ∑' n : ℕ, (s + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2) := dite_eq_right (fun h => hzi h)
    rw [huform, huform2]
    rw [hq']
    have hsinneg : Real.sin (Real.pi * -s) = -Real.sin (Real.pi * s) := by
      rw [mul_neg, Real.sin_neg]
    have hsinabs : (Real.sin (Real.pi * -s) / Real.pi) ^ 2 = (Real.sin (Real.pi * s) / Real.pi) ^ 2 := by
      rw [hsinneg, neg_div, neg_sq]
    rw [hsinabs]
    have hqsum : (∑' n : ℕ, (1 / (s + ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ))
        = ∑' n : ℕ, (s + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
      apply tsum_congr
      intro n
      rw [one_div, inv_pow]
    have hqsum2 : (∑' n : ℕ, (1 / (s - ((n + 1 : ℕ) : ℝ)) ^ 2 : ℝ))
        = ∑' n : ℕ, (s - ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2 := by
      apply tsum_congr
      intro n
      rw [one_div, inv_pow]
    rw [hqsum, hqsum2] at hidentR
    -- now a pure real algebra step
    have hT : (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2
        = (Real.sin (Real.pi * s)) ^ 2 / Real.pi ^ 2 / s ^ 2 := by
      field_simp [hs]
    rw [hT]
    have hlin : (Real.sin (Real.pi * s) / Real.pi) ^ 2 = (Real.sin (Real.pi * s)) ^ 2 / Real.pi ^ 2 := by
      rw [div_pow]
    rw [hlin]
    have hsne : (Real.sin (Real.pi * s)) ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    have hsne2 : (Real.sin (s * Real.pi)) ^ 2 ≠ 0 := by rw [mul_comm]; exact hsne
    have hpi : (Real.pi : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    have hidentP : Real.pi ^ 2 * s ^ 2 = (Real.sin (Real.pi * s)) ^ 2 + (Real.sin (Real.pi * s)) ^ 2 * s ^ 2 *
        ((∑' n : ℕ, (s + ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2) + (∑' n : ℕ, (s - ((n + 1 : ℕ) : ℝ))⁻¹ ^ 2)) := by
      field_simp [hs, hsne, hsne2] at hidentR ⊢
      linear_combination hidentR
    field_simp [hs, hpi] at hidentP ⊢
    linear_combination (2 : ℝ) * hidentP

/-- Window identity: the integral of `S` over `[a - T, b + T]` equals `1/δ` times the
integral of `B` over `[-δT, δ(N-1+T)]`. -/
private lemma integral_sfun_window_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (T : ℝ) (hT : 0 ≤ T) :
    intervalIntegral (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
      = (1 / δ) * intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) (δ * ((N : ℝ) - 1 + T)) volume := by
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have hT' : ((M + 1 : ℤ) : ℝ) - T ≤ ((M + N : ℤ) : ℝ) + T := by linarith
  have hcontB : Continuous (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := continuous_bfun_xv3a
  have hcomp1 : Continuous (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) :=
    hcontB.comp ((continuous_id.sub continuous_const).const_mul δ)
  have hcomp2 : Continuous (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) :=
    hcontB.comp ((continuous_const.sub continuous_id).const_mul δ)
  have h1 : intervalIntegral (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
      = (1 / 2) * (intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume)
        + (1 / 2) * (intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume) := by
    rw [intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul hcomp1).intervalIntegrable (μ := volume) _ _
    · exact (continuous_const.mul hcomp2).intervalIntegrable (μ := volume) _ _
  have h2 : intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
      = (1 / δ) * intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) (δ * ((N : ℝ) - 1 + T)) volume := by
    have e1 : intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
        = intervalIntegral (fun y : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * y)) (-T) (N - 1 + T) volume := by
      have h := intervalIntegral.integral_comp_sub_right
        (f := fun y : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * y)) (a := ((M + 1 : ℤ) : ℝ) - T) (b := ((M + N : ℤ) : ℝ) + T) (d := ((M + 1 : ℤ) : ℝ))
      rw [h]
      congr 1 <;> linarith [hNM]
    rw [e1]
    have h := intervalIntegral.integral_comp_mul_left (f := (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))))
      (a := -T) (b := (N : ℝ) - 1 + T) (c := δ) (ne_of_gt hδ)
    rw [h, smul_eq_mul, one_div, show δ * -T = -(δ * T) by ring]
  have h3 : intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
      = (1 / δ) * intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) (δ * ((N : ℝ) - 1 + T)) volume := by
    have e1 : intervalIntegral (fun x : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume
        = intervalIntegral (fun y : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * y)) (-T) (N - 1 + T) volume := by
      have h := intervalIntegral.integral_comp_sub_left
        (f := fun y : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * y)) (a := ((M + 1 : ℤ) : ℝ) - T) (b := ((M + N : ℤ) : ℝ) + T) (d := ((M + N : ℤ) : ℝ))
      rw [h]
      congr 1 <;> linarith [hNM]
    rw [e1]
    have h := intervalIntegral.integral_comp_mul_left (f := (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))))
      (a := -T) (b := (N : ℝ) - 1 + T) (c := δ) (ne_of_gt hδ)
    rw [h, smul_eq_mul, one_div, show δ * -T = -(δ * T) by ring]
  rw [h1, h2, h3]
  ring

/-- Split the `B`-window into the `K`-tail integral and the far tail. -/
private lemma integral_bfun_window_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (T : ℝ) (hT : 0 ≤ T) :
    intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) (δ * ((N : ℝ) - 1 + T)) volume
      = 2 * (∫ s in (0:ℝ)..(δ * T), (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2)
        + intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume := by
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hTδ : 0 ≤ δ * T := by positivity
  have hq : δ * T ≤ δ * ((N : ℝ) - 1 + T) := by
    apply mul_le_mul_of_nonneg_left _ hδ.le
    linarith
  have hcontB : Continuous (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := continuous_bfun_xv3a
  have hBneg : IntervalIntegrable (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) volume (-(δ * T)) 0 := hcontB.intervalIntegrable (μ := volume) _ _
  have hBmid : IntervalIntegrable (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) volume 0 (δ * ((N : ℝ) - 1 + T)) := hcontB.intervalIntegrable (μ := volume) _ _
  have h1 : intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) (δ * ((N : ℝ) - 1 + T)) volume
      = intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) 0 volume + intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (0:ℝ) (δ * ((N : ℝ) - 1 + T)) volume :=
    (intervalIntegral.integral_add_adjacent_intervals hBneg hBmid).symm
  have h2 : intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-(δ * T)) 0 volume
      = intervalIntegral (fun s : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-s)) (0:ℝ) (δ * T) volume := by
    have h := intervalIntegral.integral_comp_neg (f := (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2)))) (a := 0) (b := δ * T)
    rw [h]
    simp [neg_zero]
  have h3 : intervalIntegral (fun s : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-s)) (0:ℝ) (δ * T) volume
      = intervalIntegral (fun s : ℝ => (2 * (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 - (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) s)) (0:ℝ) (δ * T) volume := by
    rw [intervalIntegral.integral_of_le hTδ, intervalIntegral.integral_of_le hTδ]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    exact bfun_refl_xv3a (ne_of_gt hs.1)
  have h4 : intervalIntegral (fun s : ℝ => (2 * (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2 - (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) s)) (0:ℝ) (δ * T) volume
      = 2 * (∫ s in (0:ℝ)..(δ * T), (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2)
        - intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (0:ℝ) (δ * T) volume := by
    have hkin : IntervalIntegrable (fun s => (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2)
        volume 0 (δ * T) := by
      have hc : Continuous (fun s : ℝ => (Real.sinc (Real.pi * s)) ^ 2) :=
        (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
      have hci := hc.intervalIntegrable (μ := volume) 0 (δ * T)
      have hjc : Set.EqOn (fun s : ℝ => (Real.sinc (Real.pi * s)) ^ 2)
          (fun s : ℝ => (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2) (Set.uIoo 0 (δ * T)) := by
        intro s hs
        rw [Set.uIoo_of_le hTδ] at hs
        have hs0 : s ≠ 0 := ne_of_gt hs.1
        show (Real.sinc (Real.pi * s)) ^ 2 = (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2
        rw [Real.sinc_of_ne_zero (mul_ne_zero (ne_of_gt Real.pi_pos) hs0)]
      exact hci.congr_uIoo hjc
    have hbin : IntervalIntegrable (fun s : ℝ => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) s) volume 0 (δ * T) := (hcontB.comp continuous_id).intervalIntegrable (μ := volume) _ _
    have hkin2 := IntervalIntegrable.const_mul hkin 2
    rw [intervalIntegral.integral_sub hkin2 hbin, intervalIntegral.integral_const_mul]
  have h5 : intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (0:ℝ) (δ * ((N : ℝ) - 1 + T)) volume
      = intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (0:ℝ) (δ * T) volume
        + intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume := by
    have h6 := intervalIntegral.integral_add_adjacent_intervals
      (hcontB.intervalIntegrable (μ := volume) (0 : ℝ) (δ * T))
      (hcontB.intervalIntegrable (μ := volume) (δ * T) (δ * ((N : ℝ) - 1 + T)))
    rw [h6]
  rw [h1, h2, h3, h4, h5]
  ring

/-- `∫ B` over the far tail tends to `δ (N - 1)`. -/
private lemma integral_bfun_tail_tendsto_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) :
    Filter.Tendsto (fun T : ℝ => intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume)
      Filter.atTop (nhds (δ * ((N : ℝ) - 1))) := by
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hcontB : Continuous (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := continuous_bfun_xv3a
  have h1d : (0:ℝ) < 1 / δ := by positivity
  have hconst : ∀ T : ℝ, ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), (1:ℝ) = δ * ((N : ℝ) - 1) := by
    intro T
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    congr 1
    ring
  have hq : ∀ T : ℝ, 0 ≤ T → δ * T ≤ δ * ((N : ℝ) - 1 + T) := by
    intro T hT
    apply mul_le_mul_of_nonneg_left _ hδ.le
    linarith
  have hBbound : ∀ T : ℝ, 1 / δ ≤ T →
      ‖∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1)‖
        ≤ δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2) / (δ * T) ^ 2 := by
    intro T hT
    have h1 : (1 : ℝ) ≤ δ * T := by
      have h2 := mul_le_mul_of_nonneg_left hT hδ.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hδ)] at h2
    have hnorm : ‖∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1)‖
        ≤ ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ‖(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1‖ :=
      intervalIntegral.norm_integral_le_integral_norm (hq T (by linarith [hT, h1d]))
    refine hnorm.trans ?_
    have hbound : ∀ u ∈ Set.Icc (δ * T) (δ * ((N : ℝ) - 1 + T)),
        ‖(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1‖ ≤ (2 / Real.pi ^ 2) / (δ * T) ^ 2 := by
      intro u hu
      have hu1 : 1 ≤ u := by linarith [hu.1, h1]
      have h := abs_bfun_sub_one_le_xv3a (u := u) hu1
      rw [Real.norm_eq_abs]
      exact h.trans (div_le_div_of_nonneg_left (by positivity)
        (sq_pos_of_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one h1)))
        (sq_le_sq' (by linarith [hu.1, h1]) hu.1))
    calc ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ‖(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1‖
        ≤ ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), (2 / Real.pi ^ 2) / (δ * T) ^ 2 := by
          apply intervalIntegral.integral_mono_on (hq T (by linarith [hT, h1d]))
          · exact ((hcontB.sub continuous_const).norm).intervalIntegrable _ _
          · exact continuous_const.intervalIntegrable _ _
          · exact hbound
      _ = δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2) / (δ * T) ^ 2 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
  have hsum : ∀ T : ℝ, 0 ≤ T →
      intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume
        = δ * ((N : ℝ) - 1) + ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1) := by
    intro T hT
    have h := intervalIntegral.integral_add
      (f := fun u => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1) (g := fun _ => (1 : ℝ))
      (a := δ * T) (b := δ * ((N : ℝ) - 1 + T))
      ((hcontB.sub continuous_const).intervalIntegrable _ _) (intervalIntegrable_const (μ := volume))
    have hB1 : (fun u => (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1 + 1) = (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) := by
      funext u
      ring
    rw [hB1] at h
    have hconst' := hconst T
    rw [h, hconst']
    ring
  have hbound : ∀ᶠ T in Filter.atTop,
      ‖(intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume) - δ * ((N : ℝ) - 1)‖
        ≤ δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2) / (δ * T) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop (1 / δ)] with T hT
    have hT0 : 0 ≤ T := by linarith [hT, h1d]
    have h1 : (intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume) - δ * ((N : ℝ) - 1)
        = ∫ u in (δ * T)..(δ * ((N : ℝ) - 1 + T)), ((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - 1) := by
      rw [hsum T hT0]
      ring
    rw [h1]
    exact hBbound T hT
  have hlim' : Filter.Tendsto
      (fun T : ℝ => δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2) / (δ * T) ^ 2)
      Filter.atTop (nhds 0) := by
    have hT1 : Filter.Tendsto (fun T : ℝ => δ * T) Filter.atTop Filter.atTop :=
      (Filter.tendsto_const_mul_atTop_of_pos (f := fun x : ℝ => x) (l := Filter.atTop) hδ).mpr
        Filter.tendsto_id
    have hT2 : Filter.Tendsto (fun T : ℝ => (δ * T) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hT1
    have hT3 : Filter.Tendsto (fun T : ℝ => ((δ * T) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hT2
    have hT4 := hT3.const_mul (δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2))
    rw [mul_zero] at hT4
    have e1 : (fun T : ℝ => δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2) / (δ * T) ^ 2)
        = fun T : ℝ => (δ * ((N : ℝ) - 1) * (2 / Real.pi ^ 2)) * ((δ * T) ^ 2)⁻¹ := by
      funext T
      rw [div_eq_mul_inv]
    rw [e1]
    exact hT4
  have hD : Filter.Tendsto
      (fun T : ℝ => (intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume) - δ * ((N : ℝ) - 1))
      Filter.atTop (nhds 0) :=
    squeeze_zero_norm' hbound hlim'
  have hsum' := (tendsto_const_nhds : Filter.Tendsto (fun _ : ℝ => δ * ((N : ℝ) - 1))
    Filter.atTop (nhds (δ * ((N : ℝ) - 1)))).add hD
  rw [show δ * ((N : ℝ) - 1) + 0 = δ * ((N : ℝ) - 1) from add_zero _] at hsum'
  exact hsum'.congr' (Filter.Eventually.of_forall fun T => by ring)


/-- `∫_ℝ S = N - 1 + 1/δ` (as a real integral). -/
private lemma integral_sfun_xv3a {δ : ℝ} {M : ℤ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N) :
    MeasureTheory.integral volume (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) = (N : ℝ) - 1 + 1 / δ := by
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have hhint := integrable_sfun_xv3a (M := M) (N := N) hδ hN
  have hI : Filter.Tendsto (fun T : ℝ => intervalIntegral (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume)
      Filter.atTop (nhds (MeasureTheory.integral volume (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))))) := by
    apply MeasureTheory.intervalIntegral_tendsto_integral hhint
      (a := fun T : ℝ => ((M + 1 : ℤ) : ℝ) - T) (b := fun T : ℝ => ((M + N : ℤ) : ℝ) + T)
    · have h1 : Filter.Tendsto (fun T : ℝ => (((M + 1 : ℤ) : ℝ) + (-T))) Filter.atTop Filter.atBot :=
        Filter.tendsto_atBot_add_const_left Filter.atTop ((M + 1 : ℤ) : ℝ) Filter.tendsto_neg_atTop_atBot
      simpa only [sub_eq_add_neg] using h1
    · exact Filter.tendsto_atTop_add_const_left Filter.atTop ((M + N : ℤ) : ℝ) Filter.tendsto_id
  have hK : Filter.Tendsto
      (fun T : ℝ => 2 * ∫ s in (0:ℝ)..(δ * T), (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2)
      Filter.atTop (nhds 1) := by
    have h1 := int_kfun_tendsto_xv3a.comp
      ((Filter.tendsto_const_mul_atTop_of_pos (f := fun x : ℝ => x) (l := Filter.atTop) hδ).mpr
        Filter.tendsto_id)
    have h2 := h1.const_mul 2
    rwa [show (2 : ℝ) * (1 / 2) = 1 from by norm_num] at h2
  have htail := integral_bfun_tail_tendsto_xv3a (M := M) (N := N) hδ hN
  have hfull := (hK.add htail).const_mul (1 / δ)
  have hlim2 : Filter.Tendsto (fun T : ℝ => intervalIntegral (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume)
      Filter.atTop (nhds ((1 / δ) * (1 + δ * ((N : ℝ) - 1)))) := by
    have hconc : ∀ T : ℝ, 0 ≤ T →
        (1 / δ) * (2 * (∫ s in (0:ℝ)..(δ * T), (Real.sin (Real.pi * s) / (Real.pi * s)) ^ 2)
          + intervalIntegral (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * T) (δ * ((N : ℝ) - 1 + T)) volume)
        = intervalIntegral (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) (((M + 1 : ℤ) : ℝ) - T) (((M + N : ℤ) : ℝ) + T) volume := by
      intro T hT
      rw [integral_sfun_window_xv3a (M := M) (N := N) hδ hN T hT,
        integral_bfun_window_xv3a (M := M) (N := N) hδ hN T hT]
    have hl := Filter.Eventually.mono (Filter.eventually_ge_atTop 0) fun T hT => hconc T hT
    exact Filter.Tendsto.congr' hl hfull
  have hlim3 := tendsto_nhds_unique hI hlim2
  rw [hlim3]
  field_simp [hδ.ne']
  ring

/-! ### Block E: auxiliary bounds for the contour argument -/

/-- `‖Complex.sin (π z)‖ ≤ 2 * exp (π * |z.im|)`. -/
private lemma abs_sin_pi_le_xv3a (z : ℂ) :
    ‖Complex.sin (Real.pi * z)‖ ≤ 2 * Real.exp (Real.pi * |z.im|) := by
  have hzi : Real.pi * z = ((Real.pi * z.re : ℝ) : ℂ) + ((Real.pi * z.im : ℝ) : ℂ) * Complex.I := by
    have h2 := Complex.re_add_im (Real.pi * z)
    have hre : (Real.pi * z).re = Real.pi * z.re := by
      simp [Complex.mul_re]
    have him : (Real.pi * z).im = Real.pi * z.im := by
      simp [Complex.mul_im]
    rw [hre, him] at h2
    exact h2.symm
  rw [hzi, Complex.sin_add_mul_I]
  have hs1 : ‖Complex.sin ((Real.pi * z.re : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sin,
      show ‖((Real.sin (Real.pi * z.re) : ℝ) : ℂ)‖ = |Real.sin (Real.pi * z.re)| from
        @RCLike.norm_ofReal ℂ _ _]
    exact Real.abs_sin_le_one _
  have hc1 : ‖Complex.cosh ((Real.pi * z.im : ℝ) : ℂ)‖ ≤ Real.exp (|Real.pi * z.im|) := by
    have hcosh : Complex.cosh ((Real.pi * z.im : ℝ) : ℂ)
        = (Complex.exp ((Real.pi * z.im : ℝ) : ℂ) + Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))) / 2 := rfl
    have h1 : ‖Complex.exp ((Real.pi * z.im : ℝ) : ℂ)‖ ≤ Real.exp (|Real.pi * z.im|) := by
      rw [Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (le_abs_self _)
    have h2 : ‖Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))‖ ≤ Real.exp (|Real.pi * z.im|) := by
      rw [show -((Real.pi * z.im : ℝ) : ℂ) = ((-(Real.pi * z.im) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (neg_le_abs _)
    have hsum : ‖Complex.exp ((Real.pi * z.im : ℝ) : ℂ) + Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))‖
        ≤ 2 * Real.exp (|Real.pi * z.im|) := (norm_add_le _ _).trans (by
          rw [two_mul]
          exact add_le_add h1 h2)
    calc ‖(Complex.exp ((Real.pi * z.im : ℝ) : ℂ) + Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))) / 2‖
        ≤ (2 * Real.exp (|Real.pi * z.im|)) / 2 := by
          rw [norm_div, Complex.norm_two]
          gcongr
      _ = Real.exp (|Real.pi * z.im|) := by ring
  have hs2 : ‖Complex.sinh ((Real.pi * z.im : ℝ) : ℂ)‖ ≤ Real.exp (|Real.pi * z.im|) := by
    have hsinh : Complex.sinh ((Real.pi * z.im : ℝ) : ℂ)
        = (Complex.exp ((Real.pi * z.im : ℝ) : ℂ) - Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))) / 2 := rfl
    have h1 : ‖Complex.exp ((Real.pi * z.im : ℝ) : ℂ)‖ ≤ Real.exp (|Real.pi * z.im|) := by
      rw [Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (le_abs_self _)
    have h2 : ‖Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))‖ ≤ Real.exp (|Real.pi * z.im|) := by
      rw [show -((Real.pi * z.im : ℝ) : ℂ) = ((-(Real.pi * z.im) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal]
      exact Real.exp_le_exp.mpr (neg_le_abs _)
    have hsum : ‖Complex.exp ((Real.pi * z.im : ℝ) : ℂ) - Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))‖
        ≤ 2 * Real.exp (|Real.pi * z.im|) := (norm_sub_le _ _).trans (by
          rw [two_mul]
          exact add_le_add h1 h2)
    calc ‖(Complex.exp ((Real.pi * z.im : ℝ) : ℂ) - Complex.exp (-((Real.pi * z.im : ℝ) : ℂ))) / 2‖
        ≤ (2 * Real.exp (|Real.pi * z.im|)) / 2 := by
          rw [norm_div, Complex.norm_two]
          gcongr
      _ = Real.exp (|Real.pi * z.im|) := by ring
  have habs : |Real.pi * z.im| = Real.pi * |z.im| := by
    rw [abs_mul, abs_of_nonneg (le_of_lt Real.pi_pos)]
  calc ‖Complex.sin ((Real.pi * z.re : ℝ) : ℂ) * Complex.cosh ((Real.pi * z.im : ℝ) : ℂ)
        + Complex.cos ((Real.pi * z.re : ℝ) : ℂ) * Complex.sinh ((Real.pi * z.im : ℝ) : ℂ) * Complex.I‖
      ≤ ‖Complex.sin ((Real.pi * z.re : ℝ) : ℂ) * Complex.cosh ((Real.pi * z.im : ℝ) : ℂ)‖
        + ‖Complex.cos ((Real.pi * z.re : ℝ) : ℂ) * Complex.sinh ((Real.pi * z.im : ℝ) : ℂ) * Complex.I‖ :=
        norm_add_le _ _
    _ = ‖Complex.sin ((Real.pi * z.re : ℝ) : ℂ)‖ * ‖Complex.cosh ((Real.pi * z.im : ℝ) : ℂ)‖
        + ‖Complex.cos ((Real.pi * z.re : ℝ) : ℂ)‖ * ‖Complex.sinh ((Real.pi * z.im : ℝ) : ℂ)‖
        * ‖Complex.I‖ := by simp [norm_mul]
    _ ≤ 1 * Real.exp (|Real.pi * z.im|) + 1 * Real.exp (|Real.pi * z.im|) * 1 := by
        have hI : ‖Complex.I‖ ≤ 1 := le_of_eq Complex.norm_I
        have hc2 : ‖Complex.cos ((Real.pi * z.re : ℝ) : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_cos,
            show ‖((Real.cos (Real.pi * z.re) : ℝ) : ℂ)‖ = |Real.cos (Real.pi * z.re)| from
              @RCLike.norm_ofReal ℂ _ _]
          exact Real.abs_cos_le_one _
        gcongr
    _ = 2 * Real.exp (Real.pi * |z.im|) := by rw [habs]; ring

/-- Telescoping bound `∑' n : ℕ, (n + c)⁻¹ ^ 2 ≤ (c - 1)⁻¹` for `2 ≤ c`. -/
private lemma sum_inv_sq_le_xv3a {c : ℝ} (hc : 2 ≤ c) :
    ∑' n : ℕ, (((n : ℝ) + c)⁻¹) ^ 2 ≤ (c - 1)⁻¹ := by
  have hstep : ∀ n : ℕ, (((n : ℝ) + c)⁻¹) ^ 2 ≤ (((n : ℝ) + c - 1)⁻¹ - ((n : ℝ) + c)⁻¹) := by
    intro n
    have hu2 : (2:ℝ) ≤ (n : ℝ) + c := by
      have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
    have hu1 : (1:ℝ) ≤ (n : ℝ) + c - 1 := by linarith
    have hd : (0:ℝ) < ((n : ℝ) + c) * ((n : ℝ) + c - 1) := by positivity
    have e1 : (((n : ℝ) + c - 1)⁻¹ - ((n : ℝ) + c)⁻¹) = 1 / (((n : ℝ) + c) * ((n : ℝ) + c - 1)) := by
      field_simp
      ring
    rw [e1]
    have hpos : (0:ℝ) < ((n : ℝ) + c) ^ 2 := by positivity
    rw [inv_pow]
    have hle : ((n : ℝ) + c) * ((n : ℝ) + c - 1) ≤ ((n : ℝ) + c) ^ 2 := by
      rw [pow_two]
      nlinarith [hu2]
    rw [one_div]
    exact inv_anti₀ hd hle
  have hsum_conv : ∀ k : ℕ, ∑ i ∈ Finset.range k, (((i : ℝ) + c - 1)⁻¹ - ((i : ℝ) + c)⁻¹)
      = ((c - 1)⁻¹ - (((k : ℝ) + c - 1)⁻¹)) := by
    intro k
    have h := Finset.sum_range_sub' (f := fun n : ℕ => (((n : ℝ) + c - 1)⁻¹)) k
    have e : ∀ i : ℕ, (((i : ℝ) + c - 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + c - 1)⁻¹)
        = (((i : ℝ) + c - 1)⁻¹ - ((i : ℝ) + c)⁻¹) := by
      intro i
      rw [show (((i + 1 : ℕ) : ℝ) + c - 1) = ((i : ℝ) + c) by push_cast; ring]
    rw [Finset.sum_congr rfl (fun i _ => e i)] at h
    simp only [Nat.cast_zero, zero_add] at h
    exact h
  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) (fun k => ?_)
  calc ∑ i ∈ Finset.range k, (((i : ℝ) + c)⁻¹) ^ 2
      ≤ ∑ i ∈ Finset.range k, (((i : ℝ) + c - 1)⁻¹ - ((i : ℝ) + c)⁻¹) := by
        apply Finset.sum_le_sum
        intro i _
        exact hstep i
    _ = (c - 1)⁻¹ - (((k : ℝ) + c - 1)⁻¹) := hsum_conv k
    _ ≤ (c - 1)⁻¹ := by
        have hnn : (0:ℝ) ≤ (((k : ℝ) + c - 1)⁻¹) := by
          have : (1:ℝ) ≤ (k : ℝ) + c - 1 := by
            have hk0 : (0:ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
            linarith
          positivity
        linarith

/-! ### Contour assemblies: integrability and bridges (tag xv3a) -/

/-- `e t` has norm `1` for real `t`. -/
private lemma norm_e_xv3a (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [Complex.norm_exp]
  have h : (2 * Real.pi * Complex.I * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  rw [h, Real.exp_zero]

/-- `e` is additive. -/
private lemma e_add_xv3a (u v : ℝ) : e (u + v) = e u * e v := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `e 0 = 1`. -/
private lemma e_zero_xv3a : e (0 : ℝ) = 1 := by
  unfold e
  simp

/-- `(dite B - 1) * e (η * ·)` is integrable on `Ioi 0`. -/
private lemma integrableOn_bfun_sub_exp_xv3a {η : ℝ} (hη : 1 < η) :
    MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)) (Set.Ioi (0 : ℝ)) := by
  have heb : Continuous (fun x : ℝ => e (η * x)) := by
    unfold e
    fun_prop
  have hc : Continuous (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)) :=
    ((Complex.continuous_ofReal.comp (continuous_bfun_xv3a)).sub continuous_const).mul heb
  have h1' : MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)) (Set.Ioc 0 1) :=
    (hc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)) (Set.Ioi 1) := by
    have hpow : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(2:ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (show (-(2:ℝ)) < -1 by norm_num) (show (0:ℝ) < 1 by norm_num)
    refine MeasureTheory.Integrable.mono' (hpow.const_mul (2 / Real.pi ^ 2)) ?_ ?_
    · exact hc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with x hx
      have hx1 : (1:ℝ) ≤ x := hx.le
      have hx0 : (0:ℝ) < x := by linarith
      have h1 := abs_bfun_sub_one_le_xv3a (u := x) hx1
      rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      have hn : ‖((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1‖ = |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x - 1| := by
        rw [show ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ)) - 1)
            = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x - 1 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      have h2 : (2 / Real.pi ^ 2) / x ^ 2 = (2 / Real.pi ^ 2) * x ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg hx0.le (2:ℝ), Real.rpow_two]
        field_simp
      rw [← h2]
      exact h1
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) := by
    exact Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1'.union h2'
  rw [hunion] at h
  exact h

/-- `(dite B + 1) * e (η * ·)` is integrable on `Iio 0`. -/
private lemma integrableOn_bfun_add_exp_xv3a {η : ℝ} (hη : 1 < η) :
    MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)) (Set.Iio (0 : ℝ)) := by
  have heb : Continuous (fun x : ℝ => e (η * x)) := by
    unfold e
    fun_prop
  have hc : Continuous (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)) :=
    ((Complex.continuous_ofReal.comp (continuous_bfun_xv3a)).add continuous_const).mul heb
  have h1' : MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)) (Set.Ico (-1) 0) :=
    (hc.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun x : ℝ =>
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)) (Set.Iio (-1)) := by
    have hpow : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(2:ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (show (-(2:ℝ)) < -1 by norm_num) (show (0:ℝ) < 1 by norm_num)
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => (-x) ^ (-(2:ℝ))) (Set.Iio (-1 : ℝ)) := by
      have hmap := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        measurableEmbedding_neg).mpr hpow
      -- map (fun x => -x) maps Iio (-1) to Ioi 1
      have hset : (fun x : ℝ => -x) ⁻¹' (Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext x
        simp [Set.mem_Ioi, Set.mem_Iio]
      rw [hset] at hmap
      exact hmap
    refine MeasureTheory.Integrable.mono' (hint.const_mul (2 / Real.pi ^ 2)) ?_ ?_
    · exact hc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Iio] with x hx
      have hx1 : x ≤ (-1:ℝ) := hx.le
      have hx0 : x < 0 := by linarith
      have h1 := abs_bfun_add_one_le_xv3a (u := x) hx1
      rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      have hn : ‖((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1‖ = |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x + 1| := by
        rw [show ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ)) + 1)
            = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x + 1 : ℝ) : ℂ) by push_cast; ring]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      have h2 : (2 / Real.pi ^ 2) / x ^ 2 = (2 / Real.pi ^ 2) * (-x) ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg (by linarith : (0:ℝ) ≤ -x) (2:ℝ), Real.rpow_two]
        rw [show (-x : ℝ) ^ 2 = x ^ 2 from by ring]
        field_simp
      rw [← h2]
      exact h1
  have hunion : Set.Iio (-1 : ℝ) ∪ Set.Ico (-1 : ℝ) 0 = Set.Iio (0 : ℝ) := by
    rw [Set.Iio_union_Ico_eq_Iio (show (-1:ℝ) ≤ 0 by norm_num)]
  have h := h2'.union h1'
  rw [hunion] at h
  exact h


/-- The `R`-shifted `Complex.exp`-damped `BelamComp - 1` integrand is integrable on `Ioi 0`. -/
private lemma integrableOn_fs_sub_exp_R_xv3a {η : ℝ} (hη : 1 < η) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioi (0 : ℝ)) := by
  have hc : Continuous (fun y : ℝ => (R : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  have hfc : Continuous (fun y : ℝ =>
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I))) :=
    (differentiable_belam_sub_one_exp_xv3a (η := η)).continuous.comp hc
  have h1' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioc 0 1) :=
    (hfc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioi 1) := by
    have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
        have h0 : 0 < η - 1 := by linarith
        have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
        linarith) 1
    refine MeasureTheory.Integrable.mono' (hb.const_mul (8 / Real.pi ^ 2)) ?_ ?_
    · exact hfc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) ≤ y := hy.le
      have hy0 : (0 : ℝ) < y := by linarith
      have hz : (R : ℂ) + (y : ℂ) * Complex.I ∈ ℂ_ℤ := iy_add_mem_integerComplement_xv3a (R := R) (y := y) hy0
      have hre : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : ((R : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : 0 ≤ ((R : ℂ) + (y : ℂ) * Complex.I).re := by rw [hre]; exact hR
      have hb2 := belam_sub_one_bound_xv3a (z := (R : ℂ) + (y : ℂ) * Complex.I) hzR hz
      rw [him, abs_of_pos hy0] at hb2
      rw [Complex.norm_mul, norm_exp_contour_xv3a (η := η) R y]
      have hC : Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y)
          = Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
        rw [← Real.exp_add]
        ring_nf
      have hsq : y ^ 2 ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]; nlinarith [sq_nonneg R]
      have hy2 : (1:ℝ) ≤ y ^ 2 := by nlinarith
      have hy2pos : (0:ℝ) < y ^ 2 := by positivity
      calc ‖(1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1)‖
              * Real.exp (-2 * Real.pi * η * y)
          ≤ ((8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * y) :=
            mul_le_mul_of_nonneg_right hb2 (Real.exp_pos _).le
        _ = (8 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y))
              / ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by ring
        _ = (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y))
              / ‖(R : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by rw [hC]
        _ ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) / y ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) hy2pos hsq
        _ ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := div_le_self (by positivity) hy2
        _ = (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
            rw [show -(2 * Real.pi * (η - 1) * y) = -(2 * Real.pi * (η - 1)) * y from by ring]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1'.union h2'
  rw [hunion] at h
  exact h

/-- The `r`-shifted `Complex.exp`-damped `BelamComp + 1` integrand (shift `-r`) is integrable on `Ioi 0`. -/
private lemma integrableOn_fs_add_exp_R_xv3a {η : ℝ} (hη : 1 < η) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioi (0 : ℝ)) := by
  have hc : Continuous (fun y : ℝ => ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
  have hfc : Continuous (fun y : ℝ =>
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
    (differentiable_belam_add_one_exp_xv3a (η := η)).continuous.comp hc
  have h1' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioc 0 1) :=
    (hfc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have h2' : MeasureTheory.IntegrableOn (fun y : ℝ =>
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Ioi 1) := by
    have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
        have h0 : 0 < η - 1 := by linarith
        have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
        linarith) 1
    refine MeasureTheory.Integrable.mono' (hb.const_mul (10 / Real.pi ^ 2)) ?_ ?_
    · exact hfc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      have hy1 : (1 : ℝ) ≤ y := hy.le
      have hy0 : (0 : ℝ) < y := by linarith
      have hz : ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ ℂ_ℤ := iy_add_mem_integerComplement_xv3a (R := -r) (y := y) hy0
      have hre : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -r := by simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ≤ 0 := by rw [hre]; linarith
      have hb2 := belam_add_one_bound_xv3a (z := ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) hz hzR
      rw [him, abs_of_pos hy0] at hb2
      rw [Complex.norm_mul, norm_exp_contour_xv3a (η := η) (-r) y]
      have hC : Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y)
          = Real.exp (-(2 * Real.pi * (η - 1) * y)) := by
        rw [← Real.exp_add]
        ring_nf
      have hsq : y ^ 2 ≤ ‖((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]
        have : (-r : ℝ) ^ 2 = r ^ 2 := by ring
        nlinarith [sq_nonneg r, sq_nonneg y, this]
      have hy2 : (1:ℝ) ≤ y ^ 2 := by nlinarith
      have hy2pos : (0:ℝ) < y ^ 2 := by positivity
      calc ‖(1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1)‖
              * Real.exp (-2 * Real.pi * η * y)
          ≤ ((10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / ‖((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * y) :=
            mul_le_mul_of_nonneg_right hb2 (Real.exp_pos _).le
        _ = (10 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y))
              / ‖((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by ring
        _ = (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y))
              / ‖((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 := by rw [hC]
        _ ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) / y ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity) hy2pos hsq
        _ ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1) * y)) := div_le_self (by positivity) hy2
        _ = (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
            rw [show -(2 * Real.pi * (η - 1) * y) = -(2 * Real.pi * (η - 1)) * y from by ring]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1'.union h2'
  rw [hunion] at h
  exact h

/-- Pointwise bridge: on the real axis the `F_SUB η` integrand is `(dite B - 1) * e (η * ·)`. -/
private lemma bottom_integrand_eq_sub_xv3a (η : ℝ) (x : ℝ) :
    ((fun z : ℂ => (1 + 2 * z *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z))) (x : ℂ)
      = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x) := by
  show (1 + 2 * (x : ℂ) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((x : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          ((x : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (x : ℂ)) =
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
  rw [belam_ofReal_xv3a]
  unfold e
  congr 1
  push_cast
  ring

/-- Pointwise bridge: on the real axis the `F_ADD η` integrand is `(dite B + 1) * e (η * ·)`. -/
private lemma bottom_integrand_eq_add_xv3a (η : ℝ) (x : ℝ) :
    ((fun z : ℂ => (1 + 2 * z *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z))) (x : ℂ)
      = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x) := by
  show (1 + 2 * (x : ℂ) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 ((x : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          ((x : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (x : ℂ)) =
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
  rw [belam_ofReal_xv3a]
  unfold e
  congr 1
  push_cast
  ring

/-- The integrand on the imaginary axis: `F_SUB η (i * y)` equals the `K₂` damping factor. -/
private lemma axis_integrand_eq_sub_xv3a (η : ℝ) (y : ℝ) :
    ((fun z : ℂ => (1 + 2 * z *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z))) ((y : ℂ) * Complex.I)
      = (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
          ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
  rw [mul_comm (y : ℂ) Complex.I]
  show (1 + 2 * (Complex.I * (y : ℂ)) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ))) =
    (1 + 2 * (Complex.I * (y : ℂ)) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
  rw [exp_contour_eq_ofReal_exp_xv3a]

/-- The integrand on the imaginary axis: `F_ADD η (i * y)` equals the `K₃` damping factor. -/
private lemma axis_integrand_eq_add_xv3a (η : ℝ) (y : ℝ) :
    ((fun z : ℂ => (1 + 2 * z *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z))) ((y : ℂ) * Complex.I)
      = (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
          ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
  rw [mul_comm (y : ℂ) Complex.I]
  show (1 + 2 * (Complex.I * (y : ℂ)) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
      Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (Complex.I * (y : ℂ))) =
    (1 + 2 * (Complex.I * (y : ℂ)) *
        (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ))) ^ 2
      - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
          (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
  rw [exp_contour_eq_ofReal_exp_xv3a]


/-- The shifted `Complex.exp`-damped `F` integral tends to `0` as `R → ∞`. -/
private lemma right_fs_tendsto_zero_sub_xv3a {η : ℝ} (hη : 1 < η) :
    Filter.Tendsto (fun R : ℝ => ∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((R : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)))
    Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (a := fun R : ℝ =>
      ((8 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (R ^ 2)⁻¹) ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : (0:ℝ) < R := by linarith
    have hR2 : (0:ℝ) < R ^ 2 := by positivity
    show ‖∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((R : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ((8 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (R ^ 2)⁻¹
    have hbound : ∀ y : ℝ, y ∈ Set.Ioi (0 : ℝ) →
        ‖(1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((R : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I))‖
          ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / R ^ 2 := by
      intro y hy
      have hy0 : (0:ℝ) < y := hy
      have hz : (R : ℂ) + (y : ℂ) * Complex.I ∈ ℂ_ℤ :=
        iy_add_mem_integerComplement_xv3a (R := R) (y := y) hy0
      have hre : ((R : ℂ) + (y : ℂ) * Complex.I).re = R := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : ((R : ℂ) + (y : ℂ) * Complex.I).im = y := by
        simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : 0 ≤ ((R : ℂ) + (y : ℂ) * Complex.I).re := by rw [hre]; exact zero_le_one.trans hR
      have hb := belam_sub_one_bound_xv3a (z := (R : ℂ) + (y : ℂ) * Complex.I) hzR hz
      rw [him, abs_of_pos hy0] at hb
      rw [Complex.norm_mul, norm_exp_contour_xv3a (η := η) R y]
      have hC : Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y)
          = Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
        rw [← Real.exp_add]
        ring_nf
      have hsq : R ^ 2 ≤ ‖((R : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]; nlinarith [sq_nonneg y]
      calc ‖(1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((R : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1)‖ * Real.exp (-2 * Real.pi * η * y)
          ≤ ((8 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / ‖((R : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * y) :=
            mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = (8 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y))
              / ‖((R : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by ring
        _ = (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y)
              / ‖((R : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by rw [hC]
        _ ≤ (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / R ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hR2 hsq
    have hint : MeasureTheory.Integrable
        (fun y : ℝ => (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / R ^ 2)
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
          have h0 : 0 < η - 1 := by linarith
          have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
          linarith) 0
      have h1 := hb.const_mul ((8 / Real.pi ^ 2) / R ^ 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      ring
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le hint (by
      filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      exact hbound y hy)
    refine hnorm.trans ?_
    have hval : ∫ y in Set.Ioi (0 : ℝ),
          (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / R ^ 2
        = (8 / Real.pi ^ 2) / R ^ 2 * (1 / (2 * Real.pi * (η - 1))) := by
      rw [show (fun y : ℝ => (8 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / R ^ 2)
          = fun y : ℝ => ((8 / Real.pi ^ 2) / R ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) from by
        funext y; ring]
      rw [MeasureTheory.integral_const_mul]
      rw [integral_exp_neg_mul_Ioi_xv3a (show (0:ℝ) < 2 * Real.pi * (η - 1) by
        have h0 : 0 < η - 1 := by linarith
        positivity)]
    rw [hval]
    have e : (8 / Real.pi ^ 2) / R ^ 2 * (1 / (2 * Real.pi * (η - 1)))
        = ((8 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (R ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e]
  · have hR2 : Filter.Tendsto (fun R : ℝ => R ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_zpow_atTop_atTop (by norm_num : (0:ℤ) < 2)
    have hinv := tendsto_inv_atTop_zero.comp hR2
    have hKey := hinv.const_mul ((8 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1))))
    simpa using hKey

/-- The shifted `Complex.exp`-damped `F` integral tends to `0` as `r → ∞`. -/
private lemma right_fs_tendsto_zero_add_xv3a {η : ℝ} (hη : 1 < η) :
    Filter.Tendsto (fun r : ℝ => ∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
    Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (a := fun r : ℝ =>
      ((10 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (r ^ 2)⁻¹) ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : (0:ℝ) < r := by linarith
    have hr2 : (0:ℝ) < r ^ 2 := by positivity
    show ‖∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ((10 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (r ^ 2)⁻¹
    have hbound : ∀ y : ℝ, y ∈ Set.Ioi (0 : ℝ) →
        ‖(1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I))‖
          ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / r ^ 2 := by
      intro y hy
      have hy0 : (0:ℝ) < y := hy
      have hz : ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ ℂ_ℤ :=
        iy_add_mem_integerComplement_xv3a (R := -r) (y := y) hy0
      have hre : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).re = -r := by
        simp [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]
      have him : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).im = y := by
        simp [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      have hzR : (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I).re ≤ 0 := by rw [hre]; linarith
      have hb := belam_add_one_bound_xv3a (z := ((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) hz hzR
      rw [him, abs_of_pos hy0] at hb
      rw [Complex.norm_mul, norm_exp_contour_xv3a (η := η) (-r) y]
      have hC : Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y)
          = Real.exp (-(2 * Real.pi * (η - 1)) * y) := by
        rw [← Real.exp_add]
        ring_nf
      have hsq : r ^ 2 ≤ ‖(((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
        rw [norm_add_I_mul_real_sq_xv3a]
        have : (-r : ℝ) ^ 2 = r ^ 2 := by ring
        nlinarith [sq_nonneg r, sq_nonneg y, this]
      calc ‖(1 + 2 * (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            ((((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1)‖ * Real.exp (-2 * Real.pi * η * y)
          ≤ ((10 / Real.pi ^ 2) * Real.exp (2 * Real.pi * y) / ‖(((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2)
              * Real.exp (-2 * Real.pi * η * y) :=
            mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
        _ = (10 / Real.pi ^ 2) * (Real.exp (2 * Real.pi * y) * Real.exp (-2 * Real.pi * η * y))
              / ‖(((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by ring
        _ = (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y)
              / ‖(((-r : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by rw [hC]
        _ ≤ (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / r ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hr2 hsq
    have hint : MeasureTheory.Integrable
        (fun y : ℝ => (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / r ^ 2)
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
      have hb := integrableOn_exp_mul_Ioi (show (-(2 * Real.pi * (η - 1)) : ℝ) < 0 by
          have h0 : 0 < η - 1 := by linarith
          have h2 : (2 : ℝ) * Real.pi * (η - 1) > 0 := by positivity
          linarith) 0
      have h1 := hb.const_mul ((10 / Real.pi ^ 2) / r ^ 2)
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      ring
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le hint (by
      filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with y hy
      exact hbound y hy)
    refine hnorm.trans ?_
    have hval : ∫ y in Set.Ioi (0 : ℝ),
          (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / r ^ 2
        = (10 / Real.pi ^ 2) / r ^ 2 * (1 / (2 * Real.pi * (η - 1))) := by
      rw [show (fun y : ℝ => (10 / Real.pi ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) / r ^ 2)
          = fun y : ℝ => ((10 / Real.pi ^ 2) / r ^ 2) * Real.exp (-(2 * Real.pi * (η - 1)) * y) from by
        funext y; ring]
      rw [MeasureTheory.integral_const_mul]
      rw [integral_exp_neg_mul_Ioi_xv3a (show (0:ℝ) < 2 * Real.pi * (η - 1) by
        have h0 : 0 < η - 1 := by linarith
        positivity)]
    rw [hval]
    have e : (10 / Real.pi ^ 2) / r ^ 2 * (1 / (2 * Real.pi * (η - 1)))
        = ((10 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1)))) * (r ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e]
  · have hR2 : Filter.Tendsto (fun r : ℝ => r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_zpow_atTop_atTop (by norm_num : (0:ℤ) < 2)
    have hinv := tendsto_inv_atTop_zero.comp hR2
    have hKey := hinv.const_mul ((10 / Real.pi ^ 2) * (1 / (2 * Real.pi * (η - 1))))
    simpa using hKey

/-- The `Ioi 0` integral of `(dite B - 1) * e (η * ·)` equals `Complex.I` times the `K₂` integral. -/
private lemma contour_integral_eq_sub_xv3a {η : ℝ} (hη : 1 < η) :
    ∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
      = Complex.I * ∫ y in Set.Ioi (0 : ℝ),
          (1 + 2 * (Complex.I * (y : ℂ)) *
              (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ))) ^ 2
            - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
            ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
  have hrect : ∀ Y : ℝ, 0 < Y → ∀ R : ℝ, 0 < R →
      (∫ x in (0:ℝ)..R,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (x : ℂ))
        )- (∫ x in (0:ℝ)..R,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
        )+ Complex.I * (∫ y in (0:ℝ)..Y,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((R : ℂ) + (y : ℂ) * Complex.I))
        )- Complex.I * ∫ y in (0:ℝ)..Y,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)) = 0 := by
    intro Y hY R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      ((fun z : ℂ => (1 + 2 * z *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
          Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)))
      (0 : ℂ) ((R : ℂ) + (Y : ℂ) * Complex.I)
      ((differentiable_belam_sub_one_exp_xv3a (η := η)).differentiableOn.mono
        (Set.subset_univ _))
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, zero_add, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      smul_eq_mul, mul_one, mul_zero, sub_zero] at h ⊢
    simpa only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, zero_add, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      smul_eq_mul, mul_one, mul_zero, sub_zero] using h
  have hbot : ∀ R : ℝ, 0 < R → ∀ Y : ℝ, 0 < Y →
      ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
        = (∫ x in (0:ℝ)..R,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
          )- Complex.I * (∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((R : ℂ) + (y : ℂ) * Complex.I))
          )+ Complex.I * ∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)) := by
    intro R hR Y hY
    have h := hrect Y hY R hR
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.I_re, Complex.I_im, zero_mul, zero_add, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_one, mul_zero, sub_zero] at h
    have hbotint : ∫ x in (0:ℝ)..R,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (x : ℂ))
        = ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x) :=
      intervalIntegral.integral_congr (fun x _ => bottom_integrand_eq_sub_xv3a η x)
    rw [← hbotint]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.neg_re, zero_mul, zero_add, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_one, mul_zero, sub_zero] at ⊢
    linear_combination h
  have hRlim : ∀ R : ℝ, 0 < R →
      ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
        = Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )- Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R hR
    have hTop : Filter.Tendsto (fun Y : ℝ => ∫ x in (0:ℝ)..R,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I)))
        Filter.atTop (nhds 0) := top_edge_tendsto_xv3a hη hR.le
    have hRight : Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((R : ℂ) + (y : ℂ) * Complex.I)))
        Filter.atTop
        (nhds (∫ y in Set.Ioi (0 : ℝ),
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((R : ℂ) + (y : ℂ) * Complex.I)))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_fs_sub_exp_R_xv3a hη hR.le) Filter.tendsto_id
    have hLeftInt : Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)))
        Filter.atTop
        (nhds (∫ y in Set.Ioi (0 : ℝ),
          (1 + 2 * (Complex.I * (y : ℂ)) *
              (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ))) ^ 2
            - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
            ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) := by
      have h := left_edge_tendsto_sub_xv3a (η := η) hη
      have hc : (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
          = fun Y : ℝ => ∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)) := by
        funext Y
        exact (intervalIntegral.integral_congr (E := ℂ)
          (fun y _ => (axis_integrand_eq_sub_xv3a η y).symm))
      rw [hc] at h
      exact h
    have hev : (fun Y : ℝ => ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))
        =ᶠ[Filter.atTop]
        fun Y : ℝ => (∫ x in (0:ℝ)..R,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
            )- Complex.I * (∫ y in (0:ℝ)..Y,
                ((fun z : ℂ => (1 + 2 * z *
                      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                    - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                        (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((R : ℂ) + (y : ℂ) * Complex.I))
            )+ Complex.I * ∫ y in (0:ℝ)..Y,
                ((fun z : ℂ => (1 + 2 * z *
                      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                    - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                        (z + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)) :=
      Filter.eventually_atTop.mpr ⟨1, fun Y hY => hbot R hR Y (by linarith)⟩
    have hRHS := (hTop.sub (hRight.const_mul Complex.I)).add (hLeftInt.const_mul Complex.I)
    have hlim := (tendsto_const_nhds (x := ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))).congr' hev
    have huniq := tendsto_nhds_unique hlim hRHS
    rw [huniq]
    ring
  have hbotlim : Filter.Tendsto (fun R : ℝ => ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))
      Filter.atTop (nhds (∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_bfun_sub_exp_xv3a hη) Filter.tendsto_id
  have hev2 : (fun R : ℝ => ∫ x in (0:ℝ)..R, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))
      =ᶠ[Filter.atTop]
      fun R : ℝ => Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )- Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)) :=
    Filter.eventually_atTop.mpr ⟨1, fun R hR => hRlim R (by linarith)⟩
  have hlim2 := hbotlim.congr' hev2
  have hRlim2 : Filter.Tendsto (fun R : ℝ => Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )- Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * ((R : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    ((R : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * ((R : ℂ) + (y : ℂ) * Complex.I)))
      Filter.atTop (nhds ((Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) - Complex.I * 0)) :=
    (tendsto_const_nhds (x := Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          ))).sub ((right_fs_tendsto_zero_sub_xv3a hη).const_mul Complex.I)
  have hfin := tendsto_nhds_unique hlim2 hRlim2
  simpa [sub_zero] using hfin

/-- The `Iio 0` integral of `(dite B + 1) * e (η * ·)` equals `-Complex.I` times the `K₃` integral. -/
private lemma contour_integral_eq_add_xv3a {η : ℝ} (hη : 1 < η) :
    ∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
      = -Complex.I * ∫ y in Set.Ioi (0 : ℝ),
          (1 + 2 * (Complex.I * (y : ℂ)) *
              (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ))) ^ 2
            - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
            ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
  have hrect : ∀ Y : ℝ, 0 < Y → ∀ R : ℝ, 0 < R →
      (∫ x in (-R:ℝ)..0,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (x : ℂ))
        )- (∫ x in (-R:ℝ)..0,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
        )+ Complex.I * (∫ y in (0:ℝ)..Y,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I))
        )- Complex.I * ∫ y in (0:ℝ)..Y,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) = 0 := by
    intro Y hY R hR
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      ((fun z : ℂ => (1 + 2 * z *
            (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
          - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
              (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
          Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)))
      ((-R : ℝ) : ℂ) ((0 : ℂ) + (Y : ℂ) * Complex.I)
      ((differentiable_belam_add_one_exp_xv3a (η := η)).differentiableOn.mono
        (Set.subset_univ _))
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
      zero_mul, zero_add, add_zero, smul_eq_mul, mul_one, mul_zero, sub_zero] at h ⊢
    simpa only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, zero_mul, zero_add, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      smul_eq_mul, mul_one, mul_zero, sub_zero] using h
  have hbot : ∀ R : ℝ, 0 < R → ∀ Y : ℝ, 0 < Y →
      ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
        = (∫ x in (-R:ℝ)..0,
            ((fun z : ℂ => (1 + 2 * z *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
          )- Complex.I * (∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I))
          )+ Complex.I * ∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R hR Y hY
    have h := hrect Y hY R hR
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.I_re, Complex.I_im, zero_mul, zero_add, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_one, mul_zero, sub_zero] at h
    have hbotint : ∫ x in (-R:ℝ)..0,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (x : ℂ))
        = ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x) :=
      intervalIntegral.integral_congr (fun x _ => bottom_integrand_eq_add_xv3a η x)
    rw [← hbotint]
    simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      Complex.ofReal_one, Complex.neg_re, zero_mul, zero_add, add_zero,
      Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul, mul_one, mul_zero, sub_zero] at ⊢
    linear_combination h
  have hRlim : ∀ R : ℝ, 0 < R →
      ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
        = -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )+ Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) := by
    intro R hR
    have hTop : Filter.Tendsto (fun Y : ℝ => ∫ x in (-R:ℝ)..0,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I)))
        Filter.atTop (nhds 0) := top_edge_tendsto_add_xv3a hη hR.le
    have hRight : Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)))
        Filter.atTop
        (nhds (∫ y in Set.Ioi (0 : ℝ),
          (1 + 2 * (Complex.I * (y : ℂ)) *
              (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ))) ^ 2
            - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
            ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) := by
      have h := left_edge_tendsto_add_xv3a (η := η) hη
      have hc : (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
          = fun Y : ℝ => ∫ y in (0:ℝ)..Y,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I)) := by
        funext Y
        exact (intervalIntegral.integral_congr (E := ℂ)
          (fun y _ => (axis_integrand_eq_add_xv3a η y).symm))
      rw [hc] at h
      exact h
    have hLeftR : Filter.Tendsto (fun Y : ℝ => ∫ y in (0:ℝ)..Y,
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
        Filter.atTop
        (nhds (∫ y in Set.Ioi (0 : ℝ),
          ((fun z : ℂ => (1 + 2 * z *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        (integrableOn_fs_add_exp_R_xv3a hη (r := R) hR.le) Filter.tendsto_id
    have hev : (fun Y : ℝ => ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x))
        =ᶠ[Filter.atTop]
        fun Y : ℝ => (∫ x in (-R:ℝ)..0,
              ((fun z : ℂ => (1 + 2 * z *
                    (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                  - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                      (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                  Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((x : ℂ) + (Y : ℂ) * Complex.I))
            )- Complex.I * (∫ y in (0:ℝ)..Y,
                ((fun z : ℂ => (1 + 2 * z *
                      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                    - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                        (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) ((y : ℂ) * Complex.I))
            )+ Complex.I * ∫ y in (0:ℝ)..Y,
                ((fun z : ℂ => (1 + 2 * z *
                      (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0 z) ^ 2
                    - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                        (z + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                    Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * z)) (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
      Filter.eventually_atTop.mpr ⟨1, fun Y hY => hbot R hR Y (by linarith)⟩
    have hRHS := (hTop.sub (hRight.const_mul Complex.I)).add (hLeftR.const_mul Complex.I)
    have hlim := (tendsto_const_nhds (x := ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x))).congr' hev
    have huniq := tendsto_nhds_unique hlim hRHS
    rw [huniq]
    ring
  -- reflection to the negative half-line
  have hnegint : ∀ R : ℝ, 0 < R →
      ∫ x in (-R:ℝ)..0, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
        = ∫ u in (0:ℝ)..R,
            (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u)) := by
    intro R hR
    have hneg1 := intervalIntegral.integral_comp_neg (f := fun v : ℝ => ((↑((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) v) : ℂ) + 1) * e (η * v)) (a := 0) (b := R)
    rw [hneg1]
    simp [neg_zero]
  have hint_neg : MeasureTheory.IntegrableOn
      (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u))) (Set.Ioi (0 : ℝ)) := by
    have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg).mpr (integrableOn_bfun_add_exp_xv3a hη)
    have hset : (fun u : ℝ => -u) ⁻¹' (Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) := by
      ext u
      simp [Set.mem_Ioi, Set.mem_Iio]
    rw [hset] at h
    exact h
  have hbotlim : Filter.Tendsto (fun R : ℝ => ∫ u in (0:ℝ)..R,
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u)))
      Filter.atTop (nhds (∫ u in Set.Ioi (0 : ℝ),
      (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint_neg Filter.tendsto_id
  have hneg : ∫ u in Set.Ioi (0 : ℝ),
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u))
      = ∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x) := by
    have h2 := integral_comp_neg_Ioi (0 : ℝ) (fun v : ℝ => ((↑((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) v : ℂ)) + 1) * e (η * v))
    rw [neg_zero] at h2
    have h3 : Set.Iic (0 : ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) :=
      (MeasureTheory.Iio_ae_eq_Iic' (a := 0) Real.volume_singleton).symm
    exact h2.trans (MeasureTheory.setIntegral_congr_set h3)
  have hev : (fun R : ℝ => ∫ u in (0:ℝ)..R,
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (-u) : ℂ) + 1) * e (η * (-u)))
      =ᶠ[Filter.atTop]
      (fun R : ℝ => -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )+ Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I))) :=
    Filter.eventually_atTop.mpr ⟨1, fun R hR => (hnegint R (by linarith)).symm.trans (hRlim R (by linarith))⟩
  have hlim := hbotlim.congr' hev
  have hRlim2 : Filter.Tendsto (fun R : ℝ => -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          )+ Complex.I * ∫ y in Set.Ioi (0 : ℝ),
              (1 + 2 * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
                  (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ^ 2
                - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                    (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
                Complex.exp ((2 : ℂ) * ↑Real.pi * Complex.I * (η : ℂ) * (((-R : ℝ) : ℂ) + (y : ℂ) * Complex.I)))
      Filter.atTop (nhds ((-Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))) + Complex.I * 0)) :=
    (tendsto_const_nhds (x := -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
            (1 + 2 * (Complex.I * (y : ℂ)) *
                (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ))) ^ 2
              - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
                  (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
              ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)
          ))).add ((right_fs_tendsto_zero_add_xv3a hη).const_mul Complex.I)
  have hfin := tendsto_nhds_unique hlim hRlim2
  rw [hneg] at hfin
  -- hfin : ∫ x in Iio 0, (dite + 1) * e = -Complex.I * K₃ + Complex.I * 0
  simpa [add_zero] using hfin

/-- The difference of the `K₂` and `K₃` imaginary-axis integrals. -/
private lemma k2_sub_k3_eq_xv3a {η : ℝ} (hη : 1 < η) :
    (∫ y in Set.Ioi (0 : ℝ),
      (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
      - (∫ y in Set.Ioi (0 : ℝ),
        (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
      = ((-(1 / (Real.pi * η)) : ℝ) : ℂ) := by
  have hsub : (∫ y in Set.Ioi (0 : ℝ),
        (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 - 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
      - (∫ y in Set.Ioi (0 : ℝ),
        (1 + 2 * (Complex.I * (y : ℂ)) *
          (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ))) ^ 2
        - 2 * ∑' n : ℕ, (dslope (fun u : ℂ => Complex.sin (Real.pi * u) / Real.pi) 0
            (Complex.I * (y : ℂ) + ((n + 1 : ℕ) : ℂ))) ^ 2 + 1) *
        ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
      = ∫ y in Set.Ioi (0 : ℝ), (-2 * ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)) := by
    rw [← MeasureTheory.integral_sub (integrableOn_belam_sub_one_exp_xv3a hη)
      (integrableOn_belam_add_one_exp_xv3a hη)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hsub]
  have hval : ∫ y in Set.Ioi (0 : ℝ), (-2 * ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
      = ((-(1 / (Real.pi * η)) : ℝ) : ℂ) := by
    have h1 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * η * y)) = 1 / (2 * Real.pi * η) := by
      have h2 : (fun y : ℝ => Real.exp (-(2 * Real.pi * η * y)))
          = fun y : ℝ => Real.exp (-(2 * Real.pi * η) * y) := by
        funext y
        congr 1
        ring
      rw [h2]
      exact integral_exp_neg_mul_Ioi_xv3a (show (0:ℝ) < 2 * Real.pi * η by positivity)
    have h3 : (∫ y in Set.Ioi (0 : ℝ), (-2 * ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ)))
        = ∫ y in Set.Ioi (0 : ℝ), (((-2 * Real.exp (-(2 * Real.pi * η * y))) : ℝ) : ℂ) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with y
      push_cast
      ring
    have h2 : ∫ y in Set.Ioi (0 : ℝ), (-2 * ((Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ))
        = (-2:ℝ) * ((∫ y in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * η * y)) : ℝ) : ℂ) := by
      rw [h3, integral_complex_ofReal]
      have h4 : (∫ y in Set.Ioi (0 : ℝ), (-2 * Real.exp (-(2 * Real.pi * η * y))))
          = -2 * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-(2 * Real.pi * η * y)) := by
        rw [MeasureTheory.integral_const_mul]
      rw [h4]
      push_cast
      ring
    rw [h2, h1]
    push_cast
    ring
  rw [hval]

/-- The half-plane `A`-integral: whole-line evaluation of `∫ (dite B − sign B) e(η ·)`. -/
private lemma a_zero_eq_xv3a {η : ℝ} (hη : 1 < η) :
    (∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
      )+ ∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
      = -Complex.I * ((1 / (Real.pi * η) : ℝ) : ℂ) := by
  rw [contour_integral_eq_sub_xv3a hη, contour_integral_eq_add_xv3a hη]
  have hsub := k2_sub_k3_eq_xv3a hη
  have e1 : ∀ a b : ℂ, Complex.I * a + -Complex.I * b = Complex.I * (a - b) := by
    intro a b
    ring
  rw [e1, hsub]
  push_cast
  ring

/-! ### The `A`-function integrability (tag xv3a) -/

/-- The `A` function is integrable on `Ioi 0`. -/
private lemma a_integrableOn_Ioi_xv3a (η : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Ioi (0 : ℝ)) := by
  have hcc : Continuous (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (η * u)) :=
    ((Complex.continuous_ofReal.comp continuous_bfun_xv3a).sub continuous_const).mul (by unfold e; fun_prop)
  have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Ioc 0 1) := by
    refine ((hcc.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro u hu
    show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (η * u) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)
    rw [Real.sign_of_pos (show (0:ℝ) < u from hu.1), Complex.ofReal_one]
  have h2 : MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Ioi 1) := by
    refine MeasureTheory.Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) one_pos).const_mul (2 / Real.pi ^ 2)) ?_ ?_
    · have hseq : (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u))
          =ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
          (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (η * u)) := by
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
        show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (η * u)
        rw [Real.sign_of_pos (show (0:ℝ) < u from zero_lt_one.trans_le hu.le), Complex.ofReal_one]
      exact (aestronglyMeasurable_congr hseq).mpr hcc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
      have hu1 : (1:ℝ) ≤ u := hu.le
      have hu0 : (0:ℝ) < u := by linarith
      rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      have h1' := abs_bfun_sub_one_le_xv3a (u := u) hu1
      have hn : ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u))‖ = |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - Real.sign u| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hn, Real.sign_of_pos hu0]
      have h2' : (2 / Real.pi ^ 2) / u ^ 2 = (2 / Real.pi ^ 2) * u ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg hu0.le (2:ℝ), Real.rpow_two]
        field_simp
      rw [← h2']
      exact h1'
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)
  have h := h1.union h2
  rw [hunion] at h
  exact h

/-- The `A` function is integrable on `Iio 0`. -/
private lemma a_integrableOn_Iio_xv3a (η : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Iio (0 : ℝ)) := by
  have hcc : Continuous (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (η * u)) :=
    ((Complex.continuous_ofReal.comp continuous_bfun_xv3a).add continuous_const).mul (by unfold e; fun_prop)
  have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Ico (-1) 0) := by
    refine ((hcc.continuousOn.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self).congr_fun ?_ measurableSet_Ico
    intro u hu
    show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (η * u) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)
    rw [Real.sign_of_neg (show u < (0:ℝ) from hu.2)]
    simp
  have h2 : MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) (Set.Iio (-1)) := by
    have hpow : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ (-(2:ℝ))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) one_pos
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => (-x) ^ (-(2:ℝ))) (Set.Iio (-1 : ℝ)) := by
      have hmap := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        measurableEmbedding_neg).mpr hpow
      have hset : (fun x : ℝ => -x) ⁻¹' (Set.Ioi (1 : ℝ)) = Set.Iio (-1 : ℝ) := by
        ext x
        show -x ∈ Set.Ioi (1 : ℝ) ↔ x ∈ Set.Iio (-1 : ℝ)
        simp only [Set.mem_Ioi, Set.mem_Iio]
        constructor <;> intro h <;> linarith
      rw [hset] at hmap
      exact hmap
    refine MeasureTheory.Integrable.mono' (hint.const_mul (2 / Real.pi ^ 2)) ?_ ?_
    · have hseq : (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u))
          =ᵐ[volume.restrict (Set.Iio (-1 : ℝ))]
          (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (η * u)) := by
        filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Iio] with u hu
        show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (η * u)
        rw [Real.sign_of_neg (show u < (0:ℝ) from lt_of_le_of_lt hu.le (by norm_num))]
        simp
      exact (aestronglyMeasurable_congr hseq).mpr hcc.aestronglyMeasurable
    · filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Iio] with u hu
      have hu1 : u ≤ (-1:ℝ) := hu.le
      have hu0 : u < 0 := by linarith
      have hu0' : (0:ℝ) < -u := by linarith
      rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      have h1' := abs_bfun_add_one_le_xv3a (u := u) hu1
      have hn : ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u))‖ = |(fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u - Real.sign u| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hn, Real.sign_of_neg hu0, sub_neg_eq_add]
      have h2' : (2 / Real.pi ^ 2) / u ^ 2 = (2 / Real.pi ^ 2) * (-u) ^ (-(2:ℝ)) := by
        rw [Real.rpow_neg hu0'.le (2:ℝ), Real.rpow_two]
        rw [show ((-u : ℝ) ^ 2) = u ^ 2 from by ring]
        field_simp
      rw [← h2']
      exact h1'
  have hunion : Set.Iio (-1 : ℝ) ∪ Set.Ico (-1 : ℝ) 0 = Set.Iio (0 : ℝ) := by
    rw [Set.Iio_union_Ico_eq_Iio (show (-1:ℝ) ≤ 0 by norm_num)]
  have h := h2.union h1
  rw [hunion] at h
  exact h

/-! ### Whole-line evaluation of `Â` for all `|η| ≥ 1` (tag xv3a) -/

/-- `Â(η) = -I / (π η)` for `η ≥ 1`; the boundary `η = 1` follows by dominated convergence. -/
private lemma a_zero_ge_xv3a {η : ℝ} (hη : 1 ≤ η) :
    (∫ x in Set.Ioi (0 : ℝ),
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))
      + (∫ x in Set.Iio (0 : ℝ),
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x))
      = -Complex.I * ((1 / (Real.pi * η) : ℝ) : ℂ) := by
  rcases hη.eq_or_lt with rfl | hη1
  · have hηk : Filter.Tendsto (fun k : ℕ => (1 + ((k : ℝ) + 1)⁻¹ : ℝ)) Filter.atTop (nhds (1 : ℝ)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop
      have h2 := tendsto_inv_atTop_zero.comp h1
      simpa using tendsto_const_nhds.add h2
    have hlim_Ioi : Filter.Tendsto
        (fun k : ℕ => ∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
        Filter.atTop (nhds (∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 : ℝ) * u))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun u : ℝ => ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1)‖) ?_ ?_ ?_ ?_ (f := fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 : ℝ) * u))
      · intro k
        exact ((Complex.continuous_ofReal.comp continuous_bfun_xv3a).sub continuous_const).mul
          (by unfold e; fun_prop) |>.aestronglyMeasurable
      · have h1 := integrableOn_bfun_sub_exp_xv3a (η := 2) (by norm_num)
        have h1n : MeasureTheory.IntegrableOn (fun u : ℝ => ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (2 * u)‖) (Set.Ioi (0 : ℝ)) volume := h1.norm
        refine h1n.congr_fun (fun u _ => ?_) measurableSet_Ioi
        show ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e (2 * u)‖ = ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1)‖
        rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      · intro k
        filter_upwards with u
        rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      · filter_upwards with u
        have h3 := hηk.mul_const u
        have h4 : Filter.Tendsto (fun k : ℕ => e ((1 + ((k : ℝ) + 1)⁻¹) * u)) Filter.atTop
            (nhds (e ((1 : ℝ) * u))) :=
          ((by unfold e; fun_prop : Continuous e).continuousAt (x := (1 : ℝ) * u)).tendsto.comp h3
        exact h4.const_mul ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1))
    have hlim_Iio : Filter.Tendsto
        (fun k : ℕ => ∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
        Filter.atTop (nhds (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 : ℝ) * u))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun u : ℝ => ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1)‖) ?_ ?_ ?_ ?_ (f := fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 : ℝ) * u))
      · intro k
        exact ((Complex.continuous_ofReal.comp continuous_bfun_xv3a).add continuous_const).mul
          (by unfold e; fun_prop) |>.aestronglyMeasurable
      · have h1 := integrableOn_bfun_add_exp_xv3a (η := 2) (by norm_num)
        have h1n : MeasureTheory.IntegrableOn (fun u : ℝ => ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (2 * u)‖) (Set.Iio (0 : ℝ)) volume := h1.norm
        refine h1n.congr_fun (fun u _ => ?_) measurableSet_Iio
        show ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e (2 * u)‖ = ‖(((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1)‖
        rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      · intro k
        filter_upwards with u
        rw [Complex.norm_mul, norm_e_xv3a, mul_one]
      · filter_upwards with u
        have h3 := hηk.mul_const u
        have h4 : Filter.Tendsto (fun k : ℕ => e ((1 + ((k : ℝ) + 1)⁻¹) * u)) Filter.atTop
            (nhds (e ((1 : ℝ) * u))) :=
          ((by unfold e; fun_prop : Continuous e).continuousAt (x := (1 : ℝ) * u)).tendsto.comp h3
        exact h4.const_mul (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1)
    have hlim_sum : Filter.Tendsto
        (fun k : ℕ => (∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
          + (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u)))
        Filter.atTop (nhds ((∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 : ℝ) * u))
          + (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 : ℝ) * u)))) :=
      hlim_Ioi.add hlim_Iio
    have hsum : ∀ k : ℕ, (∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
          + (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
          = -Complex.I * ((1 / (Real.pi * (1 + ((k : ℝ) + 1)⁻¹)) : ℝ) : ℂ) := by
      intro k
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      exact a_zero_eq_xv3a (by linarith)
    have hπ : Filter.Tendsto (fun k : ℕ => Real.pi * (1 + ((k : ℝ) + 1)⁻¹)) Filter.atTop (nhds (Real.pi * 1)) :=
      hηk.const_mul Real.pi
    have hdiv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (Real.pi * (1 + ((k : ℝ) + 1)⁻¹))) Filter.atTop
        (nhds (1 / (Real.pi * 1))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hπ (by positivity)
    have hcast : Filter.Tendsto (fun k : ℕ => ((1 / (Real.pi * (1 + ((k : ℝ) + 1)⁻¹)) : ℝ) : ℂ)) Filter.atTop
        (nhds ((1 / (Real.pi * 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hdiv
    have hrhs : Filter.Tendsto
        (fun k : ℕ => -Complex.I * ((1 / (Real.pi * (1 + ((k : ℝ) + 1)⁻¹)) : ℝ) : ℂ))
        Filter.atTop (nhds (-Complex.I * ((1 / (Real.pi * 1) : ℝ) : ℂ))) :=
      hcast.const_mul (-Complex.I)
    have hcongr : (fun k : ℕ => -Complex.I * ((1 / (Real.pi * (1 + ((k : ℝ) + 1)⁻¹)) : ℝ) : ℂ))
        =ᶠ[Filter.atTop]
        (fun k : ℕ => (∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
          + (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))) :=
      Filter.Eventually.of_forall fun k => (hsum k).symm
    have hlim_rhs : Filter.Tendsto
        (fun k : ℕ => (∫ u in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u))
          + (∫ u in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) + 1) * e ((1 + ((k : ℝ) + 1)⁻¹) * u)))
        Filter.atTop (nhds (-Complex.I * ((1 / (Real.pi * 1) : ℝ) : ℂ))) :=
      Filter.Tendsto.congr' hcongr hrhs
    exact (tendsto_nhds_unique hlim_rhs hlim_sum).symm
  · exact a_zero_eq_xv3a hη1

/-- `Â(η) = -I / (π η)` for `η ≤ -1`. -/
private lemma a_zero_le_xv3a {η : ℝ} (hη : η ≤ -1) :
    (∫ x in Set.Ioi (0 : ℝ),
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x))
      + (∫ x in Set.Iio (0 : ℝ),
        (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x))
      = -Complex.I * ((1 / (Real.pi * η) : ℝ) : ℂ) := by
  have h := a_zero_ge_xv3a (η := -η) (by linarith)
  have hconj : (starRingEnd ℂ) ((∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e ((-η) * x))
      + (∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e ((-η) * x)))
      = (starRingEnd ℂ) (-Complex.I * ((1 / (Real.pi * (-η)) : ℝ) : ℂ)) := by rw [h]
  rw [map_add, ← integral_conj, ← integral_conj] at hconj
  have e1 : ∀ x : ℝ, (starRingEnd ℂ) ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e ((-η) * x)) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x) := by
    intro x
    rw [map_mul, map_sub, Complex.conj_ofReal, map_one, conj_e252_xv3a]
    have h2 : -((-η) * x) = η * x := by rw [← neg_mul, neg_neg]
    rw [h2]
  have e2 : ∀ x : ℝ, (starRingEnd ℂ) ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e ((-η) * x)) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x) := by
    intro x
    rw [map_mul, map_add, Complex.conj_ofReal, map_one, conj_e252_xv3a]
    have h2 : -((-η) * x) = η * x := by rw [← neg_mul, neg_neg]
    rw [h2]
  rw [integral_congr_ae (Filter.Eventually.of_forall e1), integral_congr_ae (Filter.Eventually.of_forall e2)] at hconj
  have hηne : η ≠ 0 := by linarith
  have hRHS : (starRingEnd ℂ) (-Complex.I * ((1 / (Real.pi * (-η)) : ℝ) : ℂ))
      = -Complex.I * ((1 / (Real.pi * η) : ℝ) : ℂ) := by
    have hr : (1 / (Real.pi * (-η)) : ℝ) = -(1 / (Real.pi * η)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rw [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal, hr, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [hRHS] at hconj
  exact hconj

/-! ### Whole-line evaluation of `Â(η)` (tag xv3a) -/

/-- The full-line `A`-integrand is integrable. -/
private lemma integrable_a_xv3a (η : ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u)) volume := by
  have h1 := a_integrableOn_Ioi_xv3a η
  have h2 := a_integrableOn_Iio_xv3a η
  have hzero : MeasureTheory.IntegrableOn (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e (η * u))
      {0} volume := integrableOn_singleton (by simp) (by simp)
  have h3 : Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) ∪ {0} = Set.univ := by
    rw [Set.Iio_union_Ioi, Set.compl_union_self]
  rw [← integrableOn_univ, ← h3]
  exact (h2.union h1).union hzero

/-- `Â(η) = ∫ A = -I / (π η)` for `1 ≤ |η|`. -/
private lemma a_full_integral_eq_xv3a {η : ℝ} (hη : 1 ≤ |η|) :
    (∫ x : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x))
      = -Complex.I * ((1 / (Real.pi * η) : ℝ) : ℂ) := by
  have hsplit : (∫ x : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x))
      = (∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x))
        + (∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x)) := by
    have h := MeasureTheory.integral_add_compl₀ (measurableSet_Ioi (a := (0 : ℝ))).nullMeasurableSet (integrable_a_xv3a η)
    rw [← h]
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by
      ext x
      simp [Set.mem_Ioi, Set.mem_Iic]
    rw [hcompl]
    have h2 : Set.Iic (0 : ℝ) =ᵐ[volume] Set.Iio (0 : ℝ) :=
      (MeasureTheory.Iio_ae_eq_Iic' (a := (0 : ℝ)) Real.volume_singleton).symm
    rw [MeasureTheory.setIntegral_congr_set h2]
  rw [hsplit]
  have hIoi : (∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x))
      = ∫ x in Set.Ioi (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => by
      show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - 1) * e (η * x)
      rw [Real.sign_of_pos (Set.mem_Ioi.mp hx), Complex.ofReal_one])
  have hIio : (∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x))
      = ∫ x in Set.Iio (0 : ℝ), (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Iio (fun x hx => by
      show (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) - ↑(Real.sign x)) * e (η * x) = (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) x : ℂ) + 1) * e (η * x)
      rw [Real.sign_of_neg (Set.mem_Iio.mp hx)]
      simp)
  rw [hIoi, hIio]
  by_cases hpos : 0 ≤ η
  · have h1 : 1 ≤ η := by rwa [abs_of_nonneg hpos] at hη
    exact a_zero_ge_xv3a h1
  · have h1 : η ≤ -1 := by
      have h2 : |η| = -η := abs_of_neg (not_le.mp hpos)
      rw [h2] at hη
      linarith
    exact a_zero_le_xv3a h1

/-! ### The exponential kernel and the indicator integral (tag xv3a) -/

/-- `d/dx e (ξ y) = 2 * π * I * ξ * e (ξ x)`. -/
private lemma hasDerivAt_e_mul_xv3a (ξ : ℝ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => e (ξ * y)) ((2 * Real.pi * Complex.I * (ξ : ℂ)) * e (ξ * x)) x := by
  have hf : HasDerivAt (fun y : ℝ => (↑(ξ * y) : ℂ)) ((ξ : ℂ)) x := by
    have h1 : HasDerivAt (fun y : ℝ => (ξ * y)) ξ x := by
      simpa using (hasDerivAt_id x).const_mul ξ
    exact h1.ofReal_comp
  have h2 := hf.const_mul (2 * Real.pi * Complex.I)
  have h3 := (Complex.hasDerivAt_exp (2 * Real.pi * Complex.I * ↑(ξ * x))).comp x h2
  have h4 : Complex.exp (2 * Real.pi * Complex.I * ↑(ξ * x)) * ((2 * Real.pi * Complex.I) * ↑ξ)
      = (2 * Real.pi * Complex.I * (ξ : ℂ)) * Complex.exp (2 * Real.pi * Complex.I * ↑(ξ * x)) := by
    ring
  rw [h4] at h3
  exact h3

/-- The exponential integral over an interval. -/
private lemma sfun_indicator_integral_xv3a {ξ : ℝ} (hξ : ξ ≠ 0) (a b : ℝ) :
    ∫ x in a..b, e (ξ * x) = (e (ξ * b) - e (ξ * a)) / (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  have hc : (2 * Real.pi * Complex.I * (ξ : ℂ)) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hpi) Complex.I_ne_zero) hξ' 
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => e (ξ * y) / (2 * Real.pi * Complex.I * (ξ : ℂ))) (e (ξ * x)) x := by
    intro x _
    have h1 := hasDerivAt_e_mul_xv3a ξ x
    have h2 := h1.div_const (2 * Real.pi * Complex.I * (ξ : ℂ))
    have h3 : (2 * Real.pi * Complex.I * (ξ : ℂ)) * e (ξ * x) / (2 * Real.pi * Complex.I * (ξ : ℂ))
        = e (ξ * x) := mul_div_cancel_left₀ _ hc
    rw [h3] at h2
    exact h2
  have hint : IntervalIntegrable (fun x : ℝ => e (ξ * x)) volume a b :=
    (by unfold e; fun_prop : Continuous (fun x : ℝ => e (ξ * x))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [sub_div]

/-! ### The `Selberg` `S`-function splits and the transform vanishes (tag xv3a) -/

/-- `S` splits pointwise into the sign part and the `A`-part. -/
private lemma sfun_split_xv3a {δ : ℝ} (hδ : 0 < δ) (M : ℤ) (N : ℕ) (x : ℝ) :
    (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x =
      ((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)))
        + (1 / 2) * ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) := by
  have h1 : Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))) = Real.sign (x - ((M + 1 : ℤ) : ℝ)) := by
    have h2 : ∀ t : ℝ, δ * t < 0 ↔ t < 0 := fun t =>
      ⟨fun h => by
        by_contra h'
        push_neg at h'
        exact not_lt_of_ge (mul_nonneg hδ.le h') h, fun h => mul_neg_of_pos_of_neg hδ h⟩
    have h4 : ∀ t : ℝ, 0 < δ * t ↔ 0 < t := fun t =>
      ⟨fun h => by
        by_contra h'
        push_neg at h'
        exact not_le_of_gt h (mul_nonpos_of_nonneg_of_nonpos hδ.le h'), fun h => mul_pos hδ h⟩
    by_cases h : x < ((M + 1 : ℤ) : ℝ)
    · rw [Real.sign_of_neg ((h2 _).mpr (by linarith)), Real.sign_of_neg (by linarith)]
    · push_neg at h
      by_cases h2' : x = ((M + 1 : ℤ) : ℝ)
      · rw [h2', sub_self, mul_zero, Real.sign_zero]
      · rw [Real.sign_of_pos ((h4 _).mpr (sub_pos.mpr (lt_of_le_of_ne h (fun hc => h2' hc.symm)))),
            Real.sign_of_pos (sub_pos.mpr (lt_of_le_of_ne h (fun hc => h2' hc.symm)))]
  have h2 : Real.sign (δ * (((M + N : ℤ) : ℝ) - x)) = Real.sign (((M + N : ℤ) : ℝ) - x) := by
    have h3 : ∀ t : ℝ, δ * t < 0 ↔ t < 0 := fun t =>
      ⟨fun h => by
        by_contra h'
        push_neg at h'
        exact not_lt_of_ge (mul_nonneg hδ.le h') h, fun h => mul_neg_of_pos_of_neg hδ h⟩
    have h4 : ∀ t : ℝ, 0 < δ * t ↔ 0 < t := fun t =>
      ⟨fun h => by
        by_contra h'
        push_neg at h'
        exact not_le_of_gt h (mul_nonpos_of_nonneg_of_nonpos hδ.le h'), fun h => mul_pos hδ h⟩
    by_cases h : ((M + N : ℤ) : ℝ) - x < 0
    · rw [Real.sign_of_neg ((h3 _).mpr h), Real.sign_of_neg h]
    · push_neg at h
      by_cases h5 : ((M + N : ℤ) : ℝ) - x = 0
      · rw [h5, mul_zero, Real.sign_zero]
      · rw [Real.sign_of_pos ((h4 _).mpr (lt_of_le_of_ne h (Ne.symm h5))),
            Real.sign_of_pos (lt_of_le_of_ne h (Ne.symm h5))]
  rw [h1, h2]
  ring
/-! ### The exponential kernel and the Selberg transform finish (tag xv3a) -/

/-- `e (k : ℝ) = 1` for integer `k`. -/
private lemma e_int_xv3a (k : ℤ) : e ((k : ℝ)) = 1 := by
  unfold e
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- `|S x| ≤ (8/(π²δ²))·|x|⁻²` outside `|x| ≥ 2(|a|+|b|) + 2/δ + 2`. -/
private lemma sfun_abs_decay_xv3a {δ : ℝ} (hδ : 0 < δ) {M : ℤ} {N : ℕ} (hN : 1 ≤ N)
    {x : ℝ} (hx : 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 ≤ |x|) :
    |((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x)| ≤ (8 / (Real.pi ^ 2 * δ ^ 2)) * |x| ^ (-2 : ℝ) := by
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNM : ((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ) = (N : ℝ) - 1 := by push_cast; ring
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have h1d : (0 : ℝ) < 1 / δ := by positivity
  have hAl : ((M + 1 : ℤ) : ℝ) ≤ |((M + 1 : ℤ) : ℝ)| := le_abs_self _
  have hBl : ((M + N : ℤ) : ℝ) ≤ |((M + N : ℤ) : ℝ)| := le_abs_self _
  have hAabsL : -|((M + 1 : ℤ) : ℝ)| ≤ ((M + 1 : ℤ) : ℝ) := neg_abs_le _
  have hBabsL : -|((M + N : ℤ) : ℝ)| ≤ ((M + N : ℤ) : ℝ) := neg_abs_le _
  have hx0 : x ≠ 0 := by
    have h : (0 : ℝ) < |x| := by linarith [hx, h1d]
    exact abs_ne_zero.mp (ne_of_gt h)
  by_cases hxs : 0 ≤ x
  · have hxabs : |x| = x := abs_of_nonneg hxs
    have hxR : 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 ≤ x := by rwa [hxabs] at hx
    have hxpos : (0 : ℝ) < x := by nlinarith [hxR, h1d]
    have hB1 : ((M + N : ℤ) : ℝ) + 1 / δ ≤ x := by nlinarith [hxR, hAl, hBl, h1d]
    have htail := abs_sfun_tail_right_le_xv3a hδ hN hB1
    have hxB : x / 2 ≤ x - ((M + N : ℤ) : ℝ) := by
      have hB2 : |((M + N : ℤ) : ℝ)| ≤ x / 2 := by nlinarith [hxR]
      nlinarith [hBl, hB2]
    have hxBpos : (0 : ℝ) < x - ((M + N : ℤ) : ℝ) := by nlinarith [hxR, hBl, h1d]
    have hx2pos : (0 : ℝ) < x / 2 := by nlinarith [hxR, h1d]
    have hsq1 : (x / 2) ^ 2 ≤ (x - ((M + N : ℤ) : ℝ)) ^ 2 := pow_le_pow_left₀ hx2pos.le hxB 2
    have hsq2 : (0 : ℝ) < (x / 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hx2pos)
    have h0 : (0 : ℝ) ≤ 2 / (Real.pi ^ 2 * δ ^ 2) := by positivity
    have hkey := div_le_div_of_nonneg_left h0 hsq2 hsq1
    have hfin : (2 / (Real.pi ^ 2 * δ ^ 2)) / (x / 2) ^ 2 = (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 := by
      field_simp
      ring
    have hrpow : (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 = (8 / (Real.pi ^ 2 * δ ^ 2)) * |x| ^ (-2 : ℝ) := by
      rw [hxabs, Real.rpow_neg hxpos.le, Real.rpow_two]
      ring
    calc |((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x)| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (x - ((M + N : ℤ) : ℝ)) ^ 2 := htail
      _ ≤ (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 := by rwa [hfin] at hkey
      _ = (8 / (Real.pi ^ 2 * δ ^ 2)) * |x| ^ (-2 : ℝ) := hrpow
  · have hxabs : |x| = -x := abs_of_neg (not_le.mp hxs)
    have hxR : 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 ≤ -x := by rwa [hxabs] at hx
    have hxneg : x < 0 := not_le.mp hxs
    have hA1 : x ≤ ((M + 1 : ℤ) : ℝ) - 1 / δ := by nlinarith [hxR, hAabsL, h1d]
    have htail := abs_sfun_tail_left_le_xv3a hδ hN hA1
    have hxA : -x / 2 ≤ ((M + 1 : ℤ) : ℝ) - x := by
      have hA2 : |((M + 1 : ℤ) : ℝ)| ≤ -x / 2 := by nlinarith [hxR]
      nlinarith [hAabsL, hA2]
    have hxApos : (0 : ℝ) < ((M + 1 : ℤ) : ℝ) - x := by nlinarith [hxR, hAabsL, h1d]
    have hx2pos : (0 : ℝ) < -x / 2 := by nlinarith [hxR]
    have hsq1 : (-x / 2) ^ 2 ≤ (((M + 1 : ℤ) : ℝ) - x) ^ 2 := pow_le_pow_left₀ hx2pos.le hxA 2
    have hsq2 : (0 : ℝ) < (-x / 2) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hx2pos)
    have h0 : (0 : ℝ) ≤ 2 / (Real.pi ^ 2 * δ ^ 2) := by positivity
    have hkey := div_le_div_of_nonneg_left h0 hsq2 hsq1
    have hfin : (2 / (Real.pi ^ 2 * δ ^ 2)) / (-x / 2) ^ 2 = (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 := by
      field_simp
      ring
    have hrpow : (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 = (8 / (Real.pi ^ 2 * δ ^ 2)) * |x| ^ (-2 : ℝ) := by
      rw [hxabs, Real.rpow_neg (neg_nonneg.mpr (le_of_lt hxneg)), Real.rpow_two]
      have h2 : (-x) ^ 2 = x ^ 2 := by ring
      rw [h2]
      ring
    calc |((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x)| ≤ (2 / (Real.pi ^ 2 * δ ^ 2)) / (((M + 1 : ℤ) : ℝ) - x) ^ 2 := htail
      _ ≤ (8 / (Real.pi ^ 2 * δ ^ 2)) / x ^ 2 := by rwa [hfin] at hkey
      _ = (8 / (Real.pi ^ 2 * δ ^ 2)) * |x| ^ (-2 : ℝ) := hrpow

/-- The phase-twisted `S` weight decays like `|x|⁻²`. -/
private lemma sfun_decay_phase_xv3a {δ : ℝ} (hδ : 0 < δ) {M : ℤ} {N : ℕ} (hN : 1 ≤ N) (c : ℝ) :
    Asymptotics.IsBigO (Filter.cocompact ℝ) (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * c)) (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  have hR : (0 : ℝ) ≤ 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 := by
    have h1d : (0 : ℝ) < 1 / δ := by positivity
    positivity
  refine ⟨8 / (Real.pi ^ 2 * δ ^ 2), ?_⟩
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
  have hnormg : ∀ x : ℝ, ‖(fun x : ℝ => |x| ^ (-2 : ℝ)) x‖ = |x| ^ (-2 : ℝ) := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  constructor
  · rw [Filter.eventually_atBot]
    refine ⟨-(2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2), fun x hx => ?_⟩
    have hx' : 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 ≤ |x| := by
      have hR0 : (0 : ℝ) < 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 := by positivity
      have hnegS : -(2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2) < 0 := neg_lt_zero.mpr hR0
      have hxneg : x < 0 := lt_of_le_of_lt hx hnegS
      rw [abs_of_neg hxneg]
      have hS := neg_le_neg hx
      rwa [neg_neg] at hS
    have h1 : ‖((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ))‖ = ‖(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x‖ := by norm_cast
    rw [norm_mul, norm_e_xv3a, mul_one, h1, hnormg]
    exact sfun_abs_decay_xv3a hδ hN hx'
  · rw [Filter.eventually_atTop]
    refine ⟨2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2, fun x hx => ?_⟩
    have hx' : 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 ≤ |x| := by
      have hR0 : (0 : ℝ) < 2 * (|((M + 1 : ℤ) : ℝ)| + |((M + N : ℤ) : ℝ)|) + 2 * (1 / δ) + 2 := by positivity
      have hxpos : 0 ≤ x := le_of_lt (lt_of_lt_of_le hR0 hx)
      rw [abs_of_nonneg hxpos]
      exact hx
    have h1 : ‖((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ))‖ = ‖(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x‖ := by norm_cast
    rw [norm_mul, norm_e_xv3a, mul_one, h1, hnormg]
    exact sfun_abs_decay_xv3a hδ hN hx'

/-- Evaluate the Fourier transform of a phase-twisted Selberg weight. -/
private lemma fs_fourier_xv3a {δ : ℝ} (hδ : 0 < δ) {M : ℤ} {N : ℕ} (hN : 1 ≤ N)
    (c k : ℝ) :
    FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * c)) k
      = ∫ x : ℝ, (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e ((c - k) * x) := by
  rw [Real.fourier_eq']
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro v
  have e1 : Complex.exp (↑(-2 * Real.pi * (v * k)) * Complex.I) = e (-(k * v)) := by
    unfold e
    congr 1
    push_cast
    ring
  calc Complex.exp (↑(-2 * Real.pi * inner ℝ v k) * Complex.I) • ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) v : ℝ) : ℂ) * e (v * c))
      = e (-(k * v)) * ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) v : ℝ) : ℂ) * e (c * v)) := by
        rw [Real.inner_apply, smul_eq_mul, e1]
        congr 1
        rw [mul_comm v c]
    _ = (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) v : ℝ) : ℂ) * (e (-(k * v)) * e (c * v)) := by ring
    _ = (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) v : ℝ) : ℂ) * e ((c - k) * v) := by
        rw [← e_add_xv3a]
        congr 1
        congr 1
        ring

/-- Poisson summation reduces the exponential sum to the sum of transforms. -/
private lemma fs_tsum_eq_xv3a {δ : ℝ} (hδ : 0 < δ) {M : ℤ} {N : ℕ} (hN : 1 ≤ N) (t : ℝ)
    (hsummable : Summable (fun k : ℤ =>
      FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) ((k : ℤ) : ℝ))) :
    (∑' n : ℤ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * t))
    = ∑' k : ℤ, FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) ((k : ℤ) : ℝ) := by
  have hfr : ∀ n : ℤ,
      ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ) : ℝ) : ℂ) * e ((n : ℝ) * t))
      = ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ) : ℝ) : ℂ) * e ((n : ℝ) * (t - round t))) := by
    intro n
    have key : ((n : ℝ)) * t = ((n : ℝ)) * ((round t : ℤ) : ℝ) + ((n : ℝ)) * (t - round t) := by
      have hr : t = ((round t : ℤ) : ℝ) + (t - round t) := by ring
      conv_lhs => rw [hr]
      ring
    rw [key, e_add_xv3a]
    have key2 : ((n : ℝ)) * ((round t : ℤ) : ℝ) = ((n * round t : ℤ) : ℝ) := by
      rw [Int.cast_mul]
    rw [key2, e_int_xv3a, one_mul]
  have hsum : (∑' n : ℤ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * t))
      = ∑' n : ℤ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * (t - round t)) :=
    tsum_congr hfr
  have hcontG : Continuous
      (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) :=
    (Complex.continuous_ofReal.comp (continuous_sfun_xv3a hδ)).mul
      (by unfold e; fun_prop : Continuous fun x : ℝ => e (x * (t - round t)))
  have hdecayG : Asymptotics.IsBigO (Filter.cocompact ℝ) (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (fun x : ℝ => |x| ^ (-2 : ℝ)) :=
    sfun_decay_phase_xv3a (M := M) (N := N) hδ hN (t - round t)
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcontG one_lt_two hdecayG hsummable 0
  have h0 : ∀ n : ℤ, (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) ((0 : ℝ) + (n : ℝ))
      = ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * (t - round t)) := by
    intro n
    rw [zero_add]
  rw [tsum_congr h0] at hpois
  simp only [AddCircle.coe_zero, fourier_eval_zero, mul_one] at hpois
  rw [hsum]
  exact hpois
/-- The `e (ξ ·)`-transform of the Selberg `S` weight vanishes at frequencies `|ξ| ≥ δ`. -/
private lemma t_transform_zero_xv3a {δ : ℝ} (hδ : 0 < δ) {M : ℤ} {N : ℕ} (hN : 1 ≤ N)
    {ξ : ℝ} (hξ : δ ≤ |ξ|) :
    (∫ x : ℝ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x))) = 0 := by
  have hNM : (((M + N : ℤ) : ℝ) - ((M + 1 : ℤ) : ℝ)) = (N : ℝ) - 1 := by push_cast; ring
  have hMN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hab : ((M + 1 : ℤ) : ℝ) ≤ ((M + N : ℤ) : ℝ) := by linarith [hMN, hNM]
  have hξ0 : ξ ≠ 0 := by
    have h1 : (0 : ℝ) < |ξ| := lt_of_lt_of_le hδ hξ
    exact abs_ne_zero.mp (ne_of_gt h1)
  have hξδ : 1 ≤ |ξ / δ| := by
    rw [abs_div, abs_of_pos hδ]
    exact (one_le_div hδ).mpr hξ
  have hξδ' : 1 ≤ |(-ξ) / δ| := by
    rw [abs_div, abs_of_pos hδ, abs_neg]
    exact (one_le_div hδ).mpr hξ
  have hsplit : ∀ x : ℝ,
      ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x))
      = (((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ)) * e (ξ * x))
        + (((((1 / 2) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) : ℝ) : ℂ)) * e (ξ * x)) := by
    intro x
    have h := sfun_split_xv3a hδ M N x
    rw [h]
    push_cast
    ring
  have hfun : (fun x : ℝ => ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x)))
      =ᵐ[volume] (fun x : ℝ =>
          (((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ)) * e (ξ * x))
          + (((((1 / 2) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) : ℝ) : ℂ)) * e (ξ * x))) :=
    Filter.Eventually.of_forall hsplit
  rw [MeasureTheory.integral_congr_ae hfun]
  have hcontS : Continuous (fun x : ℝ => ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x))) :=
    (Complex.continuous_ofReal.comp (continuous_sfun_xv3a hδ)).mul
      (by unfold e; fun_prop : Continuous fun x : ℝ => e (ξ * x))
  have hSint0 : Integrable (fun x : ℝ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x) volume := integrable_sfun_xv3a hδ hN
  have hSint : Integrable (fun x : ℝ => ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x))) volume := by
    refine Integrable.mono' hSint0.norm hcontS.aestronglyMeasurable ?_
    filter_upwards with x
    have hnorm : ‖((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ))‖ = ‖(fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x‖ := by norm_cast
    rw [norm_mul, norm_e_xv3a, mul_one, hnorm]
  have hHfun_zero : ∀ x : ℝ, x ∉ Set.Icc ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ) →
      ((1 / 2 : ℝ) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x))) = 0 := by
    intro x hx
    rw [Set.mem_Icc] at hx
    have hcases : x < ((M + 1 : ℤ) : ℝ) ∨ ((M + N : ℤ) : ℝ) < x := by
      by_cases h1 : x < ((M + 1 : ℤ) : ℝ)
      · exact Or.inl h1
      · right
        by_contra h2
        rw [not_lt] at h2
        exact hx ⟨le_of_not_gt h1, h2⟩
    rcases hcases with hx | hx
    · have h1 : Real.sign (x - ((M + 1 : ℤ) : ℝ)) = -1 := Real.sign_of_neg (sub_neg.mpr hx)
      have h2 : Real.sign (((M + N : ℤ) : ℝ) - x) = 1 := Real.sign_of_pos (by linarith [hab])
      rw [h1, h2]
      norm_num
    · have h1 : Real.sign (x - ((M + 1 : ℤ) : ℝ)) = 1 := Real.sign_of_pos (by linarith [hab])
      have h2 : Real.sign (((M + N : ℤ) : ℝ) - x) = -1 := Real.sign_of_neg (sub_neg.mpr hx)
      rw [h1, h2]
      norm_num
  have hmem : ∀ᵐ x ∂volume, x ≠ ((M + 1 : ℤ) : ℝ) ∧ x ≠ ((M + N : ℤ) : ℝ) := by
    filter_upwards [Measure.ae_ne volume ((M + 1 : ℤ) : ℝ), Measure.ae_ne volume ((M + N : ℤ) : ℝ)] with x hxA hxB
    exact ⟨hxA, hxB⟩
  have hH_ae : (fun x : ℝ => ((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ) * e (ξ * x)))
      =ᵐ[volume] Set.indicator (Set.Ioo ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ)) (fun x => e (ξ * x)) := by
    filter_upwards [hmem] with x hx
    by_cases hIoo : x ∈ Set.Ioo ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ)
    · rw [Set.indicator_of_mem hIoo]
      have h1 : Real.sign (x - ((M + 1 : ℤ) : ℝ)) = 1 := Real.sign_of_pos (sub_pos.mpr hIoo.1)
      have h2 : Real.sign (((M + N : ℤ) : ℝ) - x) = 1 := Real.sign_of_pos (sub_pos.mpr hIoo.2)
      rw [h1, h2, show ((1 / 2 : ℝ) * (1 + 1)) = 1 from by norm_num, Complex.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hIoo]
      have hIcc : x ∉ Set.Icc ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ) := by
        intro hIcc
        apply hIoo
        obtain ⟨hxA, hxB⟩ := hx
        rw [Set.mem_Icc] at hIcc
        rw [Set.mem_Ioo]
        exact ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hxA), lt_of_le_of_ne hIcc.2 hxB⟩
      rw [hHfun_zero x hIcc, Complex.ofReal_zero, zero_mul]
  have hind_int : Integrable (Set.indicator (Set.Ioo ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ)) (fun x => e (ξ * x))) volume := by
    rw [integrable_indicator_iff measurableSet_Ioo]
    have hbase : IntegrableOn (fun x : ℝ => e (ξ * x)) (Set.Icc ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ)) volume :=
      (by unfold e; fun_prop : Continuous fun x : ℝ => e (ξ * x)).integrableOn_Icc
    exact IntegrableOn.mono_set hbase Set.Ioo_subset_Icc_self
  have hH_int : Integrable (fun x : ℝ => ((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ) * e (ξ * x))) volume :=
    hind_int.congr hH_ae.symm
  have hH_eq : (∫ x : ℝ, ((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ) * e (ξ * x)))
      = (e (ξ * ((M + N : ℤ) : ℝ)) - e (ξ * ((M + 1 : ℤ) : ℝ))) / (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
    rw [MeasureTheory.integral_congr_ae hH_ae,
      integral_indicator₀ measurableSet_Ioo.nullMeasurableSet]
    have hIoo : (∫ x in Set.Ioo ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ), e (ξ * x)) = ∫ x in Set.Ioc ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ), e (ξ * x) :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hIoo, ← intervalIntegral.integral_of_le hab]
    exact sfun_indicator_integral_xv3a hξ0 ((M + 1 : ℤ) : ℝ) ((M + N : ℤ) : ℝ)
  have hP_eq : (fun x : ℝ => (((((1 / 2) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) : ℝ) : ℂ)) * e (ξ * x)))
      = (fun x : ℝ => ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (ξ * x))
          - ((((1 / 2) * (Real.sign (x - ((M + 1 : ℤ) : ℝ)) + Real.sign (((M + N : ℤ) : ℝ) - x)) : ℝ) : ℂ) * e (ξ * x))) := by
    funext x
    have h := sfun_split_xv3a hδ M N x
    rw [h]
    push_cast
    ring
  have hP_int : Integrable (fun x : ℝ => (((((1 / 2) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) : ℝ) : ℂ)) * e (ξ * x))) volume := by
    rw [hP_eq]
    exact hSint.sub hH_int
  have hP_ae : (fun x : ℝ => (((((1 / 2) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ)))) : ℝ) - Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))
            + ((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) : ℝ) - Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) : ℝ) : ℂ)) * e (ξ * x)))
      =ᵐ[volume] (fun x : ℝ =>
          ((1 / 2 : ℂ) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ)))))) * e (ξ * x))
          + (1 / 2 : ℂ) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e (ξ * x)))) :=
    Filter.Eventually.of_forall fun x => by
      push_cast
      ring
  -- The two A-substitutions (shared by the integrability and the evaluation)
  have hG1 : Integrable (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((ξ / δ) * u)) volume := integrable_a_xv3a (ξ / δ)
  have hG1c : Integrable (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * x) : ℂ) - ↑(Real.sign (δ * x))) * e ((ξ / δ) * (δ * x))) volume :=
    hG1.comp_mul_left' hδ.ne'
  have heq : (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))) * e ((ξ / δ) * (δ * (x - ((M + 1 : ℤ) : ℝ))))) = (fun t : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (t + -((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (t + -((M + 1 : ℤ) : ℝ))))) * e ((ξ / δ) * (δ * (t + -((M + 1 : ℤ) : ℝ))))) := by
    funext t
    have h1 : δ * (t - ((M + 1 : ℤ) : ℝ)) = δ * (t + -((M + 1 : ℤ) : ℝ)) := by ring
    rw [h1]
  have hG1sub : Integrable (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ))))) * e ((ξ / δ) * (δ * (x - ((M + 1 : ℤ) : ℝ))))) volume := by
    rw [heq]
    exact hG1c.comp_add_right (-((M + 1 : ℤ) : ℝ))
  have hG2 : Integrable (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((-ξ / δ) * u)) volume := integrable_a_xv3a (-ξ / δ)
  have hG2c : Integrable (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * x) : ℂ) - ↑(Real.sign (δ * x))) * e ((-ξ / δ) * (δ * x))) volume :=
    hG2.comp_mul_left' hδ.ne'
  have hG2refl : (fun y : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (y + ((M + N : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (y + ((M + N : ℤ) : ℝ))))) * e ((-ξ / δ) * (δ * (y + ((M + N : ℤ) : ℝ))))) ∘ Neg.neg
        = (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) * e ((-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x)))) := by
    funext x
    rw [Function.comp_apply, show -x + ((M + N : ℤ) : ℝ) = ((M + N : ℤ) : ℝ) - x from by ring]
  have hG2sub : Integrable (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) * e ((-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x)))) volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (hG2c.comp_add_right ((M + N : ℤ) : ℝ))
    rwa [hG2refl] at h
  have hQ1 : (fun x : ℝ => (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ)))))) * e (ξ * x)))
      = (fun x : ℝ => e (ξ * ((M + 1 : ℤ) : ℝ)) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ)))))) * e ((ξ / δ) * (δ * (x - ((M + 1 : ℤ) : ℝ)))))) := by
    funext x
    have e1 : e (ξ * x) = e (ξ * ((M + 1 : ℤ) : ℝ)) * e (ξ * (x - ((M + 1 : ℤ) : ℝ))) := by
      conv_lhs => rw [show ξ * x = ξ * ((M + 1 : ℤ) : ℝ) + ξ * (x - ((M + 1 : ℤ) : ℝ)) from by ring]
      exact e_add_xv3a _ _
    rw [e1]
    have e2 : ξ * (x - ((M + 1 : ℤ) : ℝ)) = (ξ / δ) * (δ * (x - ((M + 1 : ℤ) : ℝ))) := by
      field_simp [ne_of_gt hδ]
    rw [e2]
    ring
  have hQ2 : (fun x : ℝ => (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e (ξ * x)))
      = (fun x : ℝ => e (ξ * ((M + N : ℤ) : ℝ)) * (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e ((-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x))))) := by
    funext x
    have e1 : e (ξ * x) = e (ξ * ((M + N : ℤ) : ℝ)) * e (-(ξ * (((M + N : ℤ) : ℝ) - x))) := by
      conv_lhs => rw [show ξ * x = ξ * ((M + N : ℤ) : ℝ) + (-(ξ * (((M + N : ℤ) : ℝ) - x))) from by ring]
      exact e_add_xv3a _ _
    rw [e1]
    have e2 : -(ξ * (((M + N : ℤ) : ℝ) - x)) = (-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x)) := by
      field_simp [ne_of_gt hδ]
    rw [e2]
    ring
  have hQ1_int : Integrable (fun x : ℝ => (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ)))))) * e (ξ * x))) volume := by
    rw [hQ1]
    exact hG1sub.const_mul _
  have hQ2_int : Integrable (fun x : ℝ => (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e (ξ * x))) volume := by
    rw [hQ2]
    exact hG2sub.const_mul _
  have hpi' : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hδ)
  have hξ' : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hI1 : (∫ x : ℝ, (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (x - ((M + 1 : ℤ) : ℝ)))))) * e (ξ * x)))
      = e (ξ * ((M + 1 : ℤ) : ℝ)) * (-Complex.I * ((1 / (Real.pi * ((ξ : ℂ)))) : ℂ)) := by
    have htr : (∫ t : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (t + -((M + 1 : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (t + -((M + 1 : ℤ) : ℝ))))) * e ((ξ / δ) * (δ * (t + -((M + 1 : ℤ) : ℝ)))))
        = ∫ z : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((ξ / δ) * (δ * z)) :=
      integral_add_right_eq_self (fun z : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((ξ / δ) * (δ * z))) (-((M + 1 : ℤ) : ℝ))
    have hscale2 : (∫ z : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((ξ / δ) * (δ * z)))
        = |δ⁻¹| • ∫ u : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((ξ / δ) * u) :=
      MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((ξ / δ) * u)) δ
    rw [hQ1, MeasureTheory.integral_const_mul, heq, htr, hscale2,
      show |δ⁻¹| = 1 / δ from by rw [abs_of_pos (inv_pos.mpr hδ), inv_eq_one_div],
      a_full_integral_eq_xv3a hξδ]
    have h2 : (1 / δ : ℝ) • (-Complex.I * ((1 / (Real.pi * (ξ / δ)) : ℝ) : ℂ))
        = -Complex.I * ((1 / (Real.pi * ((ξ : ℂ)))) : ℂ) := by
      have h3 : (1 / δ : ℝ) • (-Complex.I * ((1 / (Real.pi * (ξ / δ)) : ℝ) : ℂ))
          = ((1 / δ : ℝ) : ℂ) * (-Complex.I * ((1 / (Real.pi * (ξ / δ)) : ℝ) : ℂ)) := by simp
      rw [h3]
      push_cast
      field_simp [hδ', hpi', hξ', Complex.I_ne_zero]
    rw [h2]
  have hI2 : (∫ x : ℝ, (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e (ξ * x)))
      = e (ξ * ((M + N : ℤ) : ℝ)) * (Complex.I * ((1 / (Real.pi * ((ξ : ℂ)))) : ℂ)) := by
    have hrefl : (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x)))) * e ((-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x))))
        =ᵐ[volume] (fun x : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (-x + ((M + N : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (-x + ((M + N : ℤ) : ℝ))))) * e ((-ξ / δ) * (δ * (-x + ((M + N : ℤ) : ℝ))))) := by
      filter_upwards with x
      have h1 : -x + ((M + N : ℤ) : ℝ) = ((M + N : ℤ) : ℝ) - x := by ring
      rw [h1]
    have h2 : (∫ x : ℝ, (((((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x)) : ℂ) - ↑(Real.sign (δ * (((M + N : ℤ) : ℝ) - x))))) * e ((-ξ / δ) * (δ * (((M + N : ℤ) : ℝ) - x)))))
        = ∫ y : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (y + ((M + N : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (y + ((M + N : ℤ) : ℝ))))) * e ((-ξ / δ) * (δ * (y + ((M + N : ℤ) : ℝ)))) := by
      rw [integral_congr_ae hrefl]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp measurableEmbedding_neg
        (fun y : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (y + ((M + N : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (y + ((M + N : ℤ) : ℝ))))) * e ((-ξ / δ) * (δ * (y + ((M + N : ℤ) : ℝ)))))
    rw [hQ2, MeasureTheory.integral_const_mul, h2]
    have htr : (∫ y : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (y + ((M + N : ℤ) : ℝ))) : ℂ) - ↑(Real.sign (δ * (y + ((M + N : ℤ) : ℝ))))) * e ((-ξ / δ) * (δ * (y + ((M + N : ℤ) : ℝ)))))
        = ∫ z : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((-ξ / δ) * (δ * z)) :=
      integral_add_right_eq_self (fun z : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((-ξ / δ) * (δ * z))) ((M + N : ℤ) : ℝ)
    have hscale2 : (∫ z : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * z) : ℂ) - ↑(Real.sign (δ * z))) * e ((-ξ / δ) * (δ * z)))
        = |δ⁻¹| • ∫ u : ℝ, (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((-ξ / δ) * u) :=
      MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => (((fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) u : ℂ) - ↑(Real.sign u)) * e ((-ξ / δ) * u)) δ
    rw [htr, hscale2,
      show |δ⁻¹| = 1 / δ from by rw [abs_of_pos (inv_pos.mpr hδ), inv_eq_one_div],
      a_full_integral_eq_xv3a hξδ']
    have h2 : (1 / δ : ℝ) • (-Complex.I * ((1 / (Real.pi * (-ξ / δ)) : ℝ) : ℂ))
        = Complex.I * ((1 / (Real.pi * ((ξ : ℂ)))) : ℂ) := by
      have h3 : (1 / δ : ℝ) • (-Complex.I * ((1 / (Real.pi * (-ξ / δ)) : ℝ) : ℂ))
          = ((1 / δ : ℝ) : ℂ) * (-Complex.I * ((1 / (Real.pi * (-ξ / δ)) : ℝ) : ℂ)) := by simp
      rw [h3]
      push_cast
      field_simp [hδ', hpi', hξ', Complex.I_ne_zero]
    rw [h2]
  rw [MeasureTheory.integral_add hH_int hP_int, hH_eq,
    MeasureTheory.integral_congr_ae hP_ae,
    MeasureTheory.integral_add (hQ1_int.const_mul (1 / 2 : ℂ)) (hQ2_int.const_mul (1 / 2 : ℂ)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hI1, hI2]
  rw [div_eq_mul_inv,
    show (2 * (Real.pi : ℂ) * Complex.I * ((ξ : ℂ))) = (2 * Complex.I) * ((Real.pi : ℂ) * ((ξ : ℂ))) from by ring,
    mul_inv, mul_inv, Complex.inv_I]
  ring

/-- LEAF: Selberg extremal weight. There is a nonnegative summable real weight on
the integers, at least one on every integer in the interval M < n <= M + N,
whose periodized Fourier series equals N - 1 + 1/delta at integer frequencies
and vanishes at every real frequency at distance at least delta from the
integers. -/
theorem selberg_weight252 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (M : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ w : ℤ → ℝ,
      (∀ n : ℤ, 0 ≤ w n) ∧
      (∀ n ∈ Ioc M (M + N), 1 ≤ w n) ∧
      Summable w ∧
      (∀ t : ℝ, |t - round t| = 0 →
        (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * t)) =
          (((N : ℝ) - 1 + 1 / δ : ℝ) : ℂ)) ∧
      (∀ t : ℝ, δ ≤ |t - round t| →
        (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * t)) = 0) := by
  refine ⟨fun n : ℤ => (fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact sfun_nonneg_xv3a hδ hN _
  · intro n hn
    rw [Finset.mem_Ioc] at hn
    refine sfun_ge_one_xv3a hδ ?_ ?_
    · exact_mod_cast (by omega : (M + 1 : ℤ) ≤ n)
    · exact_mod_cast hn.2
  · exact summable_sfun_xv3a hδ hN
  · intro t ht
    show (∑' n : ℤ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * t))
      = (((N : ℝ) - 1 + 1 / δ : ℝ) : ℂ)
    have hzero : ∀ k : ℤ, k ≠ 0 → FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ)) = 0 := by
      intro k hk
      rw [fs_fourier_xv3a hδ hN (t - round t) (((k : ℤ) : ℝ))]
      have hk' : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
      have hk1 : (1 : ℝ) ≤ |((k : ℤ) : ℝ)| := by
        have h2 : ((|k| : ℤ) : ℝ) = |((k : ℤ) : ℝ)| := by rw [Int.cast_abs]
        rw [← h2]
        exact_mod_cast hk'
      have hs : t - round t = 0 := abs_eq_zero.mp ht
      exact t_transform_zero_xv3a hδ hN (by
        rw [hs, zero_sub, abs_neg]
        exact le_trans hδ1 hk1)
    have hsummable : Summable (fun k : ℤ => FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ))) := by
      refine summable_of_ne_finset_zero (s := {0}) (fun k hk => ?_)
      have hk' : k ≠ 0 := by simpa using hk
      exact hzero k hk'
    rw [fs_tsum_eq_xv3a hδ hN t hsummable, tsum_eq_single 0 (fun k hk => hzero k hk),
      fs_fourier_xv3a hδ hN (t - round t) (((0 : ℤ) : ℝ))]
    have hs : t - round t = 0 := abs_eq_zero.mp ht
    simp only [hs, Int.cast_zero, sub_zero, zero_mul, e_zero_xv3a, mul_one]
    have hcast := Complex.ofRealCLM.integral_comp_comm (integrable_sfun_xv3a (M := M) (N := N) hδ hN)
    rw [integral_sfun_xv3a hδ hN] at hcast
    simpa only [Complex.ofRealCLM_apply] using hcast
  · intro t ht
    show (∑' n : ℤ, ((((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) ((n : ℤ) : ℝ)) : ℝ) : ℂ) * e ((n : ℝ) * t))
      = 0
    have hhalf : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have hδ2 : δ ≤ 1 / 2 := ht.trans hhalf
    have hall : ∀ k : ℤ, FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ)) = 0 := by
      intro k
      rw [fs_fourier_xv3a hδ hN (t - round t) (((k : ℤ) : ℝ))]
      apply t_transform_zero_xv3a hδ hN
      rcases eq_or_ne k 0 with h | h
      · rw [h, Int.cast_zero, sub_zero]
        exact ht
      · have hk' : (1 : ℤ) ≤ |k| := Int.one_le_abs h
        have hk1 : (1 : ℝ) ≤ |((k : ℤ) : ℝ)| := by
          have h2 : ((|k| : ℤ) : ℝ) = |((k : ℤ) : ℝ)| := by rw [Int.cast_abs]
          rw [← h2]
          exact_mod_cast hk'
        have key : |((k : ℤ) : ℝ)| - |t - round t| ≤ |(t - round t) - ((k : ℤ) : ℝ)| := by
          have key := abs_sub_abs_le_abs_sub ((k : ℤ) : ℝ) (t - round t)
          rwa [abs_sub_comm ((k : ℤ) : ℝ) (t - round t)] at key
        linarith [key, hk1, hhalf, hδ2]
    have hsummable : Summable (fun k : ℤ => FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ))) := by
      rw [show (fun k : ℤ => FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ))) = fun _ => (0 : ℂ) from funext hall]
      exact summable_zero
    rw [fs_tsum_eq_xv3a hδ hN t hsummable,
      show (fun k : ℤ => FourierTransform.fourier (fun x : ℝ => (((fun x : ℝ => (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (x - ((M + 1 : ℤ) : ℝ))) + (1 / 2) * (fun x : ℝ => @dite ℝ (∃ m : ℤ, ((m : ℝ) = x)) (Classical.propDecidable _) (fun hx => @ite ℝ (x = 0) (Classical.propDecidable _) 1 ((Int.sign (Classical.choose hx) : ℤ) : ℝ)) (fun _ => 1 + 2 * (Real.sin (Real.pi * x) / Real.pi) ^ 2 * (1 / x - ∑' n : ℕ, (x + (n + 1 : ℕ) : ℝ)⁻¹ ^ 2))) (δ * (((M + N : ℤ) : ℝ) - x))) x : ℝ) : ℂ) * e (x * (t - round t))) (((k : ℤ) : ℝ))) = fun _ => (0 : ℂ) from funext hall]
    simp

/-- The split theorem: the sharp additive large sieve assembled from the four
leaves with no remaining sorry. -/
theorem sharp_additive_large_sieve252_split (s : Finset ℕ) (θ : ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hs : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' →
      δ ≤ |θ r - θ r' - round (θ r - θ r')|)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M+N), a n * e ((n:ℝ)*θ r)‖^2 ≤
      ((N:ℝ)-1+1/δ) * ∑ n ∈ Ioc M (M+N), ‖a n‖^2 := by
  classical
  have hC0 : (0 : ℝ) ≤ (N : ℝ) - 1 + 1 / δ := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hinv : (0 : ℝ) ≤ 1 / δ := by positivity
    linarith
  refine sharp_of_dual252 s θ M N ((N : ℝ) - 1 + 1 / δ) hC0 ?_ a
  intro b
  set C : ℝ := (N : ℝ) - 1 + 1 / δ with hCdef
  set I : Finset ℤ := Ioc M (M + N) with hIdef
  obtain ⟨w, hw0, hw1, hwsum, hwint, hwoff⟩ := selberg_weight252 δ hδ hδ1 M N hN
  set U : ℤ → ℂ := fun n => ∑ r ∈ s, b r * e ((n : ℝ) * θ r) with hUdef
  set A : ℝ := ∑ r ∈ s, ‖b r‖ ^ 2 with hAdef
  set B : ℝ := (∑ r ∈ s, ‖b r‖) ^ 2 with hBdef
  have hU_bound : ∀ n : ℤ, ‖U n‖ ^ 2 ≤ B := by
    intro n
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_exp_le252 s θ b n) 2
  have hgsum : Summable (fun n : ℤ => w n * ‖U n‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (sq_nonneg _))
      (fun n => ?_) (hwsum.mul_right B)
    exact mul_le_mul_of_nonneg_left (hU_bound n) (hw0 n)
  have hstep1 : ∑ n ∈ I, ‖U n‖ ^ 2 ≤ ∑ n ∈ I, w n * ‖U n‖ ^ 2 := by
    refine sum_le_sum (fun n hn => ?_)
    simpa using mul_le_mul_of_nonneg_right (hw1 n hn) (sq_nonneg (‖U n‖))
  have hstep2 : ∑ n ∈ I, w n * ‖U n‖ ^ 2 ≤ ∑' n : ℤ, w n * ‖U n‖ ^ 2 := by
    refine Summable.sum_le_tsum I (fun n _ => mul_nonneg (hw0 n) (sq_nonneg _)) hgsum
  set T : ℝ := ∑' n : ℤ, w n * ‖U n‖ ^ 2 with hTdef
  -- pointwise complex identity with the weight
  have hVw : ∀ n : ℤ,
      ((w n * ‖U n‖ ^ 2 : ℝ) : ℂ) =
        ((w n : ℝ) : ℂ) *
          (∑ r ∈ s, ∑ r' ∈ s,
            b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := by
    intro n
    rw [← energy_expansion252 s θ b n]
    push_cast
    ring
  have hTcomplex : ((T : ℝ) : ℂ) =
      ∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := by
    rw [hTdef, Complex.ofReal_tsum]
    exact tsum_congr (fun n => hVw n)
  have hinner : ∀ r ∈ s, ∀ r' ∈ s,
      (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) =
        if r = r' then (C : ℂ) else 0 := by
    intro r hr r' hr'
    by_cases hrr : r = r'
    · subst hrr
      rw [if_pos rfl]
      have hzero : |(0 : ℝ) - round (0 : ℝ)| = (0 : ℝ) := by
        rw [round_zero]; norm_num
      have h := hwint 0 hzero
      simpa [hCdef, LeanLab.HelfgottArcs.e] using h
    · rw [if_neg hrr]
      have hsep := hs r hr r' hr' hrr
      exact hwoff (θ r - θ r') hsep
  have hcollapse : (∑' n : ℤ, ((w n : ℝ) : ℂ) *
        (∑ r ∈ s, ∑ r' ∈ s,
          b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r')))) =
      (C : ℂ) * (A : ℂ) := by
    rw [weight_interchange252 w hwsum s θ b]
    have hstep : ∀ r ∈ s,
        ∑ r' ∈ s, b r * (starRingEnd ℂ) (b r') *
          (∑' n : ℤ, ((w n : ℝ) : ℂ) * e ((n : ℝ) * (θ r - θ r'))) =
        b r * (starRingEnd ℂ) (b r) * (C : ℂ) := by
      intro r hr
      rw [Finset.sum_eq_single r]
      · rw [hinner r hr r hr, if_pos rfl]
      · intro r' hr' hne
        rw [hinner r hr r' hr', if_neg (fun h : r = r' => hne h.symm), mul_zero]
      · intro hnot
        exact (hnot hr).elim
    rw [sum_congr rfl hstep]
    rw [hAdef, Complex.ofReal_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro r hr
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
    ring
  have hTA : T = C * A := by
    apply Complex.ofReal_injective
    calc ((T : ℝ) : ℂ)
        = ∑' n : ℤ, ((w n : ℝ) : ℂ) *
            (∑ r ∈ s, ∑ r' ∈ s,
              b r * (starRingEnd ℂ) (b r') * e ((n : ℝ) * (θ r - θ r'))) := hTcomplex
      _ = (C : ℂ) * (A : ℂ) := hcollapse
      _ = ((C * A : ℝ) : ℂ) := by push_cast; ring
  calc ∑ n ∈ I, ‖U n‖ ^ 2
      ≤ ∑ n ∈ I, w n * ‖U n‖ ^ 2 := hstep1
    _ ≤ T := hstep2
    _ = C * A := hTA



end
end LeanLab.HelfgottArcs.Decomp119
