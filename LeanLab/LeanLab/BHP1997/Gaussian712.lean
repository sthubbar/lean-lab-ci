/-
P0069 page 44, proof of Lemma 29. CODEX task712.
Existing sealed Gaussian declarations moved to a module without the sieve imports.
The proof adapts the completed S72 Fubini argument to its stated Gaussian scale.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S64LowExcCharNP
open Complex MeasureTheory

/-- LEAF: page 44, proof of Lemma 29, the variant of [8] Lemma 2, expansion of the square,
class MEDIUM. P0069 Baker Harman Pintz 1997, "By a variant of [8], Lemma 2", Gallagher's
first step: with `w(u) = exp(-u^2/4)` and `F(u) = ∫_{-T}^{T} h(t) e^(itu) dt`,
`∫_ℝ w(u) |F(u)|^2 du = ∫∫ h(t) conj h(s) ŵ(t - s) dt ds` with
`ŵ(x) = ∫_ℝ w(u) e^(ixu) du = 2 √π exp(-x^2)`, by Fubini and the Gaussian integral.
CITED [8] Lemma 2, Gallagher 1970. -/
theorem leaf_gaussian_expansion (T : ℝ) (hT : 0 ≤ T) (h : ℝ → ℂ) (hh : Continuous h) :
    (((∫ u : ℝ, Real.exp (-(1 / 4) * u ^ 2) *
        ‖∫ t in (-T)..T, h t * cexp ((u : ℂ) * ((t : ℂ) * I))‖ ^ 2 : ℝ)) : ℂ) =
      ∫ t in (-T)..T, ∫ s in (-T)..T,
        h t * (starRingEnd ℂ) (h s) *
          (((2 * Real.sqrt Real.pi * Real.exp (-(t - s) ^ 2) : ℝ)) : ℂ) := by
  have hfourier (v : ℝ) :
      ∫ u : ℝ, ((Real.exp (-(1 / 4) * u ^ 2) : ℝ) : ℂ) *
          cexp ((u : ℂ) * (v : ℂ) * I) =
        ((2 * Real.sqrt Real.pi * Real.exp (-v ^ 2) : ℝ) : ℂ) := by
    have hpi : ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) =
        ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / (1 / 4 : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    calc
      _ = ∫ u : ℝ, cexp (I * (v : ℂ) * (u : ℂ)) *
          cexp (-(1 / 4 : ℂ) * (u : ℂ) ^ 2) := by
        congr 1
        funext u
        rw [Complex.ofReal_exp, mul_comm]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      _ = ((Real.pi : ℂ) / (1 / 4 : ℂ)) ^ (1 / 2 : ℂ) *
          cexp (-(v : ℂ) ^ 2 / (4 * (1 / 4 : ℂ))) :=
        fourierIntegral_gaussian (by norm_num : 0 < (1 / 4 : ℂ).re) (v : ℂ)
      _ = _ := by
        rw [hpi, show -(v : ℂ) ^ 2 / (4 * (1 / 4 : ℂ)) = ((-v ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hle : -T ≤ T := by linarith
  set w : ℝ → ℝ := fun u => Real.exp (-(1 / 4) * u ^ 2) with hw
  have hwc : Continuous w := by simp only [hw]; fun_prop
  have hwi : Integrable w := integrable_exp_neg_mul_sq (by norm_num)
  set F : ℝ → ℂ := fun u => ∫ t in (-T)..T, h t * cexp ((u : ℂ) * (t : ℂ) * I) with hF
  set E : ℝ → ℝ → ℝ → ℂ := fun u t s =>
    h t * (starRingEnd ℂ) (h s) * cexp ((u : ℂ) * ((t : ℂ) - (s : ℂ)) * I) with hE
  -- pointwise expansion of |F u|^2
  have hpt : ∀ u, ((w u * ‖F u‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in (-T)..T, ∫ s in (-T)..T, (w u : ℂ) * E u t s := by
    intro u
    have hc : ∀ x : ℝ, (starRingEnd ℂ) (cexp ((u : ℂ) * (x : ℂ) * I)) =
        cexp ((u : ℂ) * (x : ℂ) * (-I)) := by
      intro x; rw [← Complex.exp_conj]; congr 1; simp [map_mul, Complex.conj_ofReal]
    have hconj : (starRingEnd ℂ) (F u) =
        ∫ s in (-T)..T, (starRingEnd ℂ) (h s) * cexp ((u : ℂ) * (s : ℂ) * (-I)) := by
      simp only [hF, intervalIntegral.integral_of_le hle]
      rw [← integral_conj]
      congr 1; ext s; rw [map_mul, hc]
    have hsq : ((‖F u‖ ^ 2 : ℝ) : ℂ) = F u * (starRingEnd ℂ) (F u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hsq, hconj]
    set C := ∫ s in (-T)..T, (starRingEnd ℂ) (h s) * cexp ((u : ℂ) * (s : ℂ) * (-I))
    have h1 : F u * C = ∫ t in (-T)..T, h t * cexp ((u : ℂ) * (t : ℂ) * I) * C := by
      simp only [hF]; rw [intervalIntegral.integral_mul_const]
    rw [h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [C]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hE]
    rw [show (u : ℂ) * ((t : ℂ) - (s : ℂ)) * I = (u : ℂ) * (t : ℂ) * I + (u : ℂ) * (s : ℂ) * (-I)
      by ring, Complex.exp_add]
    ring
  have hgc : Continuous fun t => ‖h t‖ := hh.norm
  have hIoc : ∀ f : ℝ → ℝ, Continuous f → Integrable f (volume.restrict (Set.uIoc (-T) T)) := by
    intro f hf
    rw [Set.uIoc_of_le hle]
    exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  set Cg := ∫ s in (-T)..T, ‖h s‖ with hCg
  have hEn : ∀ u t s, ‖(w u : ℂ) * E u t s‖ = ‖h t‖ * ‖h s‖ * w u := by
    intro u t s
    have e : (u : ℂ) * ((t : ℂ) - (s : ℂ)) * I = ((u * (t - s) : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [hE, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, e,
      Complex.norm_exp_ofReal_mul_I, hw, abs_of_pos (Real.exp_pos _)]
    ring
  -- first swap, u against t
  set Φ : ℝ → ℝ → ℂ := fun t u => ∫ s in (-T)..T, (w u : ℂ) * E u t s with hΦ
  have hΦc : Continuous (Function.uncurry Φ) := by
    show Continuous fun p : ℝ × ℝ => ∫ s in (-T)..T, (w p.2 : ℂ) * E p.2 p.1 s
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    simp only [hE, hw]; fun_prop
  have hΦb : ∀ t u, ‖Φ t u‖ ≤ (‖h t‖ * Cg) * w u := by
    intro t u
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans (le_of_eq ?_)
    simp_rw [hEn]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  have hΦi : Integrable (Function.uncurry Φ)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
    refine ((hIoc (fun t => ‖h t‖ * Cg) (hgc.mul continuous_const)).mul_prod hwi).mono'
      hΦc.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    exact hΦb p.1 p.2
  -- second swap, u against s, for fixed t
  have hΨi : ∀ t, Integrable (Function.uncurry fun s u => (w u : ℂ) * E u t s)
      ((volume.restrict (Set.uIoc (-T) T)).prod volume) := by
    intro t
    refine ((hIoc (fun s => ‖h t‖ * ‖h s‖) (continuous_const.mul hgc)).mul_prod hwi).mono'
      ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (by simp only [hE, hw]; fun_prop :
        Continuous fun p : ℝ × ℝ => (w p.2 : ℂ) * E p.2 t p.1).aestronglyMeasurable
    · exact le_of_eq (hEn p.2 t p.1)
  -- the Gaussian Fourier transform
  have hinner : ∀ t s, ∫ u, (w u : ℂ) * E u t s = h t * (starRingEnd ℂ) (h s) *
      ((2 * Real.sqrt Real.pi * Real.exp (-(t - s) ^ 2) : ℝ) : ℂ) := by
    intro t s
    calc ∫ u, (w u : ℂ) * E u t s = h t * (starRingEnd ℂ) (h s) *
          ∫ u : ℝ, ((Real.exp (-(1 / 4) * u ^ 2) : ℝ) : ℂ) * cexp ((u : ℂ) * ((t - s : ℝ) : ℂ) * I) := by
          rw [← integral_const_mul]; congr 1; ext u; simp only [hE, hw]; push_cast; ring
      _ = _ := by rw [hfourier]
  have hmain : ((∫ u, w u * ‖F u‖ ^ 2 : ℝ) : ℂ) =
      ∫ t in (-T)..T, ∫ s in (-T)..T, h t * (starRingEnd ℂ) (h s) *
        ((2 * Real.sqrt Real.pi * Real.exp (-(t - s) ^ 2) : ℝ) : ℂ) := by
    have hcast : ∫ u, ((w u * ‖F u‖ ^ 2 : ℝ) : ℂ) = ((∫ u, w u * ‖F u‖ ^ 2 : ℝ) : ℂ) :=
      integral_complex_ofReal
    rw [← hcast]
    simp_rw [hpt]
    rw [← intervalIntegral_integral_swap hΦi]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hΦ]
    rw [← intervalIntegral_integral_swap (hΨi t)]
    exact intervalIntegral.integral_congr fun s _ => hinner t s
  simpa only [w, F, mul_assoc] using hmain

/-- LEAF: page 44, proof of Lemma 29, the variant of [8] Lemma 2, the kernel bound,
class MEDIUM. P0069 Baker Harman Pintz 1997, "By a variant of [8], Lemma 2", Gallagher's
second step: the double integral against the positive kernel `2 √π exp(-(t-s)^2)` is at
most `2π ∫_{-T}^{T} |h|^2`, by `|h(t) h(s)| ≤ (|h(t)|^2 + |h(s)|^2)/2`, symmetry in `t, s`
and `∫_ℝ 2 √π exp(-x^2) dx = 2π`. CITED [8] Lemma 2, Gallagher 1970. -/
theorem leaf_gaussian_kernel_schur (T : ℝ) (hT : 0 ≤ T) (h : ℝ → ℂ) (hh : Continuous h) :
    ‖∫ t in (-T)..T, ∫ s in (-T)..T,
        h t * (starRingEnd ℂ) (h s) *
          (((2 * Real.sqrt Real.pi * Real.exp (-(t - s) ^ 2) : ℝ)) : ℂ)‖ ≤
      2 * Real.pi * ∫ t in (-T)..T, ‖h t‖ ^ 2 := by
  have hle : -T ≤ T := by linarith
  set ps := 2 * Real.sqrt Real.pi with hps
  have hps0 : 0 ≤ ps := by positivity
  set k : ℝ → ℝ → ℝ := fun t s => Real.exp (-(t - s) ^ 2) with hk
  have hkc : Continuous (Function.uncurry k) := by simp only [hk]; fun_prop
  have hgauss : ∫ x : ℝ, Real.exp (-(1 : ℝ) * x ^ 2) = ps / 2 := by
    rw [integral_gaussian, div_one]
    dsimp [ps]
    ring
  have hk_int : ∀ t, ∫ s in (-T)..T, k t s ≤ ps / 2 := by
    intro t
    have hint0 : Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hint : Integrable (fun s => k t s) := by
      refine (hint0.comp_sub_left t).congr (Filter.Eventually.of_forall fun s => ?_)
      simp only [hk]; ring_nf
    rw [intervalIntegral.integral_of_le hle]
    calc _ ≤ ∫ s, k t s := setIntegral_le_integral hint
            (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)
      _ = ∫ x : ℝ, Real.exp (-(1 : ℝ) * x ^ 2) := by
          rw [← integral_sub_left_eq_self (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 2)) volume t]
          congr 1; ext s; simp only [hk]; ring_nf
      _ = ps / 2 := hgauss
  have hksymm : ∀ t s, k t s = k s t := by intro t s; simp only [hk]; ring_nf
  set a : ℝ → ℝ := fun t => ‖h t‖ with ha
  have hac : Continuous a := by simp only [ha]; fun_prop
  set K : ℝ → ℝ → ℂ := fun t s => h t * (starRingEnd ℂ) (h s) *
    ((ps * k t s : ℝ) : ℂ) with hK
  show ‖∫ t in (-T)..T, ∫ s in (-T)..T, K t s‖ ≤ 2 * Real.pi * ∫ t in (-T)..T, a t ^ 2
  have hKc : Continuous (Function.uncurry K) := by
    simp only [hK, hk]; fun_prop
  have hnorm : ∀ t s, ‖K t s‖ = ps * (a t * a s * k t s) := by
    intro t s
    simp only [hK, ha, hk, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hps0, abs_of_pos (Real.exp_pos _), Complex.ofReal_mul]
    ring
  set A : ℝ → ℝ → ℝ := fun t s => ps / 2 * a t ^ 2 * k t s with hA
  set B : ℝ → ℝ → ℝ := fun t s => ps / 2 * a s ^ 2 * k t s with hB
  have hAc : Continuous (Function.uncurry A) := by simp only [hA, hk]; fun_prop
  have hBc : Continuous (Function.uncurry B) := by simp only [hB, hk]; fun_prop
  have hpt : ∀ t s, ‖K t s‖ ≤ A t s + B t s := by
    intro t s
    rw [hnorm]
    have hk0 : 0 ≤ k t s := (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (a t) (a s)) (mul_nonneg hps0 hk0)
    simp only [hA, hB]; nlinarith
  have cpar : ∀ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) →
      Continuous fun t => ∫ s in (-T)..T, F t s := fun F hF =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF _ _
  have hcont_row : ∀ (F : ℝ → ℝ → ℝ), Continuous (Function.uncurry F) → ∀ t,
      Continuous fun s => F t s := fun F hF t => hF.comp (Continuous.prodMk_right t)
  -- first term
  have hAint : ∀ t, ∫ s in (-T)..T, A t s = ps / 2 * a t ^ 2 * ∫ s in (-T)..T, k t s := by
    intro t; simp only [hA]; rw [intervalIntegral.integral_const_mul]
  have hBint : ∀ s, ∫ t in (-T)..T, B t s = ps / 2 * a s ^ 2 * ∫ t in (-T)..T, k s t := by
    intro s; simp only [hB]; rw [intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun t _ => hksymm t s
  have hpp : ps * ps / 4 = Real.pi := by
    dsimp [ps]
    nlinarith [Real.sq_sqrt Real.pi_pos.le]
  have hA_le : ∫ t in (-T)..T, ∫ s in (-T)..T, A t s ≤ Real.pi * ∫ t in (-T)..T, a t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hle ((cpar A hAc).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.pi * a t ^ 2).intervalIntegrable _ _)
      (fun t _ => ?_)
    rw [hAint]
    have h0 : 0 ≤ ps / 2 * a t ^ 2 := by positivity
    calc ps / 2 * a t ^ 2 * ∫ s in (-T)..T, k t s ≤ ps / 2 * a t ^ 2 * (ps / 2) :=
          mul_le_mul_of_nonneg_left (hk_int t) h0
      _ = Real.pi * a t ^ 2 := by rw [← hpp]; ring
  have hswap : ∫ t in (-T)..T, ∫ s in (-T)..T, B t s =
      ∫ s in (-T)..T, ∫ t in (-T)..T, B t s := by
    simp only [intervalIntegral.integral_of_le hle]
    refine MeasureTheory.integral_integral_swap ?_
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hBc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hB_le : ∫ t in (-T)..T, ∫ s in (-T)..T, B t s ≤ Real.pi * ∫ t in (-T)..T, a t ^ 2 := by
    rw [hswap, ← intervalIntegral.integral_const_mul]
    have hBc' : Continuous fun s => ∫ t in (-T)..T, B t s := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      exact hBc.comp continuous_swap
    refine intervalIntegral.integral_mono_on hle (hBc'.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => Real.pi * a t ^ 2).intervalIntegrable _ _)
      (fun s _ => ?_)
    rw [hBint]
    have h0 : 0 ≤ ps / 2 * a s ^ 2 := by positivity
    calc ps / 2 * a s ^ 2 * ∫ t in (-T)..T, k s t ≤ ps / 2 * a s ^ 2 * (ps / 2) :=
          mul_le_mul_of_nonneg_left (hk_int s) h0
      _ = Real.pi * a s ^ 2 := by rw [← hpp]; ring
  have hsplit : ∫ t in (-T)..T, ∫ s in (-T)..T, (A t s + B t s) =
      (∫ t in (-T)..T, ∫ s in (-T)..T, A t s) + ∫ t in (-T)..T, ∫ s in (-T)..T, B t s := by
    rw [← intervalIntegral.integral_add ((cpar A hAc).intervalIntegrable _ _)
      ((cpar B hBc).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    exact intervalIntegral.integral_add ((hcont_row A hAc t).intervalIntegrable _ _)
      ((hcont_row B hBc t).intervalIntegrable _ _)
  have hABc : Continuous (Function.uncurry fun t s => A t s + B t s) := hAc.add hBc
  have hKn : Continuous (Function.uncurry fun t s => ‖K t s‖) := hKc.norm
  calc ‖∫ t in (-T)..T, ∫ s in (-T)..T, K t s‖
      ≤ ∫ t in (-T)..T, ‖∫ s in (-T)..T, K t s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ t in (-T)..T, ∫ s in (-T)..T, (A t s + B t s) := by
        refine intervalIntegral.integral_mono_on hle
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hKc _ _
            ).norm.intervalIntegrable _ _)
          ((cpar _ hABc).intervalIntegrable _ _) (fun t _ => ?_)
        refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
        exact intervalIntegral.integral_mono_on hle
          ((hKc.comp (Continuous.prodMk_right t)).norm.intervalIntegrable _ _)
          ((hcont_row _ hABc t).intervalIntegrable _ _) (fun s _ => hpt t s)
    _ = _ := hsplit
    _ ≤ Real.pi * (∫ t in (-T)..T, a t ^ 2) + Real.pi * ∫ t in (-T)..T, a t ^ 2 :=
        add_le_add hA_le hB_le
    _ = 2 * Real.pi * ∫ t in (-T)..T, a t ^ 2 := by ring

/-- LEAF: page 44, proof of Lemma 29, the variant of [8] Lemma 2 with the Gaussian weight,
class HARD. P0069 Baker Harman Pintz 1997, "By a variant of [8], Lemma 2": with
`w(u) = exp(-u^2/4)`, `∫_ℝ w(u) |∫_{-T}^{T} h(t) e^(itu) dt|^2 du ≪ ∫_{-T}^{T} |h(t)|^2 dt`
for continuous `h`. Expanding the square and integrating in `u` first gives the kernel
`ŵ(t - s) = 2 √π exp(-(t-s)^2)`, and `|h(t) h(s)| ≤ (|h(t)|^2 + |h(s)|^2)/2` gives the
constant `2π`. CITED [8] Lemma 2, Gallagher 1970. -/
theorem leaf_gaussian_weighted_mean_value :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : ℝ, 0 ≤ T → ∀ h : ℝ → ℂ, Continuous h →
      ∫ u : ℝ, Real.exp (-(1 / 4) * u ^ 2) *
          ‖∫ t in (-T)..T, h t * cexp ((u : ℂ) * ((t : ℂ) * I))‖ ^ 2 ≤
        K * ∫ t in (-T)..T, ‖h t‖ ^ 2 := by
  refine ⟨2 * Real.pi, by positivity, fun T hT h hh => ?_⟩
  have hbound := leaf_gaussian_kernel_schur T hT h hh
  rw [← leaf_gaussian_expansion T hT h hh, Complex.norm_real, Real.norm_eq_abs] at hbound
  exact (le_abs_self _).trans hbound

end LeanLab.BHP1997.S64LowExcCharNP
