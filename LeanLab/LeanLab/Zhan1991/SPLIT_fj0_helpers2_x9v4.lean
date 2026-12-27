/-
Second helper module toward Zhan1991/SPLIT_fj0_moment_S9 `fj0_pointwise_leaf_S9`:
weighted Cauchy-Schwarz, small dyadic block, contour-shift kernel Cauchy-Schwarz,
Perron exchange, horizontal-side bound and the final assembly.
AI-written Lean code. Checked only by the Lean kernel. Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.SPLIT_fj0_helpers_x9v4

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory
open Filter

noncomputable section

private theorem weighted_cs_x9v4 (N : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
      ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
        * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
  by_cases hN : 0 ≤ N
  · set w : ℝ → ℝ := fun v => Real.sqrt (1 + |v|) with hw
    have hwpos : ∀ v : ℝ, 0 < w v := fun v => Real.sqrt_pos.mpr (by positivity)
    set f : ℝ → ℂ := fun v => F v * (w v : ℂ) with hf
    set g : ℝ → ℂ := fun v => G v / (w v : ℂ) with hg
    have hwc : Continuous w := by rw [hw]; fun_prop
    have hfc : Continuous f := by
      rw [hf]; exact hF.mul (Complex.continuous_ofReal.comp hwc)
    have hgc : Continuous g := by
      rw [hg]
      refine hG.div (Complex.continuous_ofReal.comp hwc) (fun v => ?_)
      exact_mod_cast (ne_of_gt (hwpos v))
    obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
      (f := f) hfc.continuousOn
    obtain ⟨CG, hCG⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
      (f := g) hgc.continuousOn
    set μ : Measure ℝ := volume.restrict (Set.Ioc (-N) N) with hμ
    haveI : IsFiniteMeasure μ := by rw [hμ]; infer_instance
    have hfmem : MemLp f (ENNReal.ofReal 2) μ := by
      refine MemLp.of_bound hfc.aestronglyMeasurable CF ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with v hv
      exact hCF v (Set.Ioc_subset_Icc_self hv)
    have hgmem : MemLp g (ENNReal.ofReal 2) μ := by
      refine MemLp.of_bound hgc.aestronglyMeasurable CG ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with v hv
      exact hCG v (Set.Ioc_subset_Icc_self hv)
    have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq (μ := μ)
      (f := f) (g := g) (p := 2) (q := 2) Real.HolderConjugate.two_two hfmem hgmem
    have hfg : ∀ v : ℝ, f v * g v = F v * G v := by
      intro v
      have hwne : (w v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (hwpos v))
      simp only [f, g]
      field_simp
    have hleft : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ = ‖∫ v, f v * g v ∂μ‖ := by
      rw [hμ]
      congr 1
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun v => (hfg v).symm))
    have hstep2 : ‖∫ v, f v * g v ∂μ‖ ≤ ∫ v, ‖f v‖ * ‖g v‖ ∂μ := by
      refine (norm_integral_le_integral_norm (μ := μ) (f := fun v => f v * g v)).trans ?_
      exact le_of_eq (MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall (fun v => norm_mul (f v) (g v))))
    have hFint : (∫ v, ‖f v‖ ^ (2 : ℝ) ∂μ)
        = ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) := by
      rw [hμ]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
      have hwv : ‖(w v : ℂ)‖ = w v := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [f]
      rw [Real.rpow_two, norm_mul, hwv, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + |v|)]
    have hGint : (∫ v, ‖g v‖ ^ (2 : ℝ) ∂μ)
        = ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) := by
      rw [hμ]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
      have hwv : ‖(w v : ℂ)‖ = w v := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      simp only [g]
      rw [Real.rpow_two, norm_div, hwv, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + |v|)]
    set A : ℝ := ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) with hAdef
    set B : ℝ := ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) with hBdef
    have hA0 : 0 ≤ A := by
      rw [hAdef]
      exact MeasureTheory.integral_nonneg (fun v => mul_nonneg (sq_nonneg _) (by positivity))
    have hB0 : 0 ≤ B := by
      rw [hBdef]
      exact MeasureTheory.integral_nonneg (fun v => div_nonneg (sq_nonneg _) (by positivity))
    have h1 : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ≤ Real.sqrt A * Real.sqrt B := by
      have h := hleft.le.trans (hstep2.trans hholder)
      rw [hFint, hGint] at h
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
      exact h
    calc ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
        ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = A * B := by rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  · have hempty : Set.Ioc (-N) N = ∅ := by
      rw [Set.Ioc_eq_empty]
      push Not
      linarith
    rw [hempty]
    simp

private theorem small_x_x9v4 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hj : j < 10) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    ‖fj (j + 1) x χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 1 := by
  have hdyad : dyad x = {1} := by
    ext n
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    have hfl : ⌊2 * x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith : (0 : ℝ) ≤ 2 * x)]
      constructor
      · push_cast; linarith
      · push_cast; linarith
    rw [hfl]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      omega
    · rintro rfl
      exact ⟨⟨le_rfl, le_rfl⟩, by simpa using hx2⟩
  have hpow1 : ((1 : ℕ) : ℂ) ^ (-(1 / 2 + (t : ℂ) * Complex.I)) = 1 := by simp
  simp only [fj, hdyad, Finset.sum_singleton, hpow1, mul_one]
  by_cases hj0 : j = 0
  · subst j
    simp [aj]
  · have hne : j + 1 ≠ 1 := by omega
    have hle : j + 1 ≤ 10 := by omega
    have haj : aj (j + 1) 1 = 1 := by
      simp only [aj, if_neg hne, if_pos hle]
    rw [haj, one_mul]
    simp only [Nat.cast_one, map_one, norm_one, one_pow]
    norm_num

private lemma Gk_diff_x9v4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {k : ℕ} (hk : k ≤ 1) :
    Differentiable ℂ (fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z) := by
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [pow_zero, one_mul, iteratedDeriv_zero]
    exact hL
  · simp only [pow_one, iteratedDeriv_one]
    exact hL.deriv.const_mul (-1)

private lemma kernel_l2_x9v4 {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 1 / 2 ≤ x) :
    ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
      ‖dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 ((v : ℂ) * Complex.I)‖ ^ 2 *
        (1 + |v|)
      ≤ 64 * Real.log N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hxpos : 0 < x := by linarith
  let Kfun : ℝ → ℂ := fun v => dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
    ((v : ℂ) * Complex.I)
  have hKcont : Continuous Kfun := by
    dsimp [Kfun]
    exact (K_diff_x9v4 x hxpos).continuous.comp (Complex.continuous_ofReal.mul continuous_const)
  have hpoint : ∀ v : ℝ, ‖Kfun v‖ ^ 2 * (1 + |v|) ≤ 16 / (1 + |v|) := by
    intro v
    have h1 := K_imag_bound_x9v4 x hx v
    have hsq : ‖Kfun v‖ ^ 2 ≤ (4 / (1 + |v|)) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      dsimp [Kfun]
      exact h1
    have hpos : (0 : ℝ) < 1 + |v| := by positivity
    calc ‖Kfun v‖ ^ 2 * (1 + |v|)
        ≤ (4 / (1 + |v|)) ^ 2 * (1 + |v|) := mul_le_mul_of_nonneg_right hsq hpos.le
      _ = 16 / (1 + |v|) := by
          field_simp
          ring
  have hcontFK : Continuous (fun v : ℝ => ‖Kfun v‖ ^ 2 * (1 + |v|)) :=
    (hKcont.norm.pow 2).mul (by fun_prop)
  have hcont16 : Continuous (fun v : ℝ => 16 / (1 + |v|)) :=
    continuous_const.div (by fun_prop) (fun v => by positivity)
  have hintFK : IntegrableOn (fun v : ℝ => ‖Kfun v‖ ^ 2 * (1 + |v|))
      (Set.Ioc (-(N : ℝ)) (N : ℝ)) := hcontFK.integrableOn_Ioc
  have hint16 : IntegrableOn (fun v : ℝ => 16 / (1 + |v|))
      (Set.Ioc (-(N : ℝ)) (N : ℝ)) := hcont16.integrableOn_Ioc
  have hInt := MeasureTheory.setIntegral_mono_on hintFK hint16 measurableSet_Ioc
    (fun v _ => hpoint v)
  have hrhs : (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), 16 / (1 + |v|))
      = 32 * Real.log (1 + (N : ℝ)) := by
    have hbase : ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), 1 / (1 + |v|)
        = 2 * Real.log (1 + (N : ℝ)) := by
      have hR : (0 : ℝ) ≤ (N : ℝ) := hNpos.le
      rw [← intervalIntegral.integral_of_le (by linarith : -(N : ℝ) ≤ (N : ℝ))]
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (by apply Continuous.intervalIntegrable
            exact continuous_const.div (by fun_prop) (fun v => by positivity))
        (by apply Continuous.intervalIntegrable
            exact continuous_const.div (by fun_prop) (fun v => by positivity))]
      have h1 : ∫ v in (0 : ℝ)..(N : ℝ), 1 / (1 + |v|) = Real.log (1 + (N : ℝ)) := by
        have : ∫ v in (0 : ℝ)..(N : ℝ), 1 / (1 + |v|) = ∫ v in (0 : ℝ)..(N : ℝ), 1 / (1 + v) := by
          apply intervalIntegral.integral_congr
          intro v hv
          rw [Set.uIcc_of_le hR] at hv
          simp [abs_of_nonneg hv.1]
        rw [this, intervalIntegral.integral_comp_add_left (fun x => 1 / x)]
        rw [integral_one_div_of_pos (by norm_num) (by linarith)]
        simp
      have h2 : ∫ v in (-(N : ℝ))..0, 1 / (1 + |v|)
          = ∫ v in (0 : ℝ)..(N : ℝ), 1 / (1 + |v|) := by
        have := intervalIntegral.integral_comp_neg (a := 0) (b := (N : ℝ)) (fun v : ℝ => 1 / (1 + |v|))
        simp only [abs_neg, neg_zero] at this
        exact this.symm
      rw [h2, h1]; ring
    calc (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), 16 / (1 + |v|))
        = 16 * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), 1 / (1 + |v|)) := by
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun v _ => by ring)
      _ = 16 * (2 * Real.log (1 + (N : ℝ))) := by rw [hbase]
      _ = 32 * Real.log (1 + (N : ℝ)) := by ring
  calc (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), ‖Kfun v‖ ^ 2 * (1 + |v|))
      ≤ ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), 16 / (1 + |v|) := hInt
    _ = 32 * Real.log (1 + (N : ℝ)) := hrhs
    _ ≤ 64 * Real.log (N : ℝ) := by
        have hlog : Real.log (1 + (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
          have hN2' : (1 + (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN
            nlinarith
          have h := Real.log_le_log (by linarith) hN2'
          rw [Real.log_pow] at h
          simpa using h
        have hlogN0 : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
        have hmul := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 32)
        linarith

private lemma term_factor_x9v4 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (w s0 : ℂ) :
    ((n : ℂ) ^ (-s0)) * ((((x / (n : ℝ) : ℝ) : ℂ)) ^ w)
      = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ (-(s0 + w))) := by
  have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcast : (((x / (n : ℝ) : ℝ) : ℂ)) = ((x : ℝ) : ℂ) / ((n : ℝ) : ℂ) := by
    push_cast
    ring
  have hdivc : ((((x / (n : ℝ) : ℝ) : ℂ)) ^ w) = ((x : ℝ) : ℂ) ^ w / (((n : ℝ) : ℂ) ^ w) := by
    rw [hcast]
    exact Complex.div_cpow_ofReal_nonneg hx.le hnposR.le w
  rw [hdivc]
  have hnC' : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
  rw [hnC'] at *
  calc ((n : ℂ) ^ (-s0)) * (((x : ℝ) : ℂ) ^ w / (n : ℂ) ^ w)
      = ((x : ℝ) : ℂ) ^ w * (((n : ℂ) ^ (-s0)) * ((n : ℂ) ^ w)⁻¹) := by ring
    _ = ((x : ℝ) : ℂ) ^ w * (((n : ℂ) ^ (-s0)) * ((n : ℂ) ^ (-w))) := by
        rw [← Complex.cpow_neg (n : ℂ) w]
    _ = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ ((-s0) + (-w))) := by
        rw [← Complex.cpow_add (-s0) (-w) hnC]
    _ = ((x : ℝ) : ℂ) ^ w * ((n : ℂ) ^ (-(s0 + w))) := by congr 2; ring

private lemma V0_sq_bound_x9v4 {N : ℕ} (hN : 2 ≤ N) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {k : ℕ} (hk : k ≤ 1)
    {x t : ℝ} (hx : 1 / 2 ≤ x) :
    ‖(1 / (2 * π) : ℂ) * ∫ v in (-(N : ℝ))..(N : ℝ),
        ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)) *
        dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 ((v : ℂ) * Complex.I)‖ ^ 2
      ≤ 64 * Real.log N *
        (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) := by
  have hxpos : 0 < x := by linarith
  let Kfun : ℝ → ℂ := fun v => dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
    ((v : ℂ) * Complex.I)
  let Gv : ℝ → ℂ := fun v => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
    (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)
  have hKcont : Continuous Kfun := by
    dsimp [Kfun]
    exact (K_diff_x9v4 x hxpos).continuous.comp (Complex.continuous_ofReal.mul continuous_const)
  have hGdiff := Gk_diff_x9v4 χ hχ hk
  have hGcont : Continuous Gv := by
    dsimp [Gv]
    exact hGdiff.continuous.comp (by fun_prop)
  have hcs := weighted_cs_x9v4 (N : ℝ) Kfun Gv hKcont hGcont
  have hker : (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), ‖Kfun v‖ ^ 2 * (1 + |v|))
      ≤ 64 * Real.log (N : ℝ) := by
    simpa [Kfun] using kernel_l2_x9v4 hN hx
  have hGint_eq : (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), ‖Gv v‖ ^ 2 / (1 + |v|))
      = ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro v _
    dsimp [Gv]
    rw [norm_mul]
    have hnormneg : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
    rw [hnormneg, one_mul]
  have hcs' : ‖∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), Kfun v * Gv v‖ ^ 2
      ≤ 64 * Real.log (N : ℝ) *
        (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) := by
    rw [hGint_eq] at hcs
    have hI0 : 0 ≤ ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|) :=
      MeasureTheory.integral_nonneg (fun v => by positivity)
    exact hcs.trans (mul_le_mul_of_nonneg_right hker hI0)
  have hset_eq : (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), Kfun v * Gv v)
      = ∫ v in (-(N : ℝ))..(N : ℝ), Kfun v * Gv v :=
    (intervalIntegral.integral_of_le (by have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith)).symm
  have htarget_eq : (∫ v in (-(N : ℝ))..(N : ℝ),
        ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)) *
        dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 ((v : ℂ) * Complex.I))
      = ∫ v in (-(N : ℝ))..(N : ℝ), Kfun v * Gv v := by
    apply intervalIntegral.integral_congr
    intro v _
    dsimp [Kfun, Gv]
    ring
  have hcoefnorm : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hcoefle : ‖(1 / (2 * π) : ℂ)‖ ≤ 1 := by
    rw [hcoefnorm, div_le_one (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [Real.pi_gt_three]
  calc ‖(1 / (2 * π) : ℂ) * ∫ v in (-(N : ℝ))..(N : ℝ),
        ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)) *
        dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0 ((v : ℂ) * Complex.I)‖ ^ 2
      = ‖(1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ), Kfun v * Gv v)‖ ^ 2 := by
          rw [htarget_eq]
    _ = ‖(1 / (2 * π) : ℂ)‖ ^ 2 * ‖∫ v in (-(N : ℝ))..(N : ℝ), Kfun v * Gv v‖ ^ 2 := by
          rw [norm_mul, mul_pow]
    _ ≤ 1 * ‖∫ v in (-(N : ℝ))..(N : ℝ), Kfun v * Gv v‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact pow_le_one₀ (norm_nonneg _) hcoefle
          · positivity
    _ = ‖(∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ), Kfun v * Gv v)‖ ^ 2 := by
          rw [one_mul, hset_eq]
    _ ≤ 64 * Real.log (N : ℝ) *
        (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) := hcs'

private lemma G_eq_series_x9v4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {m : ℕ}
    (hm10 : m ≤ 10) {k : ℕ} (hk : k = if m = 1 then 1 else 0) {z : ℂ} (hz : 1 < z.re) :
    (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
      = ∑' n : ℕ, (aj m n * χ n) * (n : ℂ) ^ (-z) := by
  by_cases hm1 : m = 1
  · have hk1 : k = 1 := by rw [hk, if_pos hm1]
    subst hk1
    have hser := LFunction_deriv_series_x9v4 χ hz
    rw [show (-1 : ℂ) ^ 1 * iteratedDeriv 1 (DirichletCharacter.LFunction χ) z
        = -(deriv (DirichletCharacter.LFunction χ) z) by
          simp [iteratedDeriv_one]]
    rw [hser]
    apply tsum_congr
    intro n
    rw [show aj m n = ((Real.log (n : ℝ) : ℝ) : ℂ) by simp [aj, hm1]]
  · have hk0 : k = 0 := by rw [hk, if_neg hm1]
    subst hk0
    have hser := LFunction_series_x9v4 χ hz
    rw [show (-1 : ℂ) ^ 0 * iteratedDeriv 0 (DirichletCharacter.LFunction χ) z
        = DirichletCharacter.LFunction χ z by simp]
    rw [hser]
    apply tsum_congr
    intro n
    rw [show aj m n = (1 : ℂ) by simp [aj, if_neg hm1, if_pos hm10]]
    ring

private lemma y_rpow_c'_le_x9v4 {N : ℕ} {y : ℝ} (hN : 9 ≤ N) (hy1 : 1 / 2 ≤ y)
    (hyN : y ≤ (2 : ℝ) ^ 20 * (N : ℝ)) :
    y ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N))
      ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hNR : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hNR
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  have hpow_add : y ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N))
      = y ^ (1 / 2 : ℝ) * y ^ (1 / (2 * Real.log N)) := by
    rw [Real.rpow_add hypos]
  rw [hpow_add]
  have hylog : Real.log y ≤ 20 * Real.log 2 + Real.log (N : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ 20 * (N : ℝ) := by positivity
    have h := Real.log_le_log hypos hyN
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos), Real.log_pow] at h
    push_cast at h
    linarith
  have hexp_le : y ^ (1 / (2 * Real.log N)) ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 10 := by
    rw [Real.rpow_def_of_pos hypos]
    have hdiv : Real.log y * (1 / (2 * Real.log (N : ℝ))) ≤ 10 * Real.log 2 + 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hylog (by positivity : 0 ≤ 1 / (2 * Real.log (N : ℝ)))
      have hcalc : (20 * Real.log 2 + Real.log (N : ℝ)) * (1 / (2 * Real.log (N : ℝ)))
          = 10 * Real.log 2 / Real.log (N : ℝ) + 1 / 2 := by
        field_simp [ne_of_gt hLpos]
        ring
      rw [hcalc] at hmul
      have hdiv_le : 10 * Real.log 2 / Real.log (N : ℝ) ≤ 10 * Real.log 2 := by
        rw [div_le_iff₀ hLpos]
        have h2 : 0 ≤ 10 * Real.log 2 :=
          mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
        nlinarith
      linarith
    calc Real.exp (Real.log y * (1 / (2 * Real.log (N : ℝ))))
        ≤ Real.exp (10 * Real.log 2 + 1 / 2) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (10 * Real.log 2) * Real.exp (1 / 2) := by rw [Real.exp_add]
      _ = (2 : ℝ) ^ 10 * Real.exp (1 / 2) := by
          congr 1
          have hlog : Real.log ((2 : ℝ) ^ 10) = 10 * Real.log 2 := by
            rw [Real.log_pow]; norm_num
          rw [← hlog, Real.exp_log (by positivity)]
      _ = Real.exp (1 / 2) * (2 : ℝ) ^ 10 := by ring
  have hyhalf : y ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ) :=
    y_sqrt_le_x9v4 hy1 hyN
  calc y ^ (1 / 2 : ℝ) * y ^ (1 / (2 * Real.log N))
      ≤ ((2 : ℝ) ^ 10 * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 10) :=
        mul_le_mul hyhalf hexp_le (Real.rpow_nonneg hypos.le _) (by positivity)
    _ = Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (2 : ℝ) ^ 20 = (2 : ℝ) ^ 10 * (2 : ℝ) ^ 10 by norm_num]
        ring

private lemma error_sum_bound_c'_x9v4 :
    ∃ Nerr : ℝ, 9 ≤ Nerr ∧ ∀ (N : ℕ) (k : ℕ), Nerr ≤ N → k ≤ 1 →
      ∀ y : ℝ, 1 / 2 ≤ y → y ≤ (2 : ℝ) ^ 20 * (N : ℝ) →
      (Summable fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
           min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))) ∧
      (∑' n : ℕ, (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (if y / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
         else 2 * (y / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
           min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)))) ≤ 32 := by
  let Cfar : ℝ := 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * 13000
  obtain ⟨X, hX1, hX⟩ := log_pow_small_x9v4 2 (1 / 2 : ℝ) (4 * Cfar) (by norm_num)
  refine ⟨max (max X 9) 9, le_max_right _ _, fun N k hN hk y hy1 hyN => ?_⟩
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hXle : X ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < N := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hN9R
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hypos : 0 < y := by linarith
  set L : ℝ := Real.log (N : ℝ) with hL
  let cN : ℝ := (1 / 2 : ℝ) + 1 / (2 * Real.log N)
  have hcN_le : cN ≤ 1 := by
    dsimp [cN]
    have h2Lpos : 0 < 2 * Real.log (N : ℝ) := by linarith
    have hle : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2Lpos]
      norm_num
      linarith
    linarith
  have hcN_nonneg : 0 ≤ cN := by
    dsimp [cN]; positivity
  let Berr : ℕ → ℝ := fun n =>
    if y / (n : ℝ) = 1 then 1 / 2 + cN / (N : ℝ)
    else 2 * (y / (n : ℝ)) ^ cN * min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))
  let err : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) * Berr n
  change (Summable err) ∧ (∑' n : ℕ, err n) ≤ 32
  have hzero_half : ((0 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
    simpa using (Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num))
  have herr_zero : err 0 = 0 := by
    have hlog0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
    simp [err, hlog0, hzero_half]
  have hBerr_nonneg : ∀ n, 0 ≤ Berr n := by
    intro n
    by_cases h : y / (n : ℝ) = 1
    · simp only [Berr, if_pos h]
      have hnc : (0 : ℝ) ≤ cN / (N : ℝ) := div_nonneg hcN_nonneg hNpos.le
      linarith
    · simp only [Berr, if_neg h]
      refine mul_nonneg ?_ ?_
      · refine mul_nonneg (by norm_num) ?_
        exact Real.rpow_nonneg (div_nonneg hypos.le (Nat.cast_nonneg n)) _
      · exact le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))
  have herr_near_le : ∀ n : ℕ, |(n : ℝ) - y| < 1 → err n ≤ 8 := by
    intro n hnear
    by_cases hn0 : n = 0
    · rw [hn0, herr_zero]
      norm_num
    · have hn1 : 1 ≤ n := by omega
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hydivpos : 0 < y / (n : ℝ) := div_pos hypos hnpos
      have hydiv_le2 : y / (n : ℝ) ≤ 2 := by
        have hab := abs_lt.mp hnear
        have hylt : y < (n : ℝ) + 1 := by linarith [hab.1]
        rw [div_le_iff₀ hnpos]
        linarith
      have hpow_le : (y / (n : ℝ)) ^ cN ≤ 2 := by
        have h := Real.rpow_le_rpow hydivpos.le hydiv_le2 hcN_nonneg
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcN_le
        calc (y / (n : ℝ)) ^ cN ≤ (2 : ℝ) ^ cN := h
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := h2
          _ = 2 := Real.rpow_one 2
      have hBle4 : Berr n ≤ 4 := by
        by_cases h : y / (n : ℝ) = 1
        · simp only [Berr, if_pos h]
          have hdiv : cN / (N : ℝ) ≤ 1 := by
            rw [div_le_one hNpos]
            have h9N : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
            linarith
          linarith
        · simp only [Berr, if_neg h]
          have hmin0 : 0 ≤ min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) :=
            le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hNpos.le (abs_nonneg _)))
          have hmin1 : min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|)) ≤ 1 :=
            min_le_left _ _
          calc 2 * (y / (n : ℝ)) ^ cN * min 1 (1 / ((N : ℝ) * |Real.log (y / (n : ℝ))|))
              ≤ 2 * 2 * 1 := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_left hpow_le (by norm_num)
                · exact hmin1
                · exact hmin0
                · norm_num
            _ = 4 := by norm_num
      have hcoeff := coeff_pow_le_two_x9v4 hn1 hk
      have hB0 := hBerr_nonneg n
      calc err n = ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) * Berr n := rfl
        _ ≤ 2 * 4 := mul_le_mul hcoeff hBle4 hB0 (by norm_num)
        _ = 8 := by norm_num
  let nearF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then err n else 0
  let farF : ℕ → ℝ := fun n => if |(n : ℝ) - y| < 1 then 0 else err n
  have hsplit : ∀ n : ℕ, err n = nearF n + farF n := by
    intro n
    dsimp [nearF, farF]
    by_cases h : |(n : ℝ) - y| < 1
    · simp [h]
    · simp [h]
  have hy0 : 0 ≤ y := by linarith
  set V : ℕ := ⌊y⌋₊ with hV
  have hnear_supp : ∀ n ∉ ({V, V + 1} : Finset ℕ), nearF n = 0 := by
    intro n hn
    have hnot : ¬ |(n : ℝ) - y| < 1 := by
      intro hlt
      have hmem := near_eq_floor_or_succ_x9v4 hy0 hlt
      apply hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with h | h
      · left; exact h
      · right; exact h
    simp [nearF, hnot]
  have hnear_summ : Summable nearF :=
    summable_of_ne_finset_zero (s := ({V, V + 1} : Finset ℕ)) hnear_supp
  have hnear_bound : (∑' n : ℕ, nearF n) ≤ 16 := by
    rw [tsum_eq_sum hnear_supp]
    have hsum : ∑ n ∈ ({V, V + 1} : Finset ℕ), nearF n
        ≤ ∑ n ∈ ({V, V + 1} : Finset ℕ), (8 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hnear : |(n : ℝ) - y| < 1
      · dsimp [nearF]
        rw [if_pos hnear]
        exact herr_near_le n hnear
      · dsimp [nearF]
        rw [if_neg hnear]
        norm_num
    calc ∑ n ∈ ({V, V + 1} : Finset ℕ), nearF n
        ≤ ∑ n ∈ ({V, V + 1} : Finset ℕ), (8 : ℝ) := hsum
      _ = 16 := by
          have hcard : ({V, V + 1} : Finset ℕ).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            simp
          rw [Finset.sum_const, hcard]
          norm_num
  have hδ : 0 < 1 / (2 * Real.log N) := by positivity
  let hfun : ℕ → ℝ := fun n => if (1 : ℝ) ≤ |(n : ℝ) - y| then
      (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
        (((n : ℝ) + y) / |(n : ℝ) - y|) else 0
  obtain ⟨hhfun_summ_raw, hhfun_bound_raw⟩ := kernel_sum_le_x9v4 hy1 hδ hk
  have hhfun_summ : Summable hfun := by simpa [hfun] using hhfun_summ_raw
  have hhfun_bound : (∑' n : ℕ, hfun n)
      ≤ 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4) := by
    have h := hhfun_bound_raw
    have hδeq : (4 : ℝ) / (1 / (2 * Real.log (N : ℝ))) ^ 2 + 4 / (1 / (2 * Real.log (N : ℝ))) + 4
        = 16 * L ^ 2 + 8 * L + 4 := by
      rw [← hL]
      field_simp [ne_of_gt hLpos]
      ring
    rw [hδeq] at h
    simpa [hfun, hL] using h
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
  have hBk_le : 24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4)
      ≤ 13000 * (L + 1) ^ 2 := by
    have h1 : 1 + Real.log (2 * y) ≤ 23 * (L + 1) := by linarith
    have h10 : 0 ≤ 1 + Real.log (2 * y) := by
      have hpos : 0 ≤ Real.log (2 * y) := Real.log_nonneg (by linarith)
      linarith
    have h1sq : (1 + Real.log (2 * y)) ^ 2 ≤ (23 * (L + 1)) ^ 2 :=
      pow_le_pow_left₀ h10 h1 2
    have h1L : 0 ≤ L + 1 := by linarith
    have hS : 16 * L ^ 2 + 8 * L + 4 ≤ 25 * (L + 1) ^ 2 := by nlinarith [hL1]
    nlinarith [h1sq, hS, h1L]
  let Kfar : ℝ := 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (-(1 / 2 : ℝ))
  have hKfar_nonneg : 0 ≤ Kfar := by
    dsimp [Kfar]; positivity
  have hfar_nonneg : ∀ n : ℕ, 0 ≤ farF n := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      dsimp [farF]
      by_cases h : |((0 : ℕ) : ℝ) - y| < 1
      · rw [if_pos h]
      · rw [if_neg h, herr_zero]
    · have hn1 : 1 ≤ n := by omega
      dsimp [farF]
      by_cases h : |(n : ℝ) - y| < 1
      · simp [h]
      · simp only [if_neg h]
        dsimp [err]
        exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (hBerr_nonneg n)
  have hcT : 1 / 2 + cN / (N : ℝ) ≤ 4 := by
    have hdiv : cN / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      have h9N : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN9
      linarith
    linarith
  have hfar_le : ∀ n : ℕ, farF n ≤ Kfar * hfun n := by
    intro n
    by_cases hnear : |(n : ℝ) - y| < 1
    · have hnotfar : ¬ (1 : ℝ) ≤ |(n : ℝ) - y| := by linarith
      dsimp [farF, hfun]
      rw [if_pos hnear, if_neg hnotfar]
      simp
    · have hfar : (1 : ℝ) ≤ |(n : ℝ) - y| := not_lt.mp hnear
      by_cases hn0 : n = 0
      · subst hn0
        have hf0 : farF 0 = 0 := by
          dsimp [farF]
          rw [if_neg hnear]
          exact herr_zero
        have hh0 : hfun 0 = 0 := by
          dsimp [hfun]
          rw [if_pos hfar]
          have hlog0 : Real.log ((0 : ℕ) : ℝ) = 0 := by simp
          have hpow0 : ((0 : ℕ) : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) = 0 := by
            have hne : -(1 + 1 / (2 * Real.log (N : ℝ))) ≠ 0 := by
              have : 0 < 1 + 1 / (2 * Real.log (N : ℝ)) := by positivity
              linarith
            simpa using (Real.zero_rpow (x := -(1 + 1 / (2 * Real.log N))) hne)
          rw [hpow0]
          rcases (by omega : k = 0 ∨ k = 1) with hk0 | hk1
          · rw [hk0, hlog0]; simp
          · rw [hk1, hlog0]; simp
        rw [hf0, hh0, mul_zero]
      · have hn1 : 1 ≤ n := by omega
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hBle := Bterm_le_smooth_x9v4 (y := y) (T := (N : ℝ)) (c := cN) hypos hNpos hcT hn1
        have hBle' : Berr n ≤ 4 * (y / (n : ℝ)) ^ cN *
            (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by
          simpa [Berr] using hBle
        have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_nonneg (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k)
            (Real.rpow_nonneg hnpos.le _)
        have hstep1 : err n ≤ ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))) := by
          dsimp [err]
          exact mul_le_mul_of_nonneg_left hBle' hcoeff0
        have hcoeff_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (y / (n : ℝ)) ^ cN
            = y ^ cN * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
          have h := half_mul_div_rpow_x9v4 (y := y) (n := (n : ℝ)) (c := cN) hypos hnpos
          have hc_eq : (1 / 2 : ℝ) + cN = 1 + 1 / (2 * Real.log N) := by dsimp [cN]; ring
          have hpow_eq : (n : ℝ) ^ (-(1 / 2 + cN)) = (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
            rw [hc_eq]
          rw [hpow_eq] at h
          exact h
        have hratio : ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
            ≤ (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
          have hdpos : (0 : ℝ) < |(n : ℝ) - y| := lt_of_lt_of_le zero_lt_one hfar
          have hnum0 : 0 ≤ (n : ℝ) + y := by
            have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hpos2 : 0 < (N : ℝ) * |(n : ℝ) - y| := mul_pos hNpos hdpos
          calc ((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)
              ≤ ((n : ℝ) + y) / ((N : ℝ) * |(n : ℝ) - y|) := by
                apply div_le_div_of_nonneg_left hnum0 hpos2
                linarith
            _ = (1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|) := by
                field_simp [ne_of_gt hNpos]
        have hstep2 : ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)))
            = 4 * (Real.log (n : ℝ)) ^ k *
                (((n : ℝ) ^ (-(1 / 2 : ℝ)) * (y / (n : ℝ)) ^ cN)) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by ring
        have hstep3 : ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            (4 * (y / (n : ℝ)) ^ cN *
              (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)))
            ≤ (4 * y ^ cN / (N : ℝ)) *
              ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
          rw [hstep2, hcoeff_eq]
          have hmid : 4 * (Real.log (n : ℝ)) ^ k *
                (y ^ cN * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))
              = (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|)) := by ring
          rw [hmid]
          have hfac0 : 0 ≤ 4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
              (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) := by
            have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
            have hpow0 : 0 ≤ (Real.log (n : ℝ)) ^ k := pow_nonneg hlog0 k
            have hyc : 0 ≤ y ^ cN := Real.rpow_nonneg hypos.le _
            have hnpow0 : 0 ≤ (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) :=
              Real.rpow_nonneg hnpos.le _
            positivity
          have hmul := mul_le_mul_of_nonneg_left hratio hfac0
          calc (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                (((n : ℝ) + y) / ((n : ℝ) + y + (N : ℝ) * |(n : ℝ) - y|))
              ≤ (4 * (Real.log (n : ℝ)) ^ k * y ^ cN *
                (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N)))) *
                ((1 / (N : ℝ)) * (((n : ℝ) + y) / |(n : ℝ) - y|)) := hmul
            _ = (4 * y ^ cN / (N : ℝ)) *
                ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                  (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
                field_simp [ne_of_gt hNpos]
        have hyc_le : y ^ cN ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
          simpa [cN] using y_rpow_c'_le_x9v4 (N := N) hN9 hy1 hyN
        have hKstep : 4 * y ^ cN / (N : ℝ) ≤ Kfar := by
          have h4 : 0 ≤ (4 : ℝ) / (N : ℝ) := by positivity
          calc 4 * y ^ cN / (N : ℝ) = (4 / (N : ℝ)) * y ^ cN := by ring
            _ ≤ (4 / (N : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hyc_le h4
            _ = Kfar := by
                dsimp [Kfar]
                have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one (N : ℝ)).symm
                  rw [div_eq_mul_inv, hNinv, ← Real.rpow_add hNpos]
                  congr 1; ring
                calc (4 / (N : ℝ)) * (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
                    = 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * ((N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by ring
                  _ = 4 * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hNhalf]
        have hfarF_eq : farF n = err n := by
          dsimp [farF]; rw [if_neg hnear]
        rw [hfarF_eq]
        calc err n ≤ (4 * y ^ cN / (N : ℝ)) *
              ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := hstep1.trans hstep3
          _ ≤ Kfar * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + 1 / (2 * Real.log N))) *
                (((n : ℝ) + y) / |(n : ℝ) - y|)) := by
              apply mul_le_mul_of_nonneg_right hKstep
              have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
              exact mul_nonneg (mul_nonneg (pow_nonneg hlog0 k)
                (Real.rpow_nonneg hnpos.le _)) (by positivity)
          _ = Kfar * hfun n := by
              dsimp [hfun]; rw [if_pos hfar]
  have hfar_summ : Summable farF :=
    Summable.of_nonneg_of_le hfar_nonneg hfar_le (hhfun_summ.mul_left Kfar)
  have hfar_bound : (∑' n : ℕ, farF n) ≤ Kfar * ((∑' n : ℕ, hfun n)) := by
    have hle := hfar_summ.tsum_le_tsum hfar_le (hhfun_summ.mul_left Kfar)
    have hts : (∑' n : ℕ, Kfar * hfun n) = Kfar * (∑' n : ℕ, hfun n) := tsum_mul_left
    rwa [hts] at hle
  have hCfar_pos : 0 < Cfar := by
    dsimp [Cfar]; positivity
  have hfar_le_one : Kfar * (∑' n : ℕ, hfun n) ≤ 1 := by
    calc Kfar * (∑' n : ℕ, hfun n)
        ≤ Kfar * (24 * (1 + Real.log (2 * y)) ^ 2 + 9 * (16 * L ^ 2 + 8 * L + 4)) :=
          mul_le_mul_of_nonneg_left hhfun_bound hKfar_nonneg
      _ ≤ Kfar * (13000 * (L + 1) ^ 2) := mul_le_mul_of_nonneg_left hBk_le hKfar_nonneg
      _ = Cfar * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (L + 1) ^ 2 := by
          dsimp [Kfar, Cfar]; ring
      _ ≤ 4 * Cfar * L ^ 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hsq : (L + 1) ^ 2 ≤ 4 * L ^ 2 := by nlinarith [hLpos]
          have hposn : 0 ≤ Cfar * (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_nonneg hCfar_pos.le (Real.rpow_nonneg hNpos.le _)
          have := mul_le_mul_of_nonneg_left hsq hposn
          nlinarith
      _ ≤ 1 := by
          have h := hX N hXle
          have hLlog : Real.log (N : ℝ) = L := by rw [hL]
          rw [hLlog] at h
          convert h using 1 <;> ring
  have hsumm_err : Summable err := by
    have hs := hnear_summ.add hfar_summ
    exact hs.congr (fun n => (hsplit n).symm)
  have htsum_eq : (∑' n : ℕ, err n) = (∑' n : ℕ, nearF n) + (∑' n : ℕ, farF n) := by
    rw [← hnear_summ.tsum_add hfar_summ]
    exact tsum_congr (fun n => hsplit n)
  refine ⟨hsumm_err, ?_⟩
  rw [htsum_eq]
  linarith [hnear_bound, hfar_bound, hfar_le_one]

private lemma K_horiz_bound_signed_x9v4 {x u τ : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (hτ : 0 < |τ|) :
    ‖dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
        ((u : ℂ) + (τ : ℂ) * Complex.I)‖
      ≤ 2 * (2 * x) ^ u / |τ| := by
  set w : ℂ := (u : ℂ) + (τ : ℂ) * Complex.I with hw
  have hwim : w.im = τ := by simp [hw]
  have hτne : τ ≠ 0 := abs_pos.mp hτ
  have hw0 : w ≠ 0 := by
    intro h
    apply hτne
    have := congrArg Complex.im h
    simpa [hw] using this
  rw [K_eq_x9v4 x w hw0, norm_div]
  have hRe : w.re = u := by simp [hw]
  have hnormA : ‖((2 * x : ℝ) : ℂ) ^ w‖ = (2 * x) ^ u := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < 2 * x) w, hRe]
  have hnormB : ‖(x : ℂ) ^ w‖ = x ^ u := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx w, hRe]
  have hxu_le : x ^ u ≤ (2 * x) ^ u := Real.rpow_le_rpow hx.le (by linarith) hu
  have hnum : ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ 2 * (2 * x) ^ u := by
    have h := norm_sub_le (((2 * x : ℝ) : ℂ) ^ w) ((x : ℂ) ^ w)
    rw [hnormA, hnormB] at h
    linarith
  have hden : |τ| ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    have him : w.im = τ := hwim
    rw [him] at h
    exact h
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [div_le_div_iff₀ hwpos hτ]
  calc ‖((2 * x : ℝ) : ℂ) ^ w - (x : ℂ) ^ w‖ * |τ|
      ≤ (2 * (2 * x) ^ u) * |τ| := mul_le_mul_of_nonneg_right hnum hτ.le
    _ ≤ (2 * (2 * x) ^ u) * ‖w‖ := mul_le_mul_of_nonneg_left hden (by positivity)

private lemma hyp2_sizes_x9v4 (c1 c2 c3 : ℝ) :
    ∃ N1 : ℝ, 9 ≤ N1 ∧ ∀ (N : ℕ) (A lam : ℝ) (q : ℕ),
      N1 ≤ (N : ℝ) → Hyp2 c1 c2 c3 N A lam q →
      2 ≤ Real.log (N : ℝ) ∧
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ |c1| ∧
      2 * (q : ℝ) ≤ (N : ℝ) ∧
      T0cut N A lam ≤ (N : ℝ) / 6 := by
  obtain ⟨X1, hX1exp, hX1⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 |c3| (3 / 5 : ℝ) (1 / (48 * Real.pi))
      (by norm_num) (by positivity)
  obtain ⟨X2, hX2exp, hX2⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 (c1 - 2 * c3) (1 / 5 : ℝ) (1 / (48 * Real.pi))
      (by norm_num) (by positivity)
  obtain ⟨X3, hX3exp, hX3⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 |c1| (2 / 3 : ℝ) (1 / 2 : ℝ)
      (by norm_num) (by norm_num)
  refine ⟨max (max (max X1 X2) X3) 9, le_max_right _ _, fun N A lam q hN hH => ?_⟩
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hX1le : X1 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hX2le : X2 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hX3le : X3 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hexp2 : Real.exp 2 ≤ 9 := by
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1pos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 2 = Real.exp 1 * Real.exp 1 := h2
      _ ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul h1.le h1.le h1pos (by norm_num)
      _ ≤ 9 := by norm_num
  have hL2 : 2 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    exact le_trans hexp2 hN9R
  have hL1 : 1 ≤ Real.log (N : ℝ) := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hAlow : (N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3 ≤ A := hH.1
  have hAup : A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hH.2.1
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hH.2.2.1
  have hqup : (q : ℝ) ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := hH.2.2.2.2.1
  have hlam : |lam| ≤ 1 / ((q : ℝ) * (A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1))) :=
    hH.2.2.2.2.2
  have hprodpos : 0 < (N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3 :=
    mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hLpos _)
  have hApos : 0 < A := lt_of_lt_of_le hprodpos hAlow
  have hAsq_low : A ^ 2 ≥ (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) := by
    have hsq := pow_le_pow_left₀ hprodpos.le hAlow 2
    have hsq_eq : ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) ^ 2
        = (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) := by
      rw [mul_pow]
      have h1 : ((N : ℝ) ^ (3 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (6 / 5 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
        norm_num
      have h2 : ((Real.log (N : ℝ)) ^ c3) ^ 2 = (Real.log (N : ℝ)) ^ (2 * c3) := by
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ c3) 2, ← Real.rpow_mul hLpos.le]
        congr 1; ring
      rw [h1, h2]
    rwa [hsq_eq] at hsq
  have hN_65_div : (N : ℝ) ^ (6 / 5 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 5 : ℝ) := by
    rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
      ← Real.rpow_add hNpos]
    norm_num
  have hL_mul : (Real.log (N : ℝ)) ^ (2 * c3) * (Real.log (N : ℝ)) ^ (-c1)
      = (Real.log (N : ℝ)) ^ (2 * c3 - c1) := by
    rw [← Real.rpow_add hLpos]
    congr 1
  have htau_low : (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)
      ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
    calc (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)
        = ((N : ℝ) ^ (6 / 5 : ℝ) / (N : ℝ)) *
            ((Real.log (N : ℝ)) ^ (2 * c3) * (Real.log (N : ℝ)) ^ (-c1)) := by
            rw [hN_65_div, hL_mul]
      _ = (N : ℝ) ^ (6 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3) / (N : ℝ) *
            (Real.log (N : ℝ)) ^ (-c1) := by ring
      _ ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLpos.le _)
            exact div_le_div_of_nonneg_right hAsq_low hNpos.le
  have hA2div : A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
    have hA2_le : A ^ 2 ≤ (N : ℝ) ^ (4 / 3 : ℝ) := by
      calc A ^ 2 ≤ ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := pow_le_pow_left₀ hApos.le hAup 2
        _ = (N : ℝ) ^ (4 / 3 : ℝ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
            norm_num
    have hN_43_div : (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hNpos]
      norm_num
    calc A ^ 2 / (N : ℝ) ≤ (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right hA2_le hNpos.le
      _ = (N : ℝ) ^ (1 / 3 : ℝ) := hN_43_div
  have hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ |c1| := by
    have h1 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := by
      calc (q : ℝ) ≤ A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1) := hqup
        _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ (-c1) :=
            mul_le_mul_of_nonneg_right hA2div (Real.rpow_nonneg hLpos.le _)
    have h2 : (Real.log (N : ℝ)) ^ (-c1) ≤ (Real.log (N : ℝ)) ^ |c1| :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_abs c1)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hNpos.le _))
  have h2q : 2 * (q : ℝ) ≤ (N : ℝ) := by
    have hlog3 : (Real.log (N : ℝ)) ^ |c1| ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
      hX3 (N : ℝ) hX3le
    have hq_le2 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) :=
      hq_le.trans (mul_le_mul_of_nonneg_left hlog3 (Real.rpow_nonneg hNpos.le _))
    have hN_comb : 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)))
        = (N : ℝ) := by
      have h := Real.rpow_add hNpos (1 / 3 : ℝ) (2 / 3 : ℝ)
      have h13 : (1 / 3 : ℝ) + 2 / 3 = 1 := by norm_num
      rw [h13, Real.rpow_one] at h
      calc 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)))
          = (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by ring
        _ = (N : ℝ) := h.symm
    calc 2 * (q : ℝ) ≤ 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ))) := by
          linarith
      _ = (N : ℝ) := hN_comb
  have hNA_le : (N : ℝ) / A ≤ (N : ℝ) / (48 * Real.pi) := by
    have h1 : (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) :=
      div_le_div_of_nonneg_left hNpos.le hprodpos hAlow
    have h2 : (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3)
        = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have hinvN : ((N : ℝ) ^ (3 / 5 : ℝ))⁻¹ = (N : ℝ) ^ (-(3 / 5 : ℝ)) :=
        (Real.rpow_neg hNpos.le (3 / 5 : ℝ)).symm
      rw [hinvN]
      have hN_1_35 : (N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) = (N : ℝ) ^ (2 / 5 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(3 / 5 : ℝ))) := by rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (2 / 5 : ℝ) := by norm_num
      calc (N : ℝ) * ((N : ℝ) ^ (-(3 / 5 : ℝ)) * ((Real.log (N : ℝ)) ^ c3)⁻¹)
          = ((N : ℝ) * (N : ℝ) ^ (-(3 / 5 : ℝ))) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by ring
        _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := by rw [hN_1_35]
    have h3 : ((Real.log (N : ℝ)) ^ c3)⁻¹ = (Real.log (N : ℝ)) ^ (-c3) := (Real.rpow_neg hLpos.le c3).symm
    have h4 : (Real.log (N : ℝ)) ^ (-c3) ≤ (Real.log (N : ℝ)) ^ |c3| :=
      Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_abs c3)
    have h5 : (Real.log (N : ℝ)) ^ |c3| ≤ (1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ) :=
      hX1 (N : ℝ) hX1le
    have h6 : (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (-c3)
        ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (h4.trans h5) (Real.rpow_nonneg hNpos.le _)
    have h6b : (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3|
        ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hNpos.le _)
    have h7 : (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ))
        = (N : ℝ) / (48 * Real.pi) := by
      have hN25_35 : (N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ))
          = (1 / (48 * Real.pi)) * ((N : ℝ) ^ (2 / 5 : ℝ) * (N : ℝ) ^ (3 / 5 : ℝ)) := by ring
        _ = (N : ℝ) / (48 * Real.pi) := by rw [hN25_35]; ring
    calc (N : ℝ) / A ≤ (N : ℝ) / ((N : ℝ) ^ (3 / 5 : ℝ) * (Real.log (N : ℝ)) ^ c3) := h1
      _ = (N : ℝ) ^ (2 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ c3)⁻¹ := h2
      _ = (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (-c3) := by rw [h3]
      _ ≤ (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3| :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) / (48 * Real.pi) := by
          calc (N : ℝ) ^ (2 / 5 : ℝ) * (Real.log (N : ℝ)) ^ |c3|
              ≤ (N : ℝ) ^ (2 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (3 / 5 : ℝ)) := h6b
            _ = (N : ℝ) / (48 * Real.pi) := h7
  have hlamN_le : |lam| * (N : ℝ) ≤ (N : ℝ) / (48 * Real.pi) := by
    set tau : ℝ := A ^ 2 / (N : ℝ) * (Real.log (N : ℝ)) ^ (-c1)
    have htau_pos : 0 < tau := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hNpos _)
      (Real.rpow_pos_of_pos hLpos _)) htau_low
    have hlam_bound : |lam| ≤ 1 / ((q : ℝ) * tau) := hlam
    have hqtau_ge : tau ≤ (q : ℝ) * tau := by
      have hq1' : (1 : ℝ) ≤ (q : ℝ) := hq1
      nlinarith [htau_pos]
    have hpos_qtau : 0 < (q : ℝ) * tau := mul_pos (by linarith) htau_pos
    have h1 : |lam| ≤ 1 / tau := by
      have hle : 1 / ((q : ℝ) * tau) ≤ 1 / tau :=
        div_le_div_of_nonneg_left zero_le_one htau_pos hqtau_ge
      exact hlam_bound.trans hle
    have htau_low_N : (N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1) ≤ tau :=
      htau_low
    have h2 : 1 / tau ≤ 1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1)) := by
      apply div_le_div_of_nonneg_left zero_le_one
      · exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hLpos _)
      · exact htau_low_N
    have h3 : |lam| * (N : ℝ) ≤ (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hNpos.le
    have h4 : (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ)
        = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by
      rw [div_eq_mul_inv, mul_inv]
      have hinvN : ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ = (N : ℝ) ^ (-(1 / 5 : ℝ)) :=
        (Real.rpow_neg hNpos.le (1 / 5 : ℝ)).symm
      have hN_1_15 : (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) = (N : ℝ) ^ (4 / 5 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 / 5 : ℝ))) := by rw [← Real.rpow_add hNpos]
          _ = (N : ℝ) ^ (4 / 5 : ℝ) := by norm_num
      calc (1 * (((N : ℝ) ^ (1 / 5 : ℝ))⁻¹ * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹)) * (N : ℝ)
          = ((N : ℝ) * ((N : ℝ) ^ (1 / 5 : ℝ))⁻¹) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by ring
        _ = ((N : ℝ) * (N : ℝ) ^ (-(1 / 5 : ℝ))) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by rw [hinvN]
        _ = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := by rw [hN_1_15]
    have h5 : ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ = (Real.log (N : ℝ)) ^ (-(2 * c3 - c1)) :=
      (Real.rpow_neg hLpos.le (2 * c3 - c1)).symm
    have hexp_le : (-(2 * c3 - c1)) ≤ c1 - 2 * c3 := by ring_nf; rfl
    have hexp_eq : (-(2 * c3 - c1)) = c1 - 2 * c3 := by ring
    have h6 : (Real.log (N : ℝ)) ^ (-(2 * c3 - c1)) ≤ (Real.log (N : ℝ)) ^ (c1 - 2 * c3) := by
      rw [hexp_eq]
    have hlog2 : (Real.log (N : ℝ)) ^ (c1 - 2 * c3) ≤ (1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ) :=
      hX2 (N : ℝ) hX2le
    have h7 : (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹
        ≤ (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by rw [h5]; exact h6.trans hlog2) (Real.rpow_nonneg hNpos.le _)
    have h8 : (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ))
        = (N : ℝ) / (48 * Real.pi) := by
      have hN45_15 : (N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      calc (N : ℝ) ^ (4 / 5 : ℝ) * ((1 / (48 * Real.pi)) * (N : ℝ) ^ (1 / 5 : ℝ))
          = (1 / (48 * Real.pi)) * ((N : ℝ) ^ (4 / 5 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = (N : ℝ) / (48 * Real.pi) := by rw [hN45_15]; ring
    calc |lam| * (N : ℝ)
        ≤ (1 / ((N : ℝ) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (2 * c3 - c1))) * (N : ℝ) := h3
      _ = (N : ℝ) ^ (4 / 5 : ℝ) * ((Real.log (N : ℝ)) ^ (2 * c3 - c1))⁻¹ := h4
      _ ≤ (N : ℝ) / (48 * Real.pi) := h7.trans (le_of_eq h8)
  have hT0 : T0cut N A lam ≤ (N : ℝ) / 6 := by
    unfold T0cut
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsum : |lam| * (N : ℝ) + (N : ℝ) / A ≤ (N : ℝ) / (48 * Real.pi) + (N : ℝ) / (48 * Real.pi) :=
      add_le_add hlamN_le hNA_le
    calc 4 * π * (|lam| * (N : ℝ) + (N : ℝ) / A)
        ≤ 4 * π * ((N : ℝ) / (48 * Real.pi) + (N : ℝ) / (48 * Real.pi)) := by
          apply mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) / 6 := by field_simp [ne_of_gt hpi]; ring
  exact ⟨hL2, hq_le, h2q, hT0⟩

private lemma horizontal_bound_x9v4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {k : ℕ} (hk : k ≤ 1) {N : ℕ} {x t c A : ℝ}
    (hN : 9 ≤ N) (hx : 1 / 2 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ))
    (ht : |t| ≤ (N : ℝ) / 2)
    (hc : c = 1 / 2 + 1 / (2 * Real.log N))
    (hL2 : 2 ≤ Real.log (N : ℝ))
    (hq1 : (1 : ℝ) ≤ (q : ℝ))
    (hq2 : 2 * (q : ℝ) ≤ (N : ℝ))
    (hq_le : (q : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A)
    (K7 : ℝ) (hK7 : 0 ≤ K7)
    (hK7bound : ∀ (σ τ T : ℝ), 1 / 2 ≤ σ → σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) →
      2 ≤ |τ| → |τ| ≤ T →
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ) (((σ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
        ≤ K7 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40)) )
    (hdecay : (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
       (Real.log N) ^ (A * (1 / 4 + 1 / 40)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1) :
    let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
    let K : ℂ → ℂ := dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t : ℂ) * Complex.I)
    (1 / (2 * π)) * (∫ u in (0 : ℝ)..c,
      (‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
       + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖)) ≤ 1 := by
  intro G K s0
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hcpos : 0 < c := by rw [hc]; positivity
  have hc_le1 : c ≤ 1 := by
    rw [hc]
    have h2Lpos : 0 < 2 * Real.log (N : ℝ) := by linarith
    have hle : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2Lpos]; norm_num; linarith
    linarith
  have hGdiff : Differentiable ℂ G := by
    dsimp [G]; exact Gk_diff_x9v4 χ hχ hk
  have hKcont : Continuous K := by
    dsimp [K]; exact (K_diff_x9v4 x hxpos).continuous
  let D : ℝ := 4 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    have h1 : 0 ≤ 4 * K7 / (N : ℝ) := div_nonneg (by positivity) hNpos.le
    have h2 : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ (2 * x) ^ c := Real.rpow_nonneg (by positivity) _
    positivity
  have hsingle : ∀ (u σs : ℝ), 0 ≤ u → u ≤ c → |σs| = (N : ℝ) →
      2 ≤ |t + σs| → |t + σs| ≤ 2 * (N : ℝ) →
      ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
    intro u σs hu0 huc hσs hτ2 hτT
    set σr : ℝ := 1 / 2 + u with hσr
    set τ : ℝ := t + σs with hτ
    have hz_eq : s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)
        = ((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I := by
      dsimp [s0, σr, τ]; push_cast; ring
    have hG_eq : G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I))
        = (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I) := by
      dsimp [G]; rw [hz_eq]
    have hσ1 : (1 / 2 : ℝ) ≤ σr := by dsimp [σr]; linarith
    have hlog_le : Real.log ((q : ℝ) * (2 * (N : ℝ))) ≤ 2 * Real.log (N : ℝ) := by
      have hprodpos : (0 : ℝ) < (q : ℝ) * (2 * (N : ℝ)) := by positivity
      have hqN : (q : ℝ) * (2 * (N : ℝ)) ≤ (N : ℝ) ^ 2 := by
        have h2qN : 2 * (q : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hq2 hNpos.le
        nlinarith [h2qN]
      have hlog := Real.log_le_log hprodpos hqN
      have hN2log : Real.log ((N : ℝ) ^ 2) = 2 * Real.log (N : ℝ) := by
        rw [Real.log_pow]; norm_num
      linarith
    have hσ2 : σr ≤ 1 + 1 / Real.log ((q : ℝ) * (2 * (N : ℝ))) := by
      have hprod1 : (1 : ℝ) < (q : ℝ) * (2 * (N : ℝ)) := by
        have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
        nlinarith [hq1, hN1]
      have hlogpos : 0 < Real.log ((q : ℝ) * (2 * (N : ℝ))) := Real.log_pos hprod1
      have hrec : 1 / (2 * Real.log (N : ℝ)) ≤ 1 / Real.log ((q : ℝ) * (2 * (N : ℝ))) :=
        one_div_le_one_div_of_le hlogpos hlog_le
      have hσr_ub : σr ≤ 1 / 2 + c := by dsimp [σr]; linarith
      rw [hc] at hσr_ub
      linarith
    have hLb := hK7bound σr τ (2 * (N : ℝ)) hσ1 hσ2 hτ2 hτT
    have hbase_pos : 0 < 2 * (q : ℝ) * (N : ℝ) := by positivity
    have hbase_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) * (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith [hq1, hN1]
    have hbase_eq : (q : ℝ) * (2 * (N : ℝ)) = 2 * (q : ℝ) * (N : ℝ) := by ring
    have hexp_eq : (1 - σr) / 2 + 1 / 40 = ((1 / 4 : ℝ) + 1 / 40) + (-(u / 2)) := by
      dsimp [σr]; ring
    have hpow_add_eq : ((q : ℝ) * (2 * (N : ℝ))) ^ ((1 - σr) / 2 + 1 / 40)
        = (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * (q : ℝ) * (N : ℝ)) ^ (-(u / 2)) := by
      rw [hbase_eq, hexp_eq, Real.rpow_add hbase_pos]
    have hneg_le : (2 * (q : ℝ) * (N : ℝ)) ^ (-(u / 2)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hbase_ge1
      linarith
    have hpow_bound : ((q : ℝ) * (2 * (N : ℝ))) ^ ((1 - σr) / 2 + 1 / 40)
        ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      rw [hpow_add_eq]
      have hpow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
        Real.rpow_nonneg hbase_pos.le _
      have hmul := mul_le_mul_of_nonneg_left hneg_le hpow_nonneg
      simpa using hmul
    have hLk_le : ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
        ≤ K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      refine hLb.trans ?_
      apply mul_le_mul_of_nonneg_left hpow_bound hK7
    have hGnorm : ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I))‖
        = ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((σr : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖ := by
      rw [hG_eq, norm_mul]
      have : ‖(-1 : ℂ) ^ k‖ = 1 := by simp
      rw [this, one_mul]
    have hKnorm : ‖K ((u : ℂ) + (σs : ℂ) * Complex.I)‖ ≤ 2 * (2 * x) ^ u / (N : ℝ) := by
      dsimp [K]
      have hτpos : 0 < |σs| := by rw [hσs]; exact hNpos
      have hb := K_horiz_bound_signed_x9v4 hxpos hu0 hτpos
      rw [hσs] at hb
      exact hb
    have hux_le : (2 * x) ^ u ≤ (2 * x) ^ c := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 2 * x)
      exact huc
    have hPow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg hbase_pos.le _
    have hstep1 : ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ u / (N : ℝ)) := by
      rw [norm_mul, hGnorm]
      exact mul_le_mul hLk_le hKnorm (norm_nonneg _) (mul_nonneg hK7 hPow_nonneg)
    have hstep2 : (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
          (2 * (2 * x) ^ u / (N : ℝ))
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ c / (N : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK7 hPow_nonneg)
      apply div_le_div_of_nonneg_right _ hNpos.le
      exact mul_le_mul_of_nonneg_left hux_le (by norm_num)
    calc ‖G (s0 + ((u : ℂ) + (σs : ℂ) * Complex.I)) *
          K ((u : ℂ) + (σs : ℂ) * Complex.I)‖
        ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ u / (N : ℝ)) := hstep1
      _ ≤ (K7 * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (2 * (2 * x) ^ c / (N : ℝ)) := hstep2
      _ = 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by ring
  let f : ℝ → ℝ := fun u =>
      ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
       + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖
  change (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, f u) ≤ 1
  have hfcont : Continuous f := by
    dsimp [f]
    have hcont1 : Continuous (fun u : ℝ =>
        ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖) := by
      apply Continuous.norm
      apply Continuous.mul
      · exact hGdiff.continuous.comp (by fun_prop)
      · exact hKcont.comp (by fun_prop)
    have hcont2 : Continuous (fun u : ℝ =>
        ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖) := by
      apply Continuous.norm
      apply Continuous.mul
      · exact hGdiff.continuous.comp (by fun_prop)
      · exact hKcont.comp (by fun_prop)
    exact hcont1.add hcont2
  have hstrict : ∀ u ∈ Set.Icc (0 : ℝ) c, f u ≤ D := by
    intro u hu
    rcases hu with ⟨hu0, huc⟩
    have ht' := abs_le.mp ht
    have hNhalf : (2 : ℝ) ≤ (N : ℝ) / 2 := by
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      linarith
    have htop2 : 2 ≤ |t + (N : ℝ)| := by
      have hpos : 0 ≤ t + (N : ℝ) := by linarith [ht'.1]
      rw [abs_of_nonneg hpos]
      linarith [ht'.1]
    have htopT : |t + (N : ℝ)| ≤ 2 * (N : ℝ) := by
      have hpos : 0 ≤ t + (N : ℝ) := by linarith [ht'.1]
      rw [abs_of_nonneg hpos]
      linarith [ht'.2]
    have hbot2 : 2 ≤ |t + (-(N : ℝ))| := by
      have heq : t + (-(N : ℝ)) = t - (N : ℝ) := by ring
      rw [heq, abs_of_nonpos (by linarith [ht'.2])]
      linarith [ht'.2]
    have hbotT : |t + (-(N : ℝ))| ≤ 2 * (N : ℝ) := by
      have heq : t + (-(N : ℝ)) = t - (N : ℝ) := by ring
      rw [heq, abs_of_nonpos (by linarith [ht'.2])]
      linarith [ht'.1]
    have htop := hsingle u (N : ℝ) hu0 huc (by rw [abs_of_pos hNpos]) htop2 htopT
    have hbot := hsingle u (-(N : ℝ)) hu0 huc (by rw [abs_neg, abs_of_pos hNpos]) hbot2 hbotT
    have hbot' : ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖
        ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
      have heq1 : s0 + ((u : ℂ) + ((-(N : ℝ) : ℝ) : ℂ) * Complex.I)
          = s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      have heq2 : (u : ℂ) + ((-(N : ℝ) : ℝ) : ℂ) * Complex.I
          = (u : ℂ) - ((N : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq1, heq2] at hbot
      exact hbot
    have hadd := add_le_add htop hbot'
    have hDeq : 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
        (2 * x) ^ c + 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
        (2 * x) ^ c = D := by
      dsimp [D]; ring
    calc f u = ‖G (s0 + ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) + ((N : ℝ) : ℂ) * Complex.I)‖
        + ‖G (s0 + ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)) *
          K ((u : ℂ) - ((N : ℝ) : ℂ) * Complex.I)‖ := rfl
      _ ≤ 2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * x) ^ c +
          2 * K7 / (N : ℝ) * (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (2 * x) ^ c := hadd
      _ = D := hDeq
  have hint_f : IntervalIntegrable f volume (0 : ℝ) c := hfcont.intervalIntegrable 0 c
  have hint_D : IntervalIntegrable (fun _ : ℝ => D) volume (0 : ℝ) c := intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on (le_of_lt hcpos) hint_f hint_D hstrict
  have hconst_int : (∫ u in (0 : ℝ)..c, D) = D * c := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  have hD_bound : (1 / (2 * π)) * D ≤ 1 := by
    have hx2le : 2 * x ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have : 2 * x ≤ 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) := mul_le_mul_of_nonneg_left hxN (by norm_num)
      calc 2 * x ≤ 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) := this
        _ = (2 : ℝ) ^ 20 * (N : ℝ) := by ring
    have h2x1 : (1 / 2 : ℝ) ≤ 2 * x := by linarith
    have h2xpow : (2 * x) ^ c ≤ Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hc]
      exact y_rpow_c'_le_x9v4 hN h2x1 hx2le
    have hp_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) + 1 / 40 := by norm_num
    have hbase_le : 2 * (q : ℝ) * (N : ℝ) ≤
        2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hq_le (by norm_num : (0 : ℝ) ≤ 2)
      have h2 := mul_le_mul_of_nonneg_right h hNpos.le
      calc 2 * (q : ℝ) * (N : ℝ) = (2 * (q : ℝ)) * (N : ℝ) := by ring
        _ ≤ (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A)) * (N : ℝ) := h2
        _ = 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ) := by ring
    have hpow_q_le : (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40)
        ≤ (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) ^
            ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_le_rpow (by positivity) hbase_le hp_nonneg
    have hsplit : (2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) ^
          ((1 / 4 : ℝ) + 1 / 40)
        = (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
            (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) := by
      have hN13_nonneg : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
      have hLA_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ A := Real.rpow_nonneg hLpos.le _
      rw [show 2 * ((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)
          = 2 * (((N : ℝ) ^ (1 / 3 : ℝ) * (Real.log (N : ℝ)) ^ A) * (N : ℝ)) by ring]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
      rw [Real.mul_rpow (mul_nonneg hN13_nonneg hLA_nonneg) hNpos.le]
      rw [Real.mul_rpow hN13_nonneg hLA_nonneg]
      rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hLpos.le]
      ring
    have hD_eq : (1 / (2 * π)) * D = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
        (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) * (2 * x) ^ c := by
      dsimp [D]
      field_simp [ne_of_gt hNpos, ne_of_gt Real.pi_pos]
      ring
    have hA1_nonneg : 0 ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) := by
      apply mul_nonneg
      · exact div_nonneg (mul_nonneg (by norm_num) hK7) Real.pi_pos.le
      · positivity
    have hPow_nonneg : 0 ≤ (2 * (q : ℝ) * (N : ℝ)) ^ ((1 / 4 : ℝ) + 1 / 40) :=
      Real.rpow_nonneg (by positivity) _
    have hPowMax_nonneg : 0 ≤
        (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
          (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) := by positivity
    have h2xpow_nonneg : 0 ≤ (2 * x) ^ c := Real.rpow_nonneg (by positivity) _
    have hbound : (1 / (2 * π)) * D
        ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [hD_eq]
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hA1_nonneg
        exact hpow_q_le.trans (le_of_eq hsplit)
      · exact h2xpow
      · exact h2xpow_nonneg
      · exact mul_nonneg hA1_nonneg hPowMax_nonneg
    have hNcomb : (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
          (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
        = (Real.exp (1 / 2) * (2 : ℝ) ^ 20) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
    have hNpower : (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)
        = (N : ℝ) ^ (-(2 / 15 : ℝ)) := by
      rw [div_eq_mul_inv, show (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]]
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      norm_num
    calc (1 / (2 * π)) * D
        ≤ (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)) := hbound
      _ = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
            ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
              (Real.exp (1 / 2) * (2 : ℝ) ^ 20) *
              (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
              ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ))) := by
            have hreorder :
                (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
                    ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                      (N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                      (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
                      (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
                    (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ))
                  = (2 * K7 / Real.pi) * (1 / (N : ℝ)) *
                      ((2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                        ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
                          (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
                          (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) *
                          (Real.exp (1 / 2) * (2 : ℝ) ^ 20 * (N : ℝ) ^ (1 / 2 : ℝ)))) := by ring
            rw [hreorder, hNcomb]
            ring
      _ = ((2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
              (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) *
            ((N : ℝ) ^ ((1 / 3 : ℝ) * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40) * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ)) := by
            field_simp [ne_of_gt hNpos]
      _ = ((2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
              (2 : ℝ) ^ ((1 / 4 : ℝ) + 1 / 40)) *
            (Real.log (N : ℝ)) ^ (A * ((1 / 4 : ℝ) + 1 / 40)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) := by
            rw [hNpower]
      _ ≤ 1 := hdecay
  calc (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, f u)
      ≤ (1 / (2 * π)) * (∫ u in (0 : ℝ)..c, D) := by
          apply mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / (2 * π)) * (D * c) := by rw [hconst_int]
    _ ≤ (1 / (2 * π)) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [hDnonneg, hc_le1, hcpos]
    _ ≤ 1 := hD_bound

private lemma perron_J_tsum_x9v4 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {m : ℕ} (hm10 : m ≤ 10) {k : ℕ}
    (hk : k = if m = 1 then 1 else 0)
    {x t c T : ℝ} (hx : 0 < x) (hc : 1 / 2 < c) (hT : 0 < T) :
    let s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let J : ℝ → ℂ := fun y => (1 / (2 * π) : ℂ) *
      ∫ v in (-T)..T, (y : ℂ) ^ ((c : ℂ) + (v : ℂ) * Complex.I) /
        ((c : ℂ) + (v : ℂ) * Complex.I)
    (Summable fun n : ℕ => (aj m n * χ n) * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ)))) ∧
    ((∑' n : ℕ, (aj m n * χ n) * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ))))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T,
          ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
              (s0 + ((c : ℂ) + (v : ℂ) * Complex.I))) *
          dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
            ((c : ℂ) + (v : ℂ) * Complex.I))) := by
  intro s0 J
  let b : ℕ → ℂ := fun n => aj m n * χ n
  let wf : ℝ → ℂ := fun v => (c : ℂ) + (v : ℂ) * Complex.I
  let G : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
  let K : ℂ → ℂ := dslope (fun z : ℂ => ((2 * x : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) 0
  let Ffun : ℕ → ℝ → ℂ := fun n v => if n = 0 then 0 else
    b n * (n : ℂ) ^ (-s0) *
      (((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
       ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v))
  have hw_ne : ∀ v : ℝ, wf v ≠ 0 := by
    intro v h
    have := congrArg Complex.re h
    simp [wf] at this
    linarith
  have hwf_cont : Continuous wf := by dsimp [wf]; fun_prop
  have hcont_pow : ∀ (a : ℝ), 0 < a →
      Continuous (fun v : ℝ => ((a : ℝ) : ℂ) ^ (wf v) / wf v) := by
    intro a ha
    have hbase : Continuous (fun z : ℂ => ((a : ℝ) : ℂ) ^ z) :=
      continuous_iff_continuousAt.mpr
        (fun z => continuousAt_const_cpow (by exact_mod_cast ne_of_gt ha))
    exact (hbase.comp hwf_cont).div hwf_cont (fun v => hw_ne v)
  have hterm : ∀ n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ)))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := by
    intro n
    by_cases hn0 : n = 0
    · subst n
      have h2x0 : (2 * x) / (((0 : ℕ)) : ℝ) = 0 := by simp
      have hx0 : x / (((0 : ℕ)) : ℝ) = 0 := by simp
      rw [h2x0, hx0]
      simp [Ffun]
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h2xpos : 0 < (2 * x) / (n : ℝ) := div_pos (by positivity) hnposR
      have hxxpos : 0 < x / (n : ℝ) := div_pos hx hnposR
      let f1 : ℝ → ℂ := fun v => ((((2 * x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      let f2 : ℝ → ℂ := fun v => ((((x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      have hJ1 : J ((2 * x) / (n : ℝ)) = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f1 v) := rfl
      have hJ2 : J (x / (n : ℝ)) = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f2 v) := rfl
      have hcont1 : Continuous f1 := hcont_pow ((2 * x) / (n : ℝ)) h2xpos
      have hcont2 : Continuous f2 := hcont_pow (x / (n : ℝ)) hxxpos
      have hint1 : IntervalIntegrable f1 volume (-T) T := hcont1.intervalIntegrable _ _
      have hint2 : IntervalIntegrable f2 volume (-T) T := hcont2.intervalIntegrable _ _
      have hcongr : (∫ v in (-T)..T, Ffun n v)
          = ∫ v in (-T)..T, b n * (n : ℂ) ^ (-s0) * (f1 v - f2 v) := by
        apply intervalIntegral.integral_congr
        intro v _
        dsimp [Ffun]
        rw [if_neg hn0]
      have hlin : (∫ v in (-T)..T, Ffun n v)
          = b n * (n : ℂ) ^ (-s0) *
              ((∫ v in (-T)..T, f1 v) - (∫ v in (-T)..T, f2 v)) := by
        rw [hcongr, intervalIntegral.integral_const_mul]
        rw [intervalIntegral.integral_sub hint1 hint2]
      rw [hJ1, hJ2]
      calc b n * (n : ℂ) ^ (-s0) *
            ((1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f1 v) -
             (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, f2 v))
          = (1 / (2 * π) : ℂ) * (b n * (n : ℂ) ^ (-s0) *
              ((∫ v in (-T)..T, f1 v) - (∫ v in (-T)..T, f2 v))) := by ring
        _ = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := by rw [← hlin]
  have hterm_sum : ∀ n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ)))
      = (1 / (2 * π) : ℂ) * (∫ v in (-T)..T, Ffun n v) := hterm
  have hF_cont : ∀ n : ℕ, Continuous (Ffun n) := by
    intro n
    by_cases hn0 : n = 0
    · have hzero : Ffun n = fun _ => 0 := by
        funext v
        simp [Ffun, hn0]
      rw [hzero]
      exact continuous_const
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have h1 : Continuous (fun v : ℝ => ((((2 * x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v) :=
        hcont_pow ((2 * x) / (n : ℝ)) (div_pos (by positivity) hnposR)
      have h2 : Continuous (fun v : ℝ => ((((x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v) :=
        hcont_pow (x / (n : ℝ)) (div_pos hx hnposR)
      let f1 : ℝ → ℂ := fun v => ((((2 * x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      let f2 : ℝ → ℂ := fun v => ((((x) / (n : ℝ) : ℝ) : ℂ)) ^ (wf v) / wf v
      have h1' : Continuous f1 := h1
      have h2' : Continuous f2 := h2
      have hFn : Ffun n = fun v : ℝ =>
          (b n * (n : ℂ) ^ (-s0)) * (f1 v - f2 v) := by
        funext v
        dsimp [Ffun, f1, f2]
        rw [if_neg hn0]
      rw [hFn]
      have hc : Continuous (fun _ : ℝ => b n * (n : ℂ) ^ (-s0)) := continuous_const
      exact hc.mul (h1'.sub h2')
  let δ : ℝ := c - 1 / 2
  have hδpos : 0 < δ := by dsimp [δ]; linarith
  have hk1 : k ≤ 1 := by
    rw [hk]
    split_ifs <;> norm_num
  let Kc : ℝ := ((2 * x) ^ c + x ^ c) / c
  have hKc_nonneg : 0 ≤ Kc := by
    dsimp [Kc]
    apply div_nonneg
    · exact add_nonneg (Real.rpow_nonneg (by positivity) c) (Real.rpow_nonneg hx.le c)
    · linarith
  let Cfun : ℕ → ℝ := fun n => Kc * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ)))
  have hC_summ : Summable Cfun := by
    have hs : Summable (fun n : ℕ => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) :=
      summable_log_coeff_x9v4 hδpos hk1
    exact hs.mul_left Kc
  have hC_zero : Cfun 0 = 0 := by
    dsimp [Cfun]
    have hδ1 : 1 + δ ≠ 0 := by dsimp [δ]; linarith
    have hne : -(1 + δ) ≠ 0 := by linarith
    have hz : (((0 : ℕ) : ℝ)) ^ (-(1 + δ)) = 0 := by
      simpa using Real.zero_rpow (x := -(1 + δ)) hne
    have hlog0 : Real.log (((0 : ℕ) : ℝ)) = 0 := by simp
    rw [hlog0, hz]
    ring
  have hF_bound : ∀ (n : ℕ) (v : ℝ), ‖Ffun n v‖ ≤ Cfun n := by
    intro n v
    by_cases hn0 : n = 0
    · subst n
      have hF0 : Ffun 0 v = 0 := by simp [Ffun]
      rw [hF0, norm_zero, hC_zero]
    · have hn1 : 1 ≤ n := by omega
      have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hten : Ffun n v = b n * (n : ℂ) ^ (-s0) *
          (((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
           ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)) := by
        dsimp [Ffun]
        rw [if_neg hn0]
      have h2xpos : 0 < (2 * x) / (n : ℝ) := div_pos (by positivity) hnposR
      have hxxpos : 0 < x / (n : ℝ) := div_pos hx hnposR
      have hf1_norm : ‖((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ ((2 * x) / (n : ℝ)) ^ c / c := by
        have hnorm_num : ‖((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ =
            ((2 * x) / (n : ℝ)) ^ c := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos h2xpos (wf v)]
          congr 1
          dsimp [wf]
          simp
        have hnorm_den : c ≤ ‖wf v‖ := by
          have hre : (wf v).re = c := by dsimp [wf]; simp
          have := Complex.re_le_norm (wf v)
          linarith
        calc ‖((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
            = ‖((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ / ‖wf v‖ := norm_div _ _
          _ = ((2 * x) / (n : ℝ)) ^ c / ‖wf v‖ := by rw [hnorm_num]
          _ ≤ ((2 * x) / (n : ℝ)) ^ c / c :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg h2xpos.le c) (by linarith) hnorm_den
      have hf2_norm : ‖((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ (x / (n : ℝ)) ^ c / c := by
        have hnorm_num : ‖((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ =
            (x / (n : ℝ)) ^ c := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hxxpos (wf v)]
          congr 1
          dsimp [wf]
          simp
        have hnorm_den : c ≤ ‖wf v‖ := by
          have hre : (wf v).re = c := by dsimp [wf]; simp
          have := Complex.re_le_norm (wf v)
          linarith
        calc ‖((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
            = ‖((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))‖ / ‖wf v‖ := norm_div _ _
          _ = (x / (n : ℝ)) ^ c / ‖wf v‖ := by rw [hnorm_num]
          _ ≤ (x / (n : ℝ)) ^ c / c :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hxxpos.le c) (by linarith) hnorm_den
      have hcoeff : ‖b n‖ ≤ (Real.log (n : ℝ)) ^ k := by
        have hc0 := coeff_norm_le_x9v4 (m := m) χ hm10 hn1
        rw [← hk] at hc0
        exact hc0
      have hns : ‖(n : ℂ) ^ (-s0)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
        rw [hncast, Complex.norm_cpow_eq_rpow_re_of_pos hnposR (-s0)]
        congr 1
        dsimp [s0]
        simp
      have hsubnorm : ‖((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
            ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v)‖
          ≤ ((2 * x) / (n : ℝ)) ^ c / c + (x / (n : ℝ)) ^ c / c :=
        (norm_sub_le _ _).trans (add_le_add hf1_norm hf2_norm)
      have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k :=
        pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k
      have hns0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnposR.le _
      have hstep : ‖Ffun n v‖ ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (((2 * x) / (n : ℝ)) ^ c / c + (x / (n : ℝ)) ^ c / c) := by
        rw [hten, norm_mul, norm_mul, hns]
        apply mul_le_mul
        · exact mul_le_mul hcoeff (le_refl _) hns0 hcoeff0
        · exact hsubnorm
        · exact norm_nonneg _
        · exact mul_nonneg hcoeff0 hns0
      have hhalf1 := half_mul_div_rpow_x9v4 (y := 2 * x) (n := (n : ℝ)) (c := c)
        (by positivity) hnposR
      have hhalf2 := half_mul_div_rpow_x9v4 (y := x) (n := (n : ℝ)) (c := c) hx hnposR
      have hexp_eq : (1 / 2 : ℝ) + c = 1 + δ := by dsimp [δ]; ring
      rw [hexp_eq] at hhalf1 hhalf2
      have hcombine : (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
            (((2 * x) / (n : ℝ)) ^ c / c + (x / (n : ℝ)) ^ c / c)
          = Cfun n := by
        calc (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              (((2 * x) / (n : ℝ)) ^ c / c + (x / (n : ℝ)) ^ c / c)
            = (Real.log (n : ℝ)) ^ k *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 * x) / (n : ℝ)) ^ c) / c +
              (Real.log (n : ℝ)) ^ k *
                ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (x / (n : ℝ)) ^ c) / c := by ring
          _ = (Real.log (n : ℝ)) ^ k * ((2 * x) ^ c * (n : ℝ) ^ (-(1 + δ))) / c +
              (Real.log (n : ℝ)) ^ k * (x ^ c * (n : ℝ) ^ (-(1 + δ))) / c := by
                rw [hhalf1, hhalf2]
          _ = Kc * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 + δ))) := by
                dsimp [Kc]; ring
      exact hstep.trans (le_of_eq hcombine)
  have hpoint_summ : ∀ v : ℝ, Summable (fun n : ℕ => Ffun n v) := by
    intro v
    exact Summable.of_norm_bounded hC_summ (fun n => hF_bound n v)
  have hhas : HasSum (fun n : ℕ => ∫ v in (-T)..T, Ffun n v)
      (∫ v in (-T)..T, ∑' n : ℕ, Ffun n v) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => Cfun n) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (hF_cont n).aestronglyMeasurable
    · intro n
      filter_upwards with v hv
      exact hF_bound n v
    · filter_upwards with v hv
      exact hC_summ
    · exact intervalIntegrable_const
    · filter_upwards with v hv
      exact (hpoint_summ v).hasSum
  have htsum_int : (∑' n : ℕ, ∫ v in (-T)..T, Ffun n v)
      = ∫ v in (-T)..T, ∑' n : ℕ, Ffun n v := hhas.tsum_eq
  have hsum_point : ∀ v : ℝ, (∑' n : ℕ, Ffun n v) = G (s0 + wf v) * K (wf v) := by
    intro v
    have hw : wf v ≠ 0 := hw_ne v
    have hre : (s0 + wf v).re = 1 / 2 + c := by
      dsimp [s0, wf]
      simp
    have hRe_gt : 1 < (s0 + wf v).re := by rw [hre]; linarith
    have hGser : G (s0 + wf v) = ∑' n : ℕ, b n * (n : ℂ) ^ (-(s0 + wf v)) := by
      have h := G_eq_series_x9v4 χ hm10 hk hRe_gt
      simpa [G, b] using h
    have hK_eq : K (wf v) = (((2 * x : ℝ) : ℂ) ^ (wf v) - (x : ℂ) ^ (wf v)) / wf v := by
      dsimp [K]
      exact K_eq_x9v4 x (wf v) hw
    have hzero_ex : -(s0 + wf v) ≠ 0 := by
      intro h
      have h1 : (-(s0 + wf v)).re = 0 := by rw [h]; simp
      have h2 : (-(s0 + wf v)).re = -(1 / 2 + c) := by
        rw [Complex.neg_re, hre]
      linarith
    have hpt : ∀ n : ℕ, Ffun n v =
        ((((2 * x : ℝ) : ℂ) ^ (wf v) - (x : ℂ) ^ (wf v)) / wf v) *
          (b n * (n : ℂ) ^ (-(s0 + wf v))) := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        dsimp [Ffun]
        have hz : ((0 : ℕ) : ℂ) ^ (-(s0 + wf v)) = 0 := by
          simpa using (Complex.zero_cpow (x := -(s0 + wf v)) hzero_ex)
        rw [hz]
        ring
      · have hn1 : 1 ≤ n := by omega
        have hA := term_factor_x9v4 (x := 2 * x) (by positivity) hn1 (wf v) s0
        have hB := term_factor_x9v4 (x := x) hx hn1 (wf v) s0
        dsimp [Ffun]
        rw [if_neg hn0]
        have hA' : (n : ℂ) ^ (-s0) * ((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))
            = ((2 * x : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v)) := hA
        have hB' : (n : ℂ) ^ (-s0) * ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))
            = ((x : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v)) := hB
        calc b n * (n : ℂ) ^ (-s0) *
              (((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v) -
               ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v) / wf v))
            = b n * ((n : ℂ) ^ (-s0) * ((((2 * x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))) / wf v -
              b n * ((n : ℂ) ^ (-s0) * ((((x) / (n : ℝ) : ℝ) : ℂ) ^ (wf v))) / wf v := by ring
          _ = b n * (((2 * x : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v))) / wf v -
              b n * (((x : ℝ) : ℂ) ^ (wf v) * (n : ℂ) ^ (-(s0 + wf v))) / wf v := by
                rw [hA', hB']
          _ = ((((2 * x : ℝ) : ℂ) ^ (wf v) - (x : ℂ) ^ (wf v)) / wf v) *
                (b n * (n : ℂ) ^ (-(s0 + wf v))) := by ring
    calc (∑' n : ℕ, Ffun n v)
        = ∑' n : ℕ, ((((2 * x : ℝ) : ℂ) ^ (wf v) - (x : ℂ) ^ (wf v)) / wf v) *
            (b n * (n : ℂ) ^ (-(s0 + wf v))) := by
          apply tsum_congr
          intro n
          exact hpt n
      _ = ((((2 * x : ℝ) : ℂ) ^ (wf v) - (x : ℂ) ^ (wf v)) / wf v) *
            (∑' n : ℕ, b n * (n : ℂ) ^ (-(s0 + wf v))) := by
          rw [tsum_mul_left]
      _ = K (wf v) * G (s0 + wf v) := by
          rw [← hGser, hK_eq]
      _ = G (s0 + wf v) * K (wf v) := by ring
  have hLHS_eq : (∑' n : ℕ, b n * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ))))
      = (1 / (2 * π) : ℂ) * (∑' n : ℕ, ∫ v in (-T)..T, Ffun n v) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    exact hterm n
  have hJ_summ : Summable (fun n : ℕ => b n * (n : ℂ) ^ (-s0) *
        (J ((2 * x) / (n : ℝ)) - J (x / (n : ℝ)))) := by
    have hint_norm_le : ∀ n : ℕ, ‖∫ v in (-T)..T, Ffun n v‖ ≤ Cfun n * |T - (-T)| := by
      intro n
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun v _ => hF_bound n v)
    have hint_summ : Summable (fun n : ℕ => ∫ v in (-T)..T, Ffun n v) := by
      refine Summable.of_norm_bounded (g := fun n => Cfun n * |T - (-T)|) ?_ hint_norm_le
      have h := hC_summ.mul_left |T - (-T)|
      simpa [mul_comm] using h
    have hs := hint_summ.mul_left (1 / (2 * π) : ℂ)
    exact hs.congr (fun n => (hterm n).symm)
  refine ⟨hJ_summ, ?_⟩
  rw [hLHS_eq, htsum_int]
  congr 1
  apply intervalIntegral.integral_congr
  intro v _
  exact hsum_point v

set_option maxHeartbeats 1200000 in
theorem fj0_pointwise_all_x9v4 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → χ ≠ 1 →
      |t| ≤ 3 * T0cut N A lam →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * (Real.log N * (∫ v in Set.Ioc (-(N : ℝ)) N,
            ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) + 1) := by
  intro c1 c2 c3
  obtain ⟨N1, hN1ge, hsize⟩ := hyp2_sizes_x9v4 c1 c2 c3
  obtain ⟨Nerr, hNerr9, herr⟩ := error_sum_bound_c'_x9v4
  have h7 : Lemma7 := zhan_lemma7_leaf
  unfold Lemma7 at h7
  obtain ⟨Kraw, hKraw⟩ := h7 (1 / 40) (by norm_num)
  let K7 : ℝ := max Kraw 1
  have hK7_nonneg : 0 ≤ K7 := by
    dsimp [K7]
    have := le_max_right Kraw 1
    linarith
  have hK7_pos : 0 < K7 := by
    dsimp [K7]
    have := le_max_right Kraw 1
    linarith
  have hK7_raw_le : Kraw ≤ K7 := le_max_left _ _
  let Cst : ℝ := (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
    (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40)
  have hCst_pos : 0 < Cst := by
    dsimp [Cst]
    have h1 : 0 < 2 * K7 / Real.pi :=
      div_pos (mul_pos (by norm_num) hK7_pos) Real.pi_pos
    have he : 0 < Real.exp (1 / 2) := Real.exp_pos _
    have h2 : 0 < (2 : ℝ) ^ 20 := by positivity
    have h3 : 0 < (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  obtain ⟨Xhor, hXhor_exp, hXhor⟩ :=
    exists_log_rpow_le_mul_rpow_x9v4 (|c1| * ((1 / 4 : ℝ) + 1 / 40)) (2 / 15 : ℝ)
      (1 / Cst) (by norm_num) (by positivity)
  let N0 : ℝ := max (max (max N1 Nerr) Xhor) 9
  refine ⟨8450, N0, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hχ ht
  have hN9R : (9 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hN1le : N1 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hNerrle : Nerr ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hN
  have hXhorle : Xhor ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN9 : 9 ≤ N := by exact_mod_cast hN9R
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hL2, hq_le, h2q, hT0⟩ := hsize N A lam q hN1le hH
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hH.2.2.1
  have hLpos : 0 < Real.log (N : ℝ) := by linarith
  have hLnonneg : 0 ≤ Real.log (N : ℝ) := by linarith
  let k : ℕ := if j.val = 0 then 1 else 0
  have hk_le : k ≤ 1 := by
    dsimp [k]
    split_ifs <;> norm_num
  have hk_m : k = if j.val + 1 = 1 then 1 else 0 := by
    dsimp [k]
    by_cases h0 : j.val = 0
    · have h1 : j.val + 1 = 1 := by omega
      simp [h0, h1]
    · have h1 : j.val + 1 ≠ 1 := by omega
      simp [h0, h1]
  have hm10 : j.val + 1 ≤ 10 := by omega
  have hx1 : (1 / 2 : ℝ) ≤ Nv j := hC.1 j
  have hx2 : Nv j ≤ (2 : ℝ) ^ 19 * (N : ℝ) := Nv_le_pt_x9v4 hC j
  have hI0 : 0 ≤ ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
      ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
        (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|) :=
    MeasureTheory.integral_nonneg (fun v => by positivity)
  by_cases hxlt : Nv j < 1
  · have hsmall := small_x_x9v4 j.val (Nv j) q χ t hj hx1 hxlt
    refine le_trans hsmall ?_
    have hI0' : 0 ≤ ∫ v in Set.Ioc (-(N : ℝ)) N,
        ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
          (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|) :=
      MeasureTheory.integral_nonneg (fun v => by positivity)
    have hmul := mul_nonneg hLnonneg hI0'
    nlinarith
  · have hxge : (1 : ℝ) ≤ Nv j := le_of_not_gt hxlt
    have hxpos : 0 < Nv j := by linarith
    let cc : ℝ := (1 / 2 : ℝ) + 1 / (2 * Real.log N)
    have hcc_pos : 0 < cc := by
      dsimp [cc]
      have h1 : 0 < 1 / (2 * Real.log (N : ℝ)) := by positivity
      linarith
    have hcc_half : (1 / 2 : ℝ) < cc := by
      dsimp [cc]
      have h1 : 0 < 1 / (2 * Real.log (N : ℝ)) := by positivity
      linarith
    have hdecay : (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
          (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
          (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
          (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1 := by
      have hlog := hXhor (N : ℝ) hXhorle
      have hNpow_nonneg : 0 ≤ (N : ℝ) ^ (-(2 / 15 : ℝ)) := Real.rpow_nonneg hNpos.le _
      have hmul := mul_le_mul_of_nonneg_right hlog hNpow_nonneg
      have hcombine : (N : ℝ) ^ (2 / 15 : ℝ) * (N : ℝ) ^ (-(2 / 15 : ℝ)) = 1 := by
        rw [← Real.rpow_add hNpos]
        norm_num
      have hstep : (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
            (N : ℝ) ^ (-(2 / 15 : ℝ)) ≤ 1 / Cst := by
        calc (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ (-(2 / 15 : ℝ))
            ≤ ((1 / Cst) * (N : ℝ) ^ (2 / 15 : ℝ)) * (N : ℝ) ^ (-(2 / 15 : ℝ)) := hmul
          _ = (1 / Cst) * ((N : ℝ) ^ (2 / 15 : ℝ) * (N : ℝ) ^ (-(2 / 15 : ℝ))) := by ring
          _ = 1 / Cst := by rw [hcombine, mul_one]
      calc (2 * K7 / Real.pi) * Real.exp (1 / 2) * (2 : ℝ) ^ 20 *
              (2 : ℝ) ^ ((1 : ℝ) / 4 + 1 / 40) *
              (Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ (-(2 / 15 : ℝ))
          = Cst * ((Real.log (N : ℝ)) ^ (|c1| * ((1 / 4 : ℝ) + 1 / 40)) *
              (N : ℝ) ^ (-(2 / 15 : ℝ))) := by
              dsimp [Cst]; ring
        _ ≤ Cst * (1 / Cst) := mul_le_mul_of_nonneg_left hstep hCst_pos.le
        _ = 1 := by field_simp [ne_of_gt hCst_pos]
    have hK7bound : ∀ (σ τ T : ℝ), (1 / 2 : ℝ) ≤ σ →
        σ ≤ 1 + 1 / Real.log ((q : ℝ) * T) → 2 ≤ |τ| → |τ| ≤ T →
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((σ : ℝ) : ℂ) + ((τ : ℝ) : ℂ) * Complex.I)‖
          ≤ K7 * (((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40)) := by
      intro σ τ T hσ1 hσ2 hτ2 hτT
      have hTpos : 0 < T := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans hτ2 hτT)
      have h := hKraw q χ σ τ T k hk_le hσ1 hσ2 hτ2 hτT
      have hpow_nonneg : 0 ≤ ((q : ℝ) * T) ^ ((1 - σ) / 2 + 1 / 40) :=
        Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg q) hTpos.le) _
      exact h.trans (mul_le_mul_of_nonneg_right hK7_raw_le hpow_nonneg)
    have ht_half : |t| ≤ (N : ℝ) / 2 := by
      have h3 : 3 * T0cut N A lam ≤ (N : ℝ) / 2 := by linarith
      exact ht.trans h3
    have hhoriz := horizontal_bound_x9v4 (q := q) χ hχ hk_le (N := N) (x := Nv j) (t := t)
      (c := cc) (A := |c1|) hN9 hx1 hx2 ht_half rfl hL2 hq1 h2q hq_le K7 hK7_nonneg hK7bound hdecay
    have hcontour := contour_shift_diff_x9v4 (q := q) χ hχ (k := k) hk_le (x := Nv j)
      (t := t) (c := cc) (T := (N : ℝ)) hxpos hcc_pos hNpos
    let Gf : ℂ → ℂ := fun z => (-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ) z
    let Kf : ℂ → ℂ := fun w => dslope (fun z : ℂ => ((2 * (Nv j) : ℝ) : ℂ) ^ z - (Nv j : ℂ) ^ z) 0 w
    let sf : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
    let Vc : ℂ := (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
      Gf (sf + ((cc : ℂ) + (v : ℂ) * Complex.I)) * Kf ((cc : ℂ) + (v : ℂ) * Complex.I))
    let V0 : ℂ := (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
      Gf (sf + ((v : ℂ) * Complex.I)) * Kf ((v : ℂ) * Complex.I))
    have hraw : ‖((1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
          Gf (sf + ((cc : ℂ) + (v : ℂ) * Complex.I)) * Kf ((cc : ℂ) + (v : ℂ) * Complex.I))
        - (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
          Gf (sf + ((v : ℂ) * Complex.I)) * Kf ((v : ℂ) * Complex.I)))‖ ≤ 1 := by
      have h := hcontour.trans hhoriz
      simpa [Gf, Kf, sf] using h
    have hVdiff : ‖Vc - V0‖ ≤ 1 := by
      simpa [Vc, V0] using hraw
    let b : ℕ → ℂ := fun n => aj (j.val + 1) n * χ n
    let J : ℝ → ℂ := fun y => (1 / (2 * π) : ℂ) *
      ∫ v in (-(N : ℝ))..(N : ℝ), (y : ℂ) ^ ((cc : ℂ) + (v : ℂ) * Complex.I) /
        ((cc : ℂ) + (v : ℂ) * Complex.I)
    let Hind : ℝ → ℂ := fun y => if (1 : ℝ) ≤ y then (1 : ℂ) else 0
    let Jterm : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-sf) *
      (J ((2 * (Nv j)) / (n : ℝ)) - J ((Nv j) / (n : ℝ)))
    let Rterm : ℕ → ℂ := fun n => b n * (n : ℂ) ^ (-sf) *
      ((Hind ((2 * (Nv j)) / (n : ℝ)) - J ((2 * (Nv j)) / (n : ℝ))) -
       (Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ))))
    have hper := perron_J_tsum_x9v4 (q := q) χ hχ hm10 hk_m (x := Nv j) (t := t)
      (c := cc) (T := (N : ℝ)) hxpos hcc_half hNpos
    dsimp only at hper
    obtain ⟨hJ_summ_raw, hJ_eq_raw⟩ := hper
    have hJ_summ : Summable Jterm := by
      simpa [Jterm, b, J, sf] using hJ_summ_raw
    have hJ_eq : (∑' n : ℕ, Jterm n) = Vc := by
      have h := hJ_eq_raw
      simpa [Vc, Gf, Kf, sf, J, b, Jterm] using h
    have hV0_eq : V0 = (1 / (2 * π) : ℂ) * (∫ v in (-(N : ℝ))..(N : ℝ),
        ((-1 : ℂ) ^ k * iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)) *
        dslope (fun z : ℂ => ((2 * (Nv j) : ℝ) : ℂ) ^ z - (Nv j : ℂ) ^ z) 0
          ((v : ℂ) * Complex.I)) := by
      dsimp [V0, Gf, Kf, sf]
      congr 1
      apply intervalIntegral.integral_congr
      intro v _
      have harg : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + (v : ℂ) * Complex.I
          = ((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      beta_reduce
      rw [harg]
    have hV0sq := V0_sq_bound_x9v4 (N := N) (x := Nv j) (t := t) (by omega) χ hχ hk_le hx1
    have hV0sq' : ‖V0‖ ^ 2 ≤ 64 * Real.log (N : ℝ) *
        (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) := by
      rw [hV0_eq]
      exact hV0sq
    have hLI_nonneg : 0 ≤ Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) :=
      mul_nonneg hLnonneg hI0
    have hV0sq'' : ‖V0‖ ^ 2 ≤ 64 * (Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|))) := by
      have h := hV0sq'
      have heq : 64 * Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|))
          = 64 * (Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
          ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
            (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|))) := by ring
      rwa [heq] at h
    have hV0le : ‖V0‖ ≤ 8 * Real.sqrt (Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|))) := by
      let X : ℝ := Real.log (N : ℝ) * (∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|))
      change ‖V0‖ ≤ 8 * Real.sqrt X
      have hX0 : 0 ≤ X := hLI_nonneg
      have hsq : ‖V0‖ ^ 2 ≤ (8 * Real.sqrt X) ^ 2 := by
        have h1 : (8 * Real.sqrt X) ^ 2 = 64 * X := by
          rw [mul_pow, Real.sq_sqrt hX0]
          norm_num
        rwa [h1]
      have h3 := Real.sqrt_le_sqrt hsq
      have h4 : Real.sqrt (‖V0‖ ^ 2) = ‖V0‖ := Real.sqrt_sq (norm_nonneg _)
      have h5 : Real.sqrt ((8 * Real.sqrt X) ^ 2) = 8 * Real.sqrt X :=
        Real.sqrt_sq (by positivity)
      rwa [h4, h5] at h3
    let Lx : ℝ := Real.log (N : ℝ)
    let Ix : ℝ := ∫ v in Set.Ioc (-(N : ℝ)) (N : ℝ),
        ‖iteratedDeriv k (DirichletCharacter.LFunction χ)
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)
    have hLx_nn : 0 ≤ Lx := hLnonneg
    have hIx_nn : 0 ≤ Ix := hI0
    have hV0le' : ‖V0‖ ≤ 8 * Real.sqrt (Lx * Ix) := hV0le
    have hVc : ‖Vc‖ ≤ 8 * Real.sqrt (Lx * Ix) + 1 := by
      have hEq : Vc = V0 + (Vc - V0) := by ring
      calc ‖Vc‖ = ‖V0 + (Vc - V0)‖ := congrArg norm hEq
        _ ≤ ‖V0‖ + ‖Vc - V0‖ := norm_add_le _ _
        _ ≤ 8 * Real.sqrt (Lx * Ix) + 1 := add_le_add hV0le' hVdiff
    have h2xle : 2 * Nv j ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have hb : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
      rw [hb]
      nlinarith [hx2]
    have hxle20 : Nv j ≤ (2 : ℝ) ^ 20 * (N : ℝ) := by
      have hb : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
      rw [hb]
      nlinarith [hx2, hNpos]
    obtain ⟨hsum2_raw, hbound2_raw⟩ := herr N k hNerrle hk_le (2 * Nv j) (by linarith) h2xle
    obtain ⟨hsumx_raw, hboundx_raw⟩ := herr N k hNerrle hk_le (Nv j) hx1 hxle20
    let e2 : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if (2 * Nv j) / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
       else 2 * ((2 * Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
         min 1 (1 / ((N : ℝ) * |Real.log ((2 * Nv j) / (n : ℝ))|)))
    let ex : ℕ → ℝ := fun n => (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (if (Nv j) / (n : ℝ) = 1 then 1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
       else 2 * ((Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
         min 1 (1 / ((N : ℝ) * |Real.log ((Nv j) / (n : ℝ))|)))
    have hsum2 : Summable e2 := by simpa [e2] using hsum2_raw
    have hsumx : Summable ex := by simpa [ex] using hsumx_raw
    have hbound2 : (∑' n : ℕ, e2 n) ≤ 32 := by simpa [e2] using hbound2_raw
    have hboundx : (∑' n : ℕ, ex n) ≤ 32 := by simpa [ex] using hboundx_raw
    have hR_bound : ∀ n : ℕ, ‖Rterm n‖ ≤ e2 n + ex n := by
      intro n
      by_cases hn0 : n = 0
      · subst n
        have hR0 : Rterm 0 = 0 := by
          dsimp [Rterm, Hind]
          norm_num
        have he20 : e2 0 = 0 := by
          have hz : (((0 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
            simpa using Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num)
          have hlog0 : Real.log (((0 : ℕ)) : ℝ) = 0 := by simp
          dsimp [e2]
          rw [hlog0, hz]
          ring
        have hex0 : ex 0 = 0 := by
          have hz : (((0 : ℕ)) : ℝ) ^ (-(1 / 2 : ℝ)) = 0 := by
            simpa using Real.zero_rpow (x := -(1 / 2 : ℝ)) (by norm_num)
          have hlog0 : Real.log (((0 : ℕ)) : ℝ) = 0 := by simp
          dsimp [ex]
          rw [hlog0, hz]
          ring
        rw [hR0, he20, hex0, norm_zero]
        norm_num
      · have hn1 : 1 ≤ n := by omega
        have hnposR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        have hbnd2 : ‖Hind ((2 * Nv j) / (n : ℝ)) - J ((2 * Nv j) / (n : ℝ))‖ ≤
            (if (2 * Nv j) / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * ((2 * Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log ((2 * Nv j) / (n : ℝ))|))) := by
          have h := perron_single_leaf_pt_x9v4 cc (N : ℝ) ((2 * Nv j) / (n : ℝ))
            hcc_pos hNpos (div_pos (by linarith) hnposR)
          simpa [Hind, J, cc] using h
        have hbndx : ‖Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ))‖ ≤
            (if (Nv j) / (n : ℝ) = 1 then
              1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
             else 2 * ((Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
               min 1 (1 / ((N : ℝ) * |Real.log ((Nv j) / (n : ℝ))|))) := by
          have h := perron_single_leaf_pt_x9v4 cc (N : ℝ) ((Nv j) / (n : ℝ))
            hcc_pos hNpos (div_pos hxpos hnposR)
          simpa [Hind, J, cc] using h
        have hcoeff : ‖b n‖ ≤ (Real.log (n : ℝ)) ^ k := by
          have hc0 := coeff_norm_le_x9v4 (m := j.val + 1) χ hm10 hn1
          rw [← hk_m] at hc0
          exact hc0
        have hns : ‖(n : ℂ) ^ (-sf)‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have hncast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
          rw [hncast, Complex.norm_cpow_eq_rpow_re_of_pos hnposR (-sf)]
          congr 1
          dsimp [sf]
          simp
        have hcoeff0 : 0 ≤ (Real.log (n : ℝ)) ^ k :=
          pow_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) k
        have hns0 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnposR.le _
        have hsub : ‖(Hind ((2 * Nv j) / (n : ℝ)) - J ((2 * Nv j) / (n : ℝ))) -
              (Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ)))‖
            ≤ ((if (2 * Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((2 * Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((2 * Nv j) / (n : ℝ))|))) +
               (if (Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((Nv j) / (n : ℝ))|)))) :=
          (norm_sub_le _ _).trans (add_le_add hbnd2 hbndx)
        have hR_norm : ‖Rterm n‖ = ‖b n‖ * ‖(n : ℂ) ^ (-sf)‖ *
            ‖(Hind ((2 * Nv j) / (n : ℝ)) - J ((2 * Nv j) / (n : ℝ))) -
              (Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ)))‖ := by
          dsimp [Rterm]
          rw [norm_mul, norm_mul]
        rw [hR_norm, hns]
        have htmp : ‖b n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ‖(Hind ((2 * Nv j) / (n : ℝ)) - J ((2 * Nv j) / (n : ℝ))) -
                (Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ)))‖
            ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((if (2 * Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((2 * Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((2 * Nv j) / (n : ℝ))|))) +
               (if (Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((Nv j) / (n : ℝ))|)))) := by
          apply mul_le_mul
          · exact mul_le_mul hcoeff (le_refl _) hns0 hcoeff0
          · exact hsub
          · exact norm_nonneg _
          · exact mul_nonneg hcoeff0 hns0
        calc ‖b n‖ * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ‖(Hind ((2 * Nv j) / (n : ℝ)) - J ((2 * Nv j) / (n : ℝ))) -
                (Hind ((Nv j) / (n : ℝ)) - J ((Nv j) / (n : ℝ)))‖
            ≤ (Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((if (2 * Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((2 * Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((2 * Nv j) / (n : ℝ))|))) +
               (if (Nv j) / (n : ℝ) = 1 then
                1 / 2 + ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) / (N : ℝ)
               else 2 * ((Nv j) / (n : ℝ)) ^ ((1 / 2 : ℝ) + 1 / (2 * Real.log N)) *
                 min 1 (1 / ((N : ℝ) * |Real.log ((Nv j) / (n : ℝ))|)))) := htmp
          _ = e2 n + ex n := by dsimp [e2, ex]; ring
    have hR_summ : Summable Rterm := by
      refine Summable.of_norm_bounded (g := fun n => e2 n + ex n) ?_ hR_bound
      exact hsum2.add hsumx
    have hR_tsum_bound : ‖∑' n : ℕ, Rterm n‖ ≤ 64 := by
      have h1 := norm_tsum_le_tsum_norm hR_summ.norm
      have h2 := hR_summ.norm.tsum_le_tsum hR_bound (hsum2.add hsumx)
      have h3 : (∑' n : ℕ, (e2 n + ex n)) = (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) :=
        hsum2.tsum_add hsumx
      have h4 : (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) ≤ 64 := by linarith
      calc ‖∑' n : ℕ, Rterm n‖ ≤ ∑' n : ℕ, ‖Rterm n‖ := h1
        _ ≤ ∑' n : ℕ, (e2 n + ex n) := h2
        _ = (∑' n : ℕ, e2 n) + (∑' n : ℕ, ex n) := h3
        _ ≤ 64 := h4
    have hfj_eq_tsum := fj_eq_tsum_Hdiff_x9v4 (j.val + 1) (Nv j) hxpos.le χ sf
    have hfj_split : fj (j.val + 1) (Nv j) χ sf = ∑' n : ℕ, (Jterm n + Rterm n) := by
      rw [hfj_eq_tsum]
      apply tsum_congr
      intro n
      dsimp [Jterm, Rterm, b, Hind]
      ring
    have hfj_eq : fj (j.val + 1) (Nv j) χ sf = Vc + (∑' n : ℕ, Rterm n) := by
      rw [hfj_split, hJ_summ.tsum_add hR_summ, hJ_eq]
    have hfj_norm : ‖fj (j.val + 1) (Nv j) χ sf‖ ≤ 8 * Real.sqrt (Lx * Ix) + 65 := by
      calc ‖fj (j.val + 1) (Nv j) χ sf‖ = ‖Vc + ∑' n : ℕ, Rterm n‖ := by rw [hfj_eq]
        _ ≤ ‖Vc‖ + ‖∑' n : ℕ, Rterm n‖ := norm_add_le _ _
        _ ≤ (8 * Real.sqrt (Lx * Ix) + 1) + 64 := add_le_add hVc hR_tsum_bound
        _ = 8 * Real.sqrt (Lx * Ix) + 65 := by ring
    have hX_nonneg : 0 ≤ Lx * Ix := mul_nonneg hLx_nn hIx_nn
    have hsq_le : ‖fj (j.val + 1) (Nv j) χ sf‖ ^ 2 ≤ (8 * Real.sqrt (Lx * Ix) + 65) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hfj_norm 2
    have hsq_bound : (8 * Real.sqrt (Lx * Ix) + 65) ^ 2 ≤ 8450 * (Lx * Ix + 1) := by
      have hsq1 : (8 * Real.sqrt (Lx * Ix) + 65) ^ 2 ≤
          2 * (8 * Real.sqrt (Lx * Ix)) ^ 2 + 2 * (65 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (8 * Real.sqrt (Lx * Ix) - 65)]
      have hsq2 : (8 * Real.sqrt (Lx * Ix)) ^ 2 = 64 * (Lx * Ix) := by
        rw [mul_pow, Real.sq_sqrt hX_nonneg]
        norm_num
      nlinarith [hsq1, hsq2, hX_nonneg]
    have hfinal : ‖fj (j.val + 1) (Nv j) χ sf‖ ^ 2 ≤ 8450 * (Lx * Ix + 1) :=
      hsq_le.trans hsq_bound
    simpa [Lx, Ix, sf, k] using hfinal

end

end LeanLab.Zhan1991
