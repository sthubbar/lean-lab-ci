/-
Split of `fj0_pointwise_leaf_S9` into five leaves following the pointwise route:
the Perron formula for one dyadic block at `c = 1/2 + 1/log N` with the shift of the
`w`-integral to `Re w = 0` and the horizontal-side error bounded by the hybrid convexity
bound (two leaves, one for the coefficient `log n` and derivative `L'`, one for the
coefficient `1` and `L`), Cauchy-Schwarz in `v` against the weight `1 + |v|`, the weighted
`L^2` bound for the dyadic Perron kernel, and the elementary small dyadic block.
The assembly `fj0_pointwise_leaf_S9_split` is proved from the leaves with no `sorry`.
-/
import LeanLab.Zhan1991.SPLIT_fj0_moment_S9
import LeanLab.Zhan1991.SPLIT_fj0_pointwise_leaf_S9_helpersB_z4m7

namespace LeanLab.Zhan1991
open Finset Real MeasureTheory

noncomputable section

/-- The dyadic Perron kernel `K_x(v)` written as a parameter integral so that it is continuous
at `v = 0` (the removable value there is `log (2x) - log x = log 2`). -/
private lemma kernel_continuous_S9 (x : ℝ) (hx : 1 ≤ x) :
    Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hb1 : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  have ha1 : 0 < ⌊2 * x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have ha' : ((⌊2 * x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha1.ne'
  have hb' : ((⌊x⌋₊ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hb1.ne'
  have h1 : Continuous (fun p : ℝ × ℝ =>
      ((⌊2 * x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊2 * x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl ha')
  have h2 : Continuous (fun p : ℝ × ℝ =>
      ((⌊x⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) *
        Complex.log ((⌊x⌋₊ : ℕ) : ℂ)) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hb')
  exact h1.sub h2

/-- LEAF: Perron's formula for the dyadic block `f_1` with coefficient `log n`, at
`c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L'`. -/
theorem fj0_perron_shift_log_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → j.val = 0 →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  intro c1 c2 c3
  obtain ⟨K, N₀, hK⟩ := perron_shift_linear_z4m7 c1 c2 c3
  refine ⟨K, N₀, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hj0 hχ ht hx
  exact hK N A lam q Nv j χ t hN hH hC hj hχ ht hx

/-- LEAF: Perron's formula for the dyadic block `f_j` with coefficient `1` (`1 ≤ j.val < 10`),
at `c = 1/2 + 1/log N`, then the shift of the `w`-integral to `Re w = 0` truncated at
`Im w = ±N`, the horizontal sides bounded by the hybrid convexity bound, leaving the
explicit kernel integral against `L`. -/
theorem fj0_perron_shift_const_leaf_S9 : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → 1 ≤ j.val →
      χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → 1 ≤ Nv j →
      ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖
        ≤ K * (1 + ‖∫ v in Set.Ioc (-(N : ℝ)) N,
            (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
            iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
              (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖) := by
  intro c1 c2 c3
  obtain ⟨K, N₀, hK⟩ := perron_shift_linear_z4m7 c1 c2 c3
  refine ⟨K, N₀, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hC hj hjpos hχ ht hx
  exact hK N A lam q Nv j χ t hN hH hC hj hχ ht hx

/-- LEAF: Cauchy-Schwarz in `v` against the weight `1 + |v|`: for continuous complex functions
`F` and `G` on the bounded interval, `‖∫ F G‖² ≤ (∫ ‖F‖² (1+|v|)) (∫ ‖G‖² / (1+|v|))`. -/
theorem fj0_cauchy_schwarz_leaf_S9 (N : ℝ) (F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ^ 2
      ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
        * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
  
  by_cases hN : 0 ≤ N
  · set μ : Measure ℝ := volume.restrict (Set.Ioc (-N) N) with hμ
    have hfin : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc (-N) N)))
    set w : ℝ → ℝ := fun v => 1 + |v| with hw
    have hw1 : ∀ v, (1 : ℝ) ≤ w v := fun v => by
      simp only [hw]; linarith [abs_nonneg v]
    have hwpos : ∀ v, 0 < w v := fun v => lt_of_lt_of_le zero_lt_one (hw1 v)
    set a : ℝ → ℝ := fun v => ‖F v‖ * Real.sqrt (w v) with ha
    set b : ℝ → ℝ := fun v => ‖G v‖ / Real.sqrt (w v) with hb
    have hwcont : Continuous w := by
      simp only [hw]; fun_prop
    have hscont : Continuous (fun v => Real.sqrt (w v)) :=
      Real.continuous_sqrt.comp hwcont
    have hacont : Continuous a := (Continuous.norm hF).mul hscont
    have hbcont : Continuous b := (Continuous.norm hG).div hscont (fun v => by
      have : 0 < w v := hwpos v
      positivity)
    obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
      hF.continuousOn
    obtain ⟨CG, hCG⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
      hG.continuousOn
    have hCa : ∀ᵐ v ∂μ, ‖a v‖ ≤ max CF 0 * Real.sqrt (1 + N) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hvI : v ∈ Set.Icc (-N) N := ⟨le_of_lt hv.1, hv.2⟩
      have habs : |v| ≤ N := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      have hFv : ‖F v‖ ≤ max CF 0 := le_trans (hCF v hvI) (le_max_left _ _)
      have hsq : Real.sqrt (w v) ≤ Real.sqrt (1 + N) := by
        apply Real.sqrt_le_sqrt
        simp only [hw]; linarith
      have hF0 : (0 : ℝ) ≤ max CF 0 := le_max_right _ _
      have ha0 : 0 ≤ a v := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      have hnorm : ‖a v‖ = a v := Real.norm_of_nonneg ha0
      rw [hnorm]
      exact mul_le_mul hFv hsq (Real.sqrt_nonneg _) hF0
    have hCb : ∀ᵐ v ∂μ, ‖b v‖ ≤ max CG 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hvI : v ∈ Set.Icc (-N) N := ⟨le_of_lt hv.1, hv.2⟩
      have hGv : ‖G v‖ ≤ max CG 0 := le_trans (hCG v hvI) (le_max_left _ _)
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (w v) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (hw1 v)
      have hG0 : (0 : ℝ) ≤ max CG 0 := le_max_right _ _
      have hb0 : 0 ≤ b v := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg hb0]
      have hb_val : b v = ‖G v‖ / Real.sqrt (w v) := by simp only [hb]
      rw [hb_val]
      exact (div_le_self (norm_nonneg _) hsq1).trans hGv
    have hma : MemLp a (ENNReal.ofReal 2) μ :=
      MemLp.of_bound hacont.aestronglyMeasurable _ hCa
    have hmb : MemLp b (ENNReal.ofReal 2) μ :=
      MemLp.of_bound hbcont.aestronglyMeasurable _ hCb
    have hHolder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
      (p := 2) (q := 2) Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun v => by
        have : 0 ≤ a v := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        simpa using this)
      (Filter.Eventually.of_forall fun v => by
        have : 0 ≤ b v := div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
        simpa using this)
      hma hmb
    have hpoint : ∀ v, a v * b v = ‖F v‖ * ‖G v‖ := by
      intro v
      simp only [ha, hb]
      have hs : Real.sqrt (w v) ≠ 0 := by
        have := hwpos v
        positivity
      field_simp
    have hsqA : ∀ v, a v ^ (2 : ℝ) = ‖F v‖ ^ 2 * (1 + |v|) := by
      intro v
      rw [Real.rpow_two]
      simp only [ha, hw]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsqB : ∀ v, b v ^ (2 : ℝ) = ‖G v‖ ^ 2 / (1 + |v|) := by
      intro v
      rw [Real.rpow_two]
      simp only [hb, hw]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hmeasure_eq : (∫ v, a v * b v ∂μ) = ∫ v in Set.Ioc (-N) N, ‖F v‖ * ‖G v‖ := by
      refine integral_congr_ae ?_
      exact Filter.Eventually.of_forall hpoint
    have hAeq : (∫ v, a v ^ (2 : ℝ) ∂μ) =
        ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) := by
      refine integral_congr_ae ?_
      exact Filter.Eventually.of_forall hsqA
    have hBeq : (∫ v, b v ^ (2 : ℝ) ∂μ) =
        ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) := by
      refine integral_congr_ae ?_
      exact Filter.Eventually.of_forall hsqB
    have hA0 : 0 ≤ ∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|) :=
      integral_nonneg (fun v => by positivity)
    have hB0 : 0 ≤ ∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|) :=
      integral_nonneg (fun v => by positivity)
    have hnorm_le : ‖∫ v in Set.Ioc (-N) N, F v * G v‖ ≤
        (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|)) ^ (1 / 2 : ℝ) *
        (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) ^ (1 / 2 : ℝ) := by
      have h1 : ‖∫ v in Set.Ioc (-N) N, F v * G v‖
          ≤ ∫ v in Set.Ioc (-N) N, ‖F v * G v‖ := norm_integral_le_integral_norm _
      have h2 : (∫ v in Set.Ioc (-N) N, ‖F v * G v‖)
          = ∫ v in Set.Ioc (-N) N, ‖F v‖ * ‖G v‖ := by
        refine integral_congr_ae ?_
        exact Filter.Eventually.of_forall fun v => norm_mul (F v) (G v)
      have h3 : (∫ v in Set.Ioc (-N) N, ‖F v‖ * ‖G v‖)
          = ∫ v, a v * b v ∂μ := hmeasure_eq.symm
      have h4 : (∫ v, a v * b v ∂μ) ≤
          (∫ v, a v ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫ v, b v ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
        simpa using hHolder
      rw [hAeq, hBeq] at h4
      exact le_trans h1 (by rw [h2, h3]; exact h4)
    have hrhs0 : 0 ≤ (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|)) ^ (1 / 2 : ℝ) *
        (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) ^ (1 / 2 : ℝ) := by
      apply mul_nonneg (Real.rpow_nonneg hA0 _) (Real.rpow_nonneg hB0 _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hfinal : ((∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|)) ^ (1 / 2 : ℝ) *
        (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) ^ (1 / 2 : ℝ)) ^ 2
        = (∫ v in Set.Ioc (-N) N, ‖F v‖ ^ 2 * (1 + |v|))
          * (∫ v in Set.Ioc (-N) N, ‖G v‖ ^ 2 / (1 + |v|)) := by
      rw [mul_pow]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hA0]
        norm_num
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hB0]
        norm_num
    rw [hfinal] at hsq
    exact hsq
  · have hempty : Set.Ioc (-N) N = ∅ := by
      ext v; simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]; intro h; linarith
    simp [hempty]


private lemma nat_cpow_I_mul_eq_exp_q9t3 (n : ℕ) (hn : 1 ≤ n) (v : ℝ) :
    ((n : ℂ) ^ (Complex.I * (v : ℂ)))
      = Complex.exp (Complex.I * ((Real.log n * v : ℝ) : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hn0]
  congr 1
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := Complex.natCast_log.symm
  rw [hlog]
  push_cast
  ring

private lemma hasDerivAt_nat_cpow_I_mul_q9t3 (n : ℕ) (hn : 1 ≤ n) (v u : ℝ) :
    HasDerivAt (fun u : ℝ => ((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ))))
      (((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ))) * Complex.log (n : ℂ) * (Complex.I * (v : ℂ))) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hfun : (fun u : ℝ => ((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ))))
      = fun u : ℝ => Complex.exp (Complex.log (n : ℂ) * (Complex.I * ((u * v : ℝ) : ℂ))) := by
    funext u; exact Complex.cpow_def_of_ne_zero hn0 _
  have h1 : HasDerivAt (fun u : ℝ => (u * v : ℝ)) v u := by
    simpa using (hasDerivAt_id u).mul_const v
  have h1c : HasDerivAt (fun u : ℝ => ((u * v : ℝ) : ℂ)) (v : ℂ) u := h1.ofReal_comp
  have h2 : HasDerivAt (fun u : ℝ => Complex.I * ((u * v : ℝ) : ℂ)) (Complex.I * (v : ℂ)) u :=
    h1c.const_mul Complex.I
  have h3 : HasDerivAt (fun u : ℝ => Complex.log (n : ℂ) * (Complex.I * ((u * v : ℝ) : ℂ)))
      (Complex.log (n : ℂ) * (Complex.I * (v : ℂ))) u := h2.const_mul (Complex.log (n : ℂ))
  have h4 := h3.cexp
  rw [hfun, Complex.cpow_def_of_ne_zero hn0]
  convert h4 using 1
  ring

private lemma intervalIntegral_cpow_log_q9t3 (n : ℕ) (hn : 1 ≤ n) (v : ℝ) (hv : v ≠ 0) :
    ∫ u in (0 : ℝ)..1, ((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (n : ℂ))
      = (((n : ℂ) ^ (Complex.I * (v : ℂ))) - 1) / (Complex.I * (v : ℂ)) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  have hIv : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hv0
  let F : ℝ → ℂ := fun u => ((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ))) / (Complex.I * (v : ℂ))
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ))) * Complex.log (n : ℂ)) u := by
    intro u hu
    have h := hasDerivAt_nat_cpow_I_mul_q9t3 n hn v u
    have h' := h.div_const (Complex.I * (v : ℂ))
    convert h' using 1
    field_simp [hIv]
  have hint : IntervalIntegrable (fun u : ℝ =>
      ((n : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (n : ℂ))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    have hargcont : Continuous (fun u : ℝ => Complex.I * ((u * v : ℝ) : ℂ)) := by fun_prop
    exact (Continuous.const_cpow hargcont (Or.inl hn0)).mul continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp only [F]
  have h0 : Complex.I * (((0 : ℝ) * v : ℝ) : ℂ) = 0 := by simp
  have h1 : Complex.I * (((1 : ℝ) * v : ℝ) : ℂ) = Complex.I * (v : ℂ) := by push_cast; ring
  rw [h0, h1, Complex.cpow_zero]
  rw [div_sub_div_same]

private lemma kernel_formula_q9t3 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (v : ℝ) :
    (∫ u in (0 : ℝ)..1, (((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ)
        - ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ)))))
      = if v = 0 then ((Real.log a - Real.log b : ℝ) : ℂ)
        else (((a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))) / (Complex.I * (v : ℂ))) := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hloga : Complex.log (a : ℂ) = (Real.log a : ℂ) := Complex.natCast_log.symm
  have hlogb : Complex.log (b : ℂ) = (Real.log b : ℂ) := Complex.natCast_log.symm
  by_cases hv : v = 0
  · rw [if_pos hv]
    subst hv
    have hconst : (fun u : ℝ => (((a : ℂ) ^ (Complex.I * ((u * 0 : ℝ) : ℂ)) * Complex.log (a : ℂ)
        - ((b : ℂ) ^ (Complex.I * ((u * 0 : ℝ) : ℂ)) * Complex.log (b : ℂ)))))
        = fun _ => (Complex.log (a : ℂ) - Complex.log (b : ℂ)) := by
      funext u; simp
    rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul, hloga, hlogb]
    push_cast
    ring
  · rw [if_neg hv]
    have hint_a : IntervalIntegrable (fun u : ℝ =>
        ((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      have hargcont : Continuous (fun u : ℝ => Complex.I * ((u * v : ℝ) : ℂ)) := by fun_prop
      exact (Continuous.const_cpow hargcont (Or.inl ha0)).mul continuous_const
    have hint_b : IntervalIntegrable (fun u : ℝ =>
        ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ))) volume 0 1 := by
      apply Continuous.intervalIntegrable
      have hargcont : Continuous (fun u : ℝ => Complex.I * ((u * v : ℝ) : ℂ)) := by fun_prop
      exact (Continuous.const_cpow hargcont (Or.inl hb0)).mul continuous_const
    rw [intervalIntegral.integral_sub hint_a hint_b,
      intervalIntegral_cpow_log_q9t3 a ha v hv, intervalIntegral_cpow_log_q9t3 b hb v hv]
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    have hIv : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hv0
    field_simp [hIv]
    ring

private lemma kernel_abs_bound_log_q9t3 (a b : ℕ) (hb : 1 ≤ b) (hba : b ≤ a) (ha3 : a ≤ 3 * b) (v : ℝ) :
    ‖(∫ u in (0 : ℝ)..1, (((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ)
        - ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ)))))‖
      ≤ Real.log 3 := by
  have ha : 1 ≤ a := le_trans hb hba
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hlogdiff_nonneg : 0 ≤ Real.log (a : ℝ) - Real.log (b : ℝ) := by
    have h1 : Real.log (b : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < b by omega)) (by exact_mod_cast hba)
    linarith
  have hlogdiff_le : Real.log (a : ℝ) - Real.log (b : ℝ) ≤ Real.log 3 := by
    have h1 : Real.log (a : ℝ) ≤ Real.log ((3 * b : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast ha3)
    have h2 : Real.log ((3 * b : ℕ) : ℝ) = Real.log 3 + Real.log (b : ℝ) := by
      push_cast
      rw [Real.log_mul (by norm_num) (by exact_mod_cast (show b ≠ 0 by omega))]
    linarith
  rw [kernel_formula_q9t3 a b ha hb v]
  by_cases hv : v = 0
  · rw [if_pos hv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogdiff_nonneg]
    exact hlogdiff_le
  · rw [if_neg hv]
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    have hIv : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hv0
    have hIvnorm : ‖Complex.I * (v : ℂ)‖ = |v| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_div, hIvnorm]
    have haeq := nat_cpow_I_mul_eq_exp_q9t3 a ha v
    have hbeq := nat_cpow_I_mul_eq_exp_q9t3 b hb v
    have hfac : Complex.exp (Complex.I * ((Real.log a * v : ℝ) : ℂ))
          - Complex.exp (Complex.I * ((Real.log b * v : ℝ) : ℂ))
        = Complex.exp (Complex.I * ((Real.log b * v : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((Real.log a - Real.log b) * v : ℝ) : ℂ)) - 1) := by
      have harg : Complex.I * ((Real.log a * v : ℝ) : ℂ) =
          Complex.I * ((Real.log b * v : ℝ) : ℂ) +
            Complex.I * (((Real.log a - Real.log b) * v : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, mul_sub, mul_one]
    have hnum : ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖
        ≤ (Real.log (a : ℝ) - Real.log (b : ℝ)) * |v| := by
      rw [haeq, hbeq, hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
      have hbnd := Real.norm_exp_I_mul_ofReal_sub_one_le
        (x := ((Real.log (a : ℝ) - Real.log (b : ℝ)) * v))
      have hxnorm : ‖(((Real.log (a : ℝ) - Real.log (b : ℝ)) * v) : ℝ)‖
          = (Real.log (a : ℝ) - Real.log (b : ℝ)) * |v| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hlogdiff_nonneg]
      rw [hxnorm] at hbnd
      exact hbnd
    have hpos : (0 : ℝ) < |v| := abs_pos.mpr hv
    calc ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖ / |v|
        ≤ ((Real.log (a : ℝ) - Real.log (b : ℝ)) * |v|) / |v| :=
          div_le_div_of_nonneg_right hnum hpos.le
      _ = Real.log (a : ℝ) - Real.log (b : ℝ) := by field_simp [hpos.ne']
      _ ≤ Real.log 3 := hlogdiff_le

private lemma kernel_abs_mul_abs_le_two_q9t3 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (v : ℝ) :
    ‖(∫ u in (0 : ℝ)..1, (((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ)
        - ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ)))))‖ * |v| ≤ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    have hIv : Complex.I * (v : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hv0
    have hIvnorm : ‖Complex.I * (v : ℂ)‖ = |v| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [kernel_formula_q9t3 a b ha hb v, if_neg hv, norm_div, hIvnorm]
    have haeq := nat_cpow_I_mul_eq_exp_q9t3 a ha v
    have hbeq := nat_cpow_I_mul_eq_exp_q9t3 b hb v
    have hnum : ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 2 := by
      rw [haeq, hbeq]
      refine le_trans (norm_sub_le _ _) ?_
      rw [Complex.norm_exp_I_mul_ofReal, Complex.norm_exp_I_mul_ofReal]
      norm_num
    have hpos : (0 : ℝ) < |v| := abs_pos.mpr hv
    calc (‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖ / |v|) * |v|
        = ‖(a : ℂ) ^ (Complex.I * (v : ℂ)) - (b : ℂ) ^ (Complex.I * (v : ℂ))‖ := by
          field_simp [hpos.ne']
      _ ≤ 2 := hnum


private lemma kernel_cont_q9t3 (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Continuous (fun v : ℝ => ∫ u in (0 : ℝ)..1,
      (((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ)
        - ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ))))) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have h1 : Continuous (fun p : ℝ × ℝ =>
      ((a : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) * Complex.log (a : ℂ))) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl ha0)
  have h2 : Continuous (fun p : ℝ × ℝ =>
      ((b : ℂ) ^ (Complex.I * ((p.2 * p.1 : ℝ) : ℂ)) * Complex.log (b : ℂ))) := by
    refine Continuous.mul ?_ continuous_const
    exact Continuous.const_cpow (by fun_prop) (Or.inl hb0)
  exact h1.sub h2

/-- LEAF: weighted `L²` bound for the dyadic Perron kernel: for `1 ≤ x` and `N ≥ 2`,
`∫_{-N}^{N} |K_x(v)|² (1+|v|) dv ≤ C log N`, because `|K_x(v)| ≤ log 4` uniformly and
`|K_x(v)| ≤ 2/|v|` for large `|v|`. -/
theorem fj0_kernel_l2_leaf_S9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : ℝ), 2 ≤ N → 1 ≤ x →
      ∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|) ≤ C * Real.log N := by
  refine ⟨4 * (Real.log 3) ^ 2 / Real.log 2 + 64, ?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  · intro N x hN hx
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hNR : (0 : ℝ) ≤ (N : ℝ) := by linarith
    have hNle : -(N : ℝ) ≤ (N : ℝ) := by linarith
    set b : ℕ := ⌊x⌋₊ with hb_def
    set a : ℕ := ⌊2 * x⌋₊ with ha_def
    have hb1 : 1 ≤ b := by
      rw [hb_def]
      have h := Nat.floor_pos.mpr hx
      omega
    have ha1 : 1 ≤ a := by
      rw [ha_def]
      have h := Nat.floor_pos.mpr (by linarith : (1 : ℝ) ≤ 2 * x)
      omega
    have hba : b ≤ a := by
      rw [hb_def, ha_def]
      exact Nat.floor_mono (by linarith)
    have ha3 : a ≤ 3 * b := by
      rw [ha_def, hb_def]
      have hfl := Nat.lt_floor_add_one x
      have hb1r : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        rw [← hb_def]
        exact_mod_cast hb1
      have hbound : 2 * x < ((3 * ⌊x⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hlt : ⌊2 * x⌋₊ < 3 * ⌊x⌋₊ + 1 :=
        (Nat.floor_lt (a := 2 * x) (by positivity)).mpr hbound
      omega
    set K : ℝ → ℂ := fun v => ∫ u in (0 : ℝ)..1,
        (((a : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (a : ℂ)
          - ((b : ℂ) ^ (Complex.I * ((u * v : ℝ) : ℂ)) * Complex.log (b : ℂ)))) with hK_def
    have hKcont : Continuous K := by
      rw [hK_def]
      exact kernel_cont_q9t3 a b ha1 hb1
    have hK_orig : ∀ v : ℝ, (∫ u in (0 : ℝ)..1, (((⌊2 * (x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (x)⌋₊ : ℕ) : ℂ) - ((⌊(x)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(x)⌋₊ : ℕ) : ℂ))) = K v := by
      intro v
      rw [hK_def, ← ha_def, ← hb_def]
    have hbound_log : ∀ v : ℝ, ‖K v‖ ≤ Real.log 3 :=
      fun v => kernel_abs_bound_log_q9t3 a b hb1 hba ha3 v
    have hbound_two : ∀ v : ℝ, ‖K v‖ * |v| ≤ 2 :=
      fun v => kernel_abs_mul_abs_le_two_q9t3 a b ha1 hb1 v
    set F : ℝ → ℝ := fun v => ‖K v‖ ^ 2 * (1 + |v|) with hF_def
    have hFcont : Continuous F := by
      rw [hF_def]
      exact ((hKcont.norm).pow 2).mul (by fun_prop)
    have hFint : ∀ p q : ℝ, IntervalIntegrable F volume p q :=
      fun p q => hFcont.intervalIntegrable p q
    set g : ℝ → ℝ := fun v => 16 / (1 + |v|) with hg_def
    have hgcont : Continuous g := by
      rw [hg_def]
      exact continuous_const.div (by fun_prop) (fun v => by positivity)
    have hgint : ∀ p q : ℝ, IntervalIntegrable g volume p q :=
      fun p q => hgcont.intervalIntegrable p q
    have hhigh : ∀ v : ℝ, 1 ≤ |v| → F v ≤ g v := by
      intro v hv
      have hvpos : 0 < |v| := lt_of_lt_of_le zero_lt_one hv
      have h1vpos : 0 < 1 + |v| := by linarith
      have hKv : ‖K v‖ ≤ 2 / |v| := by
        rw [le_div_iff₀ hvpos]
        exact hbound_two v
      have hKsq : ‖K v‖ ^ 2 ≤ 4 / |v| ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg (K v)) hKv 2
        have hcalc : (2 / |v|) ^ 2 = 4 / |v| ^ 2 := by ring
        rwa [hcalc] at h
      have hFv : F v = ‖K v‖ ^ 2 * (1 + |v|) := by rw [hF_def]
      have hgv : g v = 16 / (1 + |v|) := by rw [hg_def]
      rw [hFv, hgv]
      have hstep : ‖K v‖ ^ 2 * (1 + |v|) ≤ (4 / |v| ^ 2) * (1 + |v|) :=
        mul_le_mul_of_nonneg_right hKsq h1vpos.le
      refine le_trans hstep ?_
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity : (0 : ℝ) < |v| ^ 2) h1vpos]
      nlinarith [sq_nonneg (|v| - 1), hv]
    have hF_mid_le : ∀ v : ℝ, v ∈ Set.Icc (-1 : ℝ) 1 → F v ≤ 2 * (Real.log 3) ^ 2 := by
      intro v hv
      have hvabs : |v| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hv.1, hv.2]
      have h1 : ‖K v‖ ^ 2 ≤ (Real.log 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbound_log v) 2
      have h2 : 1 + |v| ≤ 2 := by linarith
      have hFv : F v = ‖K v‖ ^ 2 * (1 + |v|) := by rw [hF_def]
      rw [hFv]
      calc ‖K v‖ ^ 2 * (1 + |v|) ≤ (Real.log 3) ^ 2 * 2 :=
            mul_le_mul h1 h2 (by positivity) (sq_nonneg _)
        _ = 2 * (Real.log 3) ^ 2 := by ring
    have hmid_ineq : (∫ v in (-1 : ℝ)..(1 : ℝ), F v) ≤ 4 * (Real.log 3) ^ 2 := by
      have hconst_int : IntervalIntegrable (fun _ : ℝ => 2 * (Real.log 3) ^ 2) volume (-1) 1 :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on (hab := by norm_num)
        (hf := hFint (-1) 1) (hg := hconst_int) hF_mid_le
      have heval : (∫ v in (-1 : ℝ)..(1 : ℝ), (2 * (Real.log 3) ^ 2)) = 4 * (Real.log 3) ^ 2 := by
        rw [intervalIntegral.integral_const]
        norm_num
        ring
      linarith
    have hneg_mono : (∫ v in (-(N : ℝ))..(-1), F v) ≤ (∫ v in (-(N : ℝ))..(-1), g v) := by
      refine intervalIntegral.integral_mono_on (hab := by linarith)
        (hf := hFint (-(N : ℝ)) (-1)) (hg := hgint (-(N : ℝ)) (-1)) ?_
      intro v hv
      have hvneg : v ≤ -1 := hv.2
      have hvabs : |v| = -v := abs_of_nonpos (by linarith)
      have h1 : 1 ≤ |v| := by rw [hvabs]; linarith
      exact hhigh v h1
    have hpos_mono : (∫ v in (1 : ℝ)..N, F v) ≤ (∫ v in (1 : ℝ)..N, g v) := by
      refine intervalIntegral.integral_mono_on (hab := by linarith)
        (hf := hFint (1 : ℝ) (N : ℝ)) (hg := hgint (1 : ℝ) (N : ℝ)) ?_
      intro v hv
      have hv1 : 1 ≤ v := hv.1
      have hvabs : |v| = v := abs_of_nonneg (by linarith)
      exact hhigh v (by rw [hvabs]; exact hv1)
    have hF_split : (∫ v in (-(N : ℝ))..N, F v) =
        (∫ v in (-(N : ℝ))..(-1), F v) + (∫ v in (-1 : ℝ)..(1 : ℝ), F v) +
          (∫ v in (1 : ℝ)..N, F v) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hFint (-1) (1 : ℝ)) (hFint (1 : ℝ) (N : ℝ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hFint (-(N : ℝ)) (-1)) (hFint (-1) (1 : ℝ))
      have h3 := intervalIntegral.integral_add_adjacent_intervals (hFint (-(N : ℝ)) (1 : ℝ)) (hFint (1 : ℝ) (N : ℝ))
      rw [← h3, ← h2]
    have hg_split : (∫ v in (-(N : ℝ))..N, g v) =
        (∫ v in (-(N : ℝ))..(-1), g v) + (∫ v in (-1 : ℝ)..(1 : ℝ), g v) +
          (∫ v in (1 : ℝ)..N, g v) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hgint (-1) (1 : ℝ)) (hgint (1 : ℝ) (N : ℝ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hgint (-(N : ℝ)) (-1)) (hgint (-1) (1 : ℝ))
      have h3 := intervalIntegral.integral_add_adjacent_intervals (hgint (-(N : ℝ)) (1 : ℝ)) (hgint (1 : ℝ) (N : ℝ))
      rw [← h3, ← h2]
    have hgmid_nonneg : 0 ≤ (∫ v in (-1 : ℝ)..(1 : ℝ), g v) := by
      refine intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1) ?_
      intro v hv
      rw [hg_def]
      positivity
    have hg_total : (∫ v in (-(N : ℝ))..N, g v) ≤ 64 * Real.log N := by
      have hgfun : g = fun v : ℝ => 16 * (1 / (1 + |v|)) := by
        funext v; rw [hg_def]; ring
      rw [hgfun, intervalIntegral.integral_const_mul]
      have hint0 := int_inv_one_add_abs_S9 (N : ℝ) hNR
      rw [← intervalIntegral.integral_of_le hNle] at hint0
      rw [hint0]
      have hlog_le : Real.log (1 + (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
        have hle : (1 : ℝ) + (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 1 + (N : ℝ)) hle
        calc Real.log (1 + (N : ℝ)) ≤ Real.log ((N : ℝ) ^ 2) := hlog
          _ = 2 * Real.log (N : ℝ) := by
            rw [Real.log_pow]
            norm_num
      have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
      linarith
    have hF_total_le : (∫ v in (-(N : ℝ))..N, F v) ≤ 4 * (Real.log 3) ^ 2 + 64 * Real.log N := by
      have houter : (∫ v in (-(N : ℝ))..(-1), g v) + (∫ v in (1 : ℝ)..N, g v) ≤ 64 * Real.log N := by
        linarith [hg_split, hgmid_nonneg, hg_total]
      linarith [hF_split, hmid_ineq, hneg_mono, hpos_mono, houter]
    rw [← intervalIntegral.integral_of_le hNle]
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogN_ge : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN2
    have hCterm : 4 * (Real.log 3) ^ 2 ≤
        (4 * (Real.log 3) ^ 2 / Real.log 2) * Real.log (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogN_ge
        (by positivity : 0 ≤ 4 * (Real.log 3) ^ 2 / Real.log 2)
      have heq : (4 * (Real.log 3) ^ 2 / Real.log 2) * Real.log 2 = 4 * (Real.log 3) ^ 2 := by
        field_simp
      linarith
    have hC_exp : (4 * (Real.log 3) ^ 2 / Real.log 2 + 64) * Real.log (N : ℝ)
        = (4 * (Real.log 3) ^ 2 / Real.log 2) * Real.log (N : ℝ) + 64 * Real.log (N : ℝ) := by
      ring
    linarith [hF_total_le, hCterm, hC_exp]


/-- LEAF: small dyadic block, `1/2 ≤ x < 1`: then `dyad x = {1}`, so `fj` is `0` when
`j = 0` (coefficient `log 1 = 0`) and `1` when `1 ≤ j < 10` (coefficient `1`), giving
`‖fj‖² ≤ 1`. -/
theorem fj0_small_x_leaf_S9 (j : ℕ) (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (hj : j < 10) (hx1 : (1 / 2 : ℝ) ≤ x) (hx2 : x < 1) :
    ‖fj (j + 1) x χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ 1 := by
  have hfloor : ⌊2 * x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    push_cast
    constructor <;> linarith
  have hdyad : dyad x = {1} := by
    ext n
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc, hfloor, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx⟩
      omega
    · rintro rfl
      refine ⟨⟨le_rfl, le_rfl⟩, ?_⟩
      push_cast
      exact hx2
  have hfj : fj (j + 1) x χ (1 / 2 + t * Complex.I) = aj (j + 1) 1 := by
    simp [fj, hdyad]
  rw [hfj]
  by_cases hj0 : j = 0
  · subst hj0
    simp [aj]
  · have hne : j + 1 ≠ 1 := by omega
    have hj10 : j + 1 ≤ 10 := by omega
    have haj : aj (j + 1) 1 = 1 := by
      unfold aj
      rw [if_neg (by omega), if_pos hj10]
    rw [haj]
    norm_num


/-- Elementary algebra: a pointwise bound `‖fj‖ ≤ Kp (1 + ‖I‖)` with `‖I‖² ≤ C L J`
squares into the target bound with constant `2 Km² max C 1 + 1`. -/
private lemma fj0_sq_bound_S9 (x Kp Km C L J : ℝ) (_hx : 0 ≤ x)
    (hKp0 : 0 ≤ Kp) (hKpKm : Kp ≤ Km) (_hC0 : 0 ≤ C) (hL0 : 0 ≤ L) (hJ0 : 0 ≤ J)
    (hx2 : x ^ 2 ≤ C * L * J) :
    (Kp * (1 + x)) ^ 2 ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
  have hstep1 : (Kp * (1 + x)) ^ 2 ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := by
    have h1 : (1 + x) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg Kp)
    calc (Kp * (1 + x)) ^ 2 = Kp ^ 2 * (1 + x) ^ 2 := by ring
      _ ≤ Kp ^ 2 * (2 + 2 * x ^ 2) := this
  have hstep2 : Kp ^ 2 * (2 + 2 * x ^ 2) ≤ Km ^ 2 * (2 + 2 * C * L * J) := by
    have hKp2 : Kp ^ 2 ≤ Km ^ 2 := by
      have := mul_le_mul hKpKm hKpKm hKp0 (le_trans hKp0 hKpKm)
      nlinarith
    have hx22 : 2 + 2 * x ^ 2 ≤ 2 + 2 * C * L * J := by linarith
    exact mul_le_mul hKp2 hx22 (by positivity) (sq_nonneg Km)
  have hstep3 : Km ^ 2 * (2 + 2 * C * L * J) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
    have hC1 : C ≤ max C 1 := le_max_left _ _
    have h1le : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    have hLJ0 : 0 ≤ L * J := mul_nonneg hL0 hJ0
    have hca : C * (L * J) ≤ max C 1 * (L * J) := mul_le_mul_of_nonneg_right hC1 hLJ0
    have h1 : (1 : ℝ) ≤ max C 1 * (L * J + 1) := by
      have hprod : 0 ≤ (max C 1 - 1) * (L * J) := mul_nonneg (sub_nonneg.mpr h1le) hLJ0
      nlinarith
    have hmid : 2 + 2 * C * L * J ≤ 2 * (max C 1 * (L * J + 1)) := by nlinarith
    have hKm2 : 0 ≤ Km ^ 2 := sq_nonneg Km
    calc Km ^ 2 * (2 + 2 * C * L * J) ≤ Km ^ 2 * (2 * (max C 1 * (L * J + 1))) :=
          mul_le_mul_of_nonneg_left hmid hKm2
      _ = (2 * Km ^ 2 * max C 1) * (L * J + 1) := by ring
      _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  exact le_trans hstep1 (le_trans hstep2 hstep3)

/-- Assembly of `fj0_pointwise_leaf_S9` from the five leaves: the small dyadic block is
elementary, and the main block uses the Perron-shift bound, Cauchy-Schwarz in `v`, and the
weighted kernel `L²` bound. -/
theorem fj0_pointwise_leaf_S9_split : ∀ c1 c2 c3 : ℝ, ∃ K N₀ : ℝ, ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (j : Fin 20) (χ : DirichletCharacter ℂ q) (t : ℝ), N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → j.val < 10 → χ ≠ 1 → |t| ≤ 3 * T0cut N A lam → ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤ K * (Real.log N * (∫ v in Set.Ioc (-(N : ℝ)) N, ‖iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ) (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)‖ ^ 2 / (1 + |v|)) + 1) := by
  intro c1 c2 c3
  obtain ⟨Kl, Nl, hl⟩ := fj0_perron_shift_log_leaf_S9 c1 c2 c3
  obtain ⟨Kc, Nc, hc⟩ := fj0_perron_shift_const_leaf_S9 c1 c2 c3
  obtain ⟨C, hC0, hker⟩ := fj0_kernel_l2_leaf_S9
  set Km : ℝ := max (max Kl Kc) 0 with hKmdef
  have hKm0 : 0 ≤ Km := le_max_right _ _
  have hKlKm : Kl ≤ Km := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKcKm : Kc ≤ Km := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨2 * Km ^ 2 * max C 1 + 1, max (max Nl Nc) 3, ?_⟩
  intro N A lam q _ Nv j χ t hN hH hCond hj hχ ht
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
  have hNl : Nl ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNc : Nc ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 ≤ L := le_trans zero_le_one hL1
  set G : ℝ → ℂ := fun v : ℝ =>
      iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
        (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I) with hGdef
  set J : ℝ := ∫ v in Set.Ioc (-(N : ℝ)) N, ‖G v‖ ^ 2 / (1 + |v|) with hJdef
  have hJ0 : 0 ≤ J := by
    rw [hJdef]
    exact MeasureTheory.integral_nonneg (fun v => by positivity)
  have hGcont : Continuous G := by
    rw [hGdef]
    have hd := DirichletCharacter.differentiable_LFunction hχ
    have hcont : Continuous (iteratedDeriv (if j.val = 0 then 1 else 0)
        (DirichletCharacter.LFunction χ)) :=
      (hd.contDiff (n := ⊤)).continuous_iteratedDeriv _ (by simp)
    exact hcont.comp (by fun_prop)
  by_cases hx : 1 ≤ Nv j
  · have hKcont : Continuous (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) := kernel_continuous_S9 (Nv j) hx
    set I : ℂ := ∫ v in Set.Ioc (-(N : ℝ)) N, (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) * G v with hIdef
    have hI2 : ‖I‖ ^ 2 ≤ C * L * J := by
      have hCS := fj0_cauchy_schwarz_leaf_S9 (N : ℝ)
        (fun v : ℝ => (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))) G hKcont hGcont
      have hKbound :
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) ≤ C * L := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by linarith
        have hkn := hker N (Nv j) (by exact_mod_cast hN2) hx
        simpa [hLdef] using hkn
      have h1 : ‖I‖ ^ 2 ≤
          (∫ v in Set.Ioc (-(N : ℝ)) N, ‖(∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ)))‖ ^ 2 * (1 + |v|)) * J := by
        simpa [I, J] using hCS
      exact le_trans h1 (mul_le_mul_of_nonneg_right hKbound hJ0)
    have hmain : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
        (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      by_cases hj0 : j.val = 0
      · have hb := hl N A lam q Nv j χ t hNl hH hCond hj hj0 hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kl 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kl 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kl 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKlKm hKm0) hC0 hL0 hJ0 hI2)
      · have hjpos : 1 ≤ j.val := by omega
        have hb := hc N A lam q Nv j χ t hNc hH hCond hj hjpos hχ ht hx
        have heq :
            (∫ v in Set.Ioc (-(N : ℝ)) N,
              (∫ u in (0 : ℝ)..1, (((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊2 * (Nv j)⌋₊ : ℕ) : ℂ) - ((⌊(Nv j)⌋₊ : ℕ) : ℂ) ^ (Complex.I * ((u * (v) : ℝ) : ℂ)) * Complex.log ((⌊(Nv j)⌋₊ : ℕ) : ℂ))) *
              iteratedDeriv (if j.val = 0 then 1 else 0) (DirichletCharacter.LFunction χ)
                (1 / 2 + ((t + v : ℝ) : ℂ) * Complex.I)) = I := by
          simp [I, G]
        have hb' : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ≤
            max Kc 0 * (1 + ‖I‖) := by
          have hX0 : 0 ≤ 1 + ‖I‖ := by positivity
          rw [heq] at hb
          exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
        have hsq : ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2 ≤
            (max Kc 0 * (1 + ‖I‖)) ^ 2 := by
          exact pow_le_pow_left₀ (norm_nonneg _) hb' 2
        exact le_trans hsq (fj0_sq_bound_S9 ‖I‖ (max Kc 0) Km C L J
          (norm_nonneg _) (le_max_right _ _) (max_le hKcKm hKm0) hC0 hL0 hJ0 hI2)
    simpa [hLdef, hJdef, hGdef] using hmain
  · have hxlt : Nv j < 1 := lt_of_not_ge hx
    have hhalf : (1 / 2 : ℝ) ≤ Nv j := hCond.1 j
    have hsmall := fj0_small_x_leaf_S9 j.val (Nv j) q χ t hj hhalf hxlt
    have hJ1 : (0 : ℝ) ≤ L * J := mul_nonneg hL0 hJ0
    have hK1 : (1 : ℝ) ≤ 2 * Km ^ 2 * max C 1 + 1 := by
      have hnonneg : (0 : ℝ) ≤ 2 * Km ^ 2 * max C 1 := by positivity
      linarith
    have hR : (1 : ℝ) ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by
      have hb1 : (1 : ℝ) ≤ L * J + 1 := by linarith
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (2 * Km ^ 2 * max C 1 + 1) * (L * J + 1) := by gcongr
    refine le_trans hsmall ?_
    simpa [hLdef, hJdef, hGdef] using hR

end

end LeanLab.Zhan1991
