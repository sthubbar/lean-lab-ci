/-
P0068 Zhan 1991, the LEAF `innerBound_leaf_ps` of PartialSum1122d.lean, page 264 the display
after "The inner integral above can be estimated by Lemma 1" and page 265 first display, split
into three cited LEAF steps: the Fubini identity, the Lemma 1 bound of the inner `u` integral,
and the finiteness of the weighted `t` integral. The final triangle inequality is PROVED here.
AI-written Lean code, Claude, unit S8-31 of burst-20261124. Checked only by the Lean kernel.
Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.PartialSum1122d

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

/-- The inner `u` integral of page 264, `∫_{N-A}^{N} u^{s-1} e(λu) du` with `s = 1/2 + it`. -/
def innerJ_ib (N : ℕ) (A lam t : ℝ) : ℂ :=
  ∫ u in ((N : ℝ) - A)..N, (u : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I - 1) * ee (lam * u)

/-! ### Private helpers for step S2 (the line integral `Vline_ps` in `u`)

`Vline_ps u` is `(1/2π) ∫_t F(1/2+it) ((u^s - c^s)/s) dt` with `c = N - A`; its derivative in `u`
is `(1/2π) ∫_t F(1/2+it) u^{s-1} dt`, by differentiation under the integral sign, and it vanishes
at `u = c`. -/

private lemma Fprod_continuous_ib {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
  unfold Fprod fj
  refine continuous_finsetProd _ fun j _ => ?_
  refine continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := by
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
    exact hn.1.1
  have hn0 : (n : ℂ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))

private lemma continuous_cpow_affine_ib (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

private lemma continuous_cpow_affine_sub_ib (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

private lemma cpow_half_ne_zero_ib (t : ℝ) : (((1 / 2 : ℝ) : ℂ) + t * Complex.I) ≠ 0 := by
  intro h
  have hre : ((((1 / 2 : ℝ) : ℂ) + t * Complex.I)).re = 1 / 2 := by simp
  rw [h] at hre
  norm_num at hre

/-- The derivative in `u` of `(u^s - c^s)/s` with `Re s = 1/2`. -/
private lemma cpow_quot_hasDerivAt_ib (c t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ =>
        (((y : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
          - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
        / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) x := by
  have hsne := cpow_half_ne_zero_ib t
  have h1 := ((hasDerivAt_ofReal_cpow_const hx hsne).sub_const
    ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I))).div_const
      (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  convert h1 using 1
  field_simp

/-- Differentiation under the integral sign: `Vline_ps · (1/2) T` has derivative
`(1/2π) ∫_t F(1/2+it) u^{s-1} dt` at every `u ≥ N - A > 0`. -/
private lemma vline_ps_hasDerivAt_ib {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (N : ℕ) (A T : ℝ) (hN : 2 ≤ N) (hA1 : 1 ≤ A) (hA2 : A ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    {u : ℝ} (hu : ((N : ℝ) - A) / 2 < u) :
    HasDerivAt (fun v : ℝ => Vline_ps Nv χ N A (1 / 2) T v)
      ((1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
        Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) u := by
  classical
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast (show (1 : ℕ) < N by omega)
  have hA_le : A ≤ (N : ℝ) := by
    refine le_trans hA2 ?_
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_lt hN1) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlt : A < (N : ℝ) := by
    refine lt_of_le_of_lt hA2 ?_
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hcpos : 0 < (N : ℝ) - A := by linarith
  set c : ℝ := (N : ℝ) - A with hcdef
  set Ft : ℝ → ℂ := fun t => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) with hFt
  set F : ℝ → ℝ → ℂ := fun x t => Ft t *
    (((x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
        - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) with hF
  set F' : ℝ → ℝ → ℂ := fun x t =>
    Ft t * ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) with hF'
  have hFt_cont : Continuous Ft := Fprod_continuous_ib Nv χ
  have hxpos_of : ∀ x ∈ Set.Ioi (c / 2), (0 : ℝ) < x := fun x hx => lt_trans (by linarith) hx
  have hcont_int : ∀ x ∈ Set.Ioi (c / 2), Continuous (fun t : ℝ => F x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    have hc0 : c ≠ 0 := hcpos.ne'
    rw [hF]
    exact hFt_cont.mul (((continuous_cpow_affine_ib x hx0).sub
      (continuous_cpow_affine_ib c hc0)).div (by fun_prop) (fun t => cpow_half_ne_zero_ib t))
  have hcont_int' : ∀ x ∈ Set.Ioi (c / 2), Continuous (fun t : ℝ => F' x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    rw [hF']
    exact hFt_cont.mul (continuous_cpow_affine_sub_ib x hx0)
  have hupos : (c / 2 : ℝ) < u := by rw [hcdef]; exact hu
  have hupos_mem : u ∈ Set.Ioi (c / 2) := hupos
  have hs_mem : Set.Ioi (c / 2) ∈ nhds u := isOpen_Ioi.mem_nhds hupos
  have hF_meas : ∀ᶠ x in nhds u,
      MeasureTheory.AEStronglyMeasurable (F x) (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) := by
    filter_upwards [hs_mem] with x hx
    exact (hcont_int x hx).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F u) MeasureTheory.volume (-T) T :=
    (hcont_int u hupos_mem).intervalIntegrable (-T) T
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' u)
      (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) :=
    (hcont_int' u hupos_mem).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (c / 2), ‖F' x t‖ ≤ ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ) := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    have hnorm : ‖(x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)‖
        = x ^ (-(1 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      norm_num
    rw [hF', norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_of_lt hx) (by norm_num))
      (norm_nonneg _)
  have hbound_int : IntervalIntegrable (fun t : ℝ => ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume (-T) T :=
    (hFt_cont.norm.mul_const _).intervalIntegrable (-T) T
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (c / 2), HasDerivAt (fun x => F x t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    rw [hF, hF']
    exact (cpow_quot_hasDerivAt_ib c t x hxpos.ne').const_mul (Ft t)
  obtain ⟨-, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := u) (s := Set.Ioi (c / 2)) (a := -T) (b := T)
    (bound := fun t => ‖Ft t‖ * (c / 2) ^ (-(1 / 2) : ℝ))
    hs_mem hF_meas hF_int hF'_meas hbound hbound_int hdiff
  have hshape : (fun v : ℝ => Vline_ps Nv χ N A (1 / 2) T v)
      = fun v : ℝ => (1 / (2 * π) : ℂ) * ∫ t in (-T)..T, F v t := by
    funext v
    simp only [Vline_ps, hF, hFt, hcdef]
  rw [hshape]
  have hfin := hderiv.const_mul (1 / (2 * π) : ℂ)
  have hF'_apply : ∀ t : ℝ, F' u t = Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
      ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) := by
    intro t; simp only [hF', hFt]
  simp only [hF'_apply] at hfin
  exact hfin


private lemma continuous_ee_ib (lam : ℝ) : Continuous (fun u : ℝ => ee (lam * u)) := by
  unfold ee
  fun_prop

/-- Pointwise form of the differentiated line integral, on the whole interval `[N-A, N]`. -/
private lemma deriv_vline_formula_ib {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (N : ℕ) (A T : ℝ) (hN : 2 ≤ N) (hA1 : 1 ≤ A) (hA2 : A ≤ (N : ℝ) ^ (2 / 3 : ℝ))
    {u : ℝ} (hu : u ∈ Set.uIcc ((N : ℝ) - A) N) :
    deriv (fun v : ℝ => Vline_ps Nv χ N A (1 / 2) T v) u
      = (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
          Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
            ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) := by
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlt : A < (N : ℝ) := by
    refine lt_of_le_of_lt hA2 ?_
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hcN : ((N : ℝ) - A) ≤ (N : ℝ) := by linarith
  rw [Set.uIcc_of_le hcN] at hu
  have huc : ((N : ℝ) - A) / 2 < u := by linarith [hu.1]
  exact (vline_ps_hasDerivAt_ib Nv χ N A T hN hA1 hA2 huc).deriv

/-- Fubini over the rectangle `[M-A, M] × [-T, T]`, with the factor `G t` pulled out of the
`u` integral. -/
private lemma fubini_exchange_ib {G : ℝ → ℂ} (hG : Continuous G) {M A lam T : ℝ}
    (hc : 0 < M - A) (hA : 0 ≤ A) (hTN : -T ≤ T) :
    ∫ u in (M - A)..M,
        (∫ t in (-T)..T, G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) *
          ee (lam * u)
      = ∫ t in (-T)..T, G t *
          (∫ u in (M - A)..M,
            ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u)) := by
  classical
  have hMN : M - A ≤ M := by linarith
  have hcont : ContinuousOn
      (Function.uncurry fun (u : ℝ) (t : ℝ) =>
        G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u))
      (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) := by
    change ContinuousOn (fun p : ℝ × ℝ =>
      G p.2 * ((p.1 : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) - 1)) * ee (lam * p.1))
      (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T)
    have hG' : ContinuousOn (fun p : ℝ × ℝ => G p.2)
        (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) :=
      hG.comp_continuousOn continuous_snd.continuousOn
    have hbase : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ))
        (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) :=
      Complex.continuous_ofReal.comp_continuousOn continuous_fst.continuousOn
    have hexp : ContinuousOn (fun p : ℝ × ℝ => ((((1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) - 1))
        (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) := by fun_prop
    have hcp : ContinuousOn (fun p : ℝ × ℝ =>
        ((p.1 : ℝ) : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) - 1))
        (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) := by
      refine hbase.cpow hexp (fun p hp => ?_)
      exact Complex.ofReal_mem_slitPlane.2 (lt_of_lt_of_le hc hp.1.1)
    have hee : ContinuousOn (fun p : ℝ × ℝ => ee (lam * p.1))
        (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) :=
      (continuous_ee_ib lam).comp_continuousOn continuous_fst.continuousOn
    exact (hG'.mul hcp).mul hee
  have hIntBox : MeasureTheory.IntegrableOn
      (Function.uncurry fun (u : ℝ) (t : ℝ) =>
        G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u))
      (Set.Icc (M - A) M ×ˢ Set.Icc (-T) T) :=
    hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hInt : MeasureTheory.IntegrableOn
      (Function.uncurry fun (u : ℝ) (t : ℝ) =>
        G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u))
      (Set.uIoc (M - A) M ×ˢ Set.uIoc (-T) T) :=
    hIntBox.mono_set (Set.prod_mono
      (by rw [Set.uIoc_of_le hMN]; exact Set.Ioc_subset_Icc_self)
      (by rw [Set.uIoc_of_le hTN]; exact Set.Ioc_subset_Icc_self))
  trans ∫ u in (M - A)..M, ∫ t in (-T)..T,
      G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u)
  · refine intervalIntegral.integral_congr (fun u _ => ?_)
    rw [intervalIntegral.integral_mul_const]
  · rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (F := fun (u : ℝ) (t : ℝ) =>
        G t * ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) * ee (lam * u)) hInt]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun u _ => mul_assoc _ _ _)

/-- LEAF: page 264, the display after "The inner integral above can be estimated by Lemma 1":
`∂_u Vline = (1/2π) ∫ F(s) u^{s-1} dt` on `Re s = 1/2`, and Fubini over `t ∈ [-T, T]`,
`u ∈ [N-A, N]`, giving `∫ ∂_u Vline(u) e(λu) du = (1/2π) ∫_{-T}^{T} F(1/2+it) J(t) dt`.
Class MEDIUM. -/
theorem fubini_leaf_ib : ∃ N₀ : ℝ, ∀ (N : ℕ) (A lam T : ℝ) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (Nv : Fin 20 → ℝ), N₀ ≤ N → 1 ≤ A →
    A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T →
    ∫ u in ((N : ℝ) - A)..N, deriv (fun v => Vline_ps Nv χ N A (1 / 2) T v) u * ee (lam * u)
      = (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
          Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) * innerJ_ib N A lam t := by
  refine ⟨2, ?_⟩
  intro N A lam T q χ Nv hN hA1 hA2 hT
  have hN2 : 2 ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlt : A < (N : ℝ) := by
    refine lt_of_le_of_lt hA2 ?_
    have h1 : (N : ℝ) ^ (2 / 3 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hcpos : 0 < (N : ℝ) - A := by linarith
  have hTT : -T ≤ T := by linarith
  trans (1 / (2 * π) : ℂ) * ∫ u in ((N : ℝ) - A)..N,
      (∫ t in (-T)..T, Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        ((u : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1))) * ee (lam * u)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [deriv_vline_formula_ib Nv χ N A T hN2 hA1 hA2 hu]
    ring
  · have hex := fubini_exchange_ib (G := fun t => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I))
      (Fprod_continuous_ib Nv χ) (M := (N : ℝ)) (A := A) (lam := lam) (T := T) hcpos
      (by linarith) hTT
    rw [hex]
    refine congrArg (fun z => (1 / (2 * π) : ℂ) * z) ?_
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [innerJ_ib]

/-- LEAF: page 264 to page 265 first display, Lemma 1 applied to
`∫_{N-A}^N u^{-1/2} e(t log u / 2π + λu) du` with `G = u^{-1/2} ≤ 2 N^{-1/2}` and
`F' = t/(2πu) + λ`, on the at most two pieces where `G/F'` is monotone, and the trivial bound
`A (N-A)^{-1/2}` otherwise: `|J(t)| ≪ N^{-1/2} min(A, N / min_u |t + 2πλu|)`. Class MEDIUM. -/
theorem inner_lemma1_leaf_ib (h1 : Lemma1) : ∃ K N₀ : ℝ, 0 < K ∧ ∀ (N : ℕ) (A lam T : ℝ),
    N₀ ≤ N → 1 ≤ A → A ≤ (N : ℝ) ^ (2 / 3 : ℝ) → 1 ≤ T → ∀ t : ℝ, -T ≤ t → t ≤ T →
    ‖innerJ_ib N A lam t‖ ≤ K * (N : ℝ) ^ (-(1 / 2) : ℝ) * wt38 N A lam t := by
  refine ⟨max 4 (16 * π * max h1.choose 0), 64, ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)
  intro N A lam T hN hA1 hA2 _hT t _ht1 _ht2
  have hN64 : 64 ≤ N := by exact_mod_cast hN
  simpa [innerJ_ib] using inner_u_bound_export_ps h1 N A lam t hN64 hA1 hA2

/-- LEAF: page 265 first display, the `t` integral on the right is finite: the weight `wt38`
is bounded by `A` and measurable in `t`, and `F(1/2+it)` is continuous. Class EASY. -/
theorem weight_integrable_leaf_ib {q : ℕ} (N : ℕ) (A lam T : ℝ) (χ : DirichletCharacter ℂ q)
    (Nv : Fin 20 → ℝ) (hT : 1 ≤ T) :
    IntervalIntegrable (fun t => wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖)
      MeasureTheory.volume (-T) T := by
  have hF : Continuous (fun t : ℝ => Fprod Nv χ (1 / 2 + t * Complex.I)) := by
    unfold Fprod fj
    refine continuous_finsetProd _ (fun j _ => continuous_finsetSum _ (fun n hn => ?_))
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine continuous_const.mul ?_
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl hn0)
  set m : ℝ → ℝ := fun t => sInf ((fun u => |t + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N)
    with hm_def
  have hm_nonneg : ∀ t, 0 ≤ m t := fun t =>
    Real.sInf_nonneg (by rintro _ ⟨u, -, rfl⟩; exact abs_nonneg _)
  have hm_cont : Continuous m := by
    by_cases hne : (Set.Icc ((N : ℝ) - A) N).Nonempty
    · refine (LipschitzWith.of_le_add (fun x y => ?_)).continuous
      have hbdd : BddBelow ((fun u => |y + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N) :=
        ⟨0, by rintro _ ⟨u, -, rfl⟩; exact abs_nonneg _⟩
      have : m x - dist x y ≤ m y := by
        refine le_csInf (hne.image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have hbx : BddBelow ((fun u => |x + 2 * π * lam * u|) '' Set.Icc ((N : ℝ) - A) N) :=
          ⟨0, by rintro _ ⟨u, -, rfl⟩; exact abs_nonneg _⟩
        have h1 : m x ≤ |x + 2 * π * lam * u| := csInf_le hbx ⟨u, hu, rfl⟩
        have h2 : |x + 2 * π * lam * u| ≤ |y + 2 * π * lam * u| + dist x y := by
          rw [Real.dist_eq]
          calc |x + 2 * π * lam * u| = |(y + 2 * π * lam * u) + (x - y)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have : m = fun _ => 0 := by
        funext t; simp only [hm_def, hne, Set.image_empty, Real.sInf_empty]
      rw [this]; exact continuous_const
  have hw : (fun t => wt38 N A lam t) = fun t => if m t = 0 then A else min A (N / m t) := by
    funext t; simp only [wt38, hm_def]
  have hmeas : Measurable (fun t => wt38 N A lam t) := by
    rw [hw]
    exact Measurable.ite (measurableSet_eq_fun hm_cont.measurable measurable_const)
      measurable_const (measurable_const.min (measurable_const.div hm_cont.measurable))
  have hbdd : ∀ t, ‖wt38 N A lam t‖ ≤ |A| := by
    intro t
    rw [show wt38 N A lam t = if m t = 0 then A else min A (N / m t) from congrFun hw t,
      Real.norm_eq_abs]
    split_ifs with h0
    · exact le_rfl
    · have hx : 0 ≤ (N : ℝ) / m t := div_nonneg (Nat.cast_nonneg _) (hm_nonneg t)
      rw [abs_le]
      constructor
      · exact le_min (neg_abs_le A) (le_trans (neg_nonpos.mpr (abs_nonneg A)) hx)
      · exact le_trans (min_le_left _ _) (le_abs_self A)
  have hg := hF.norm.intervalIntegrable (μ := MeasureTheory.volume) (-T) T
  exact ⟨hg.1.bdd_mul hmeas.aestronglyMeasurable (MeasureTheory.ae_of_all _ hbdd),
    hg.2.bdd_mul hmeas.aestronglyMeasurable (MeasureTheory.ae_of_all _ hbdd)⟩

/-- PROVED from the three LEAFs: `InnerBound_ps`, page 265 first display. -/
theorem innerBound_of_leaves_ib (h1 : Lemma1) : InnerBound_ps := by
  obtain ⟨N₁, hF⟩ := fubini_leaf_ib
  obtain ⟨K, N₂, hK, hJ⟩ := inner_lemma1_leaf_ib h1
  refine ⟨K / (2 * π), max N₁ N₂, by positivity, ?_⟩
  intro N A lam T q χ Nv hN hA1 hA2 hT
  have hTT : -T ≤ T := by linarith
  rw [hF N A lam T q χ Nv (le_trans (le_max_left _ _) hN) hA1 hA2 hT]
  have hs : ∀ t : ℝ, (((1 / 2 : ℝ) : ℂ) + t * Complex.I) = 1 / 2 + t * Complex.I := by
    intro t; push_cast; ring
  have hbound : ‖∫ t in (-T)..T, Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
      innerJ_ib N A lam t‖ ≤ ∫ t in (-T)..T, K * (N : ℝ) ^ (-(1 / 2) : ℝ) *
        (wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hTT ?_
      ((weight_integrable_leaf_ib N A lam T χ Nv hT).const_mul _)
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [norm_mul, hs]
    have := hJ N A lam T (le_trans (le_max_right _ _) hN) hA1 hA2 hT t ht.1.le ht.2
    calc ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ * ‖innerJ_ib N A lam t‖
        ≤ ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ * (K * (N : ℝ) ^ (-(1 / 2) : ℝ) * wt38 N A lam t) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  have hR : ∫ t in (-T)..T, K * (N : ℝ) ^ (-(1 / 2) : ℝ) *
        (wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖)
      = K * (N : ℝ) ^ (-(1 / 2) : ℝ) * ∫ t in Set.Icc (-T) T,
        wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖ := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hTT,
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hR] at hbound
  rw [norm_mul]
  have hc : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one]
    simp [abs_of_pos Real.pi_pos]
  rw [hc]
  calc 1 / (2 * π) * ‖∫ t in (-T)..T, Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        innerJ_ib N A lam t‖
      ≤ 1 / (2 * π) * (K * (N : ℝ) ^ (-(1 / 2) : ℝ) * ∫ t in Set.Icc (-T) T,
          wt38 N A lam t * ‖Fprod Nv χ (1 / 2 + t * Complex.I)‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

/-- `innerBound_leaf_ps` of PartialSum1122d.lean, from the three LEAFs above. -/
theorem innerBound_split_ib (h1 : Lemma1) : InnerBound_ps := innerBound_of_leaves_ib h1

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.innerBound_of_leaves_ib
