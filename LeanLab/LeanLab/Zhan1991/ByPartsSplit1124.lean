/-
P0068 Zhan 1991, the LEAF `byParts_leaf_ps` of PartialSum1122d.lean, page 264 the display after
"Hence", step S2 first half, split into two cited LEAF steps: the derivative of the line integral
`Vline` in `u`, and the continuity of that derivative. The integration by parts itself, with
`Vline(N - A) = 0`, is PROVED here from the two LEAFs as `byParts_of_leaves_bp`.
AI-written Lean code, Claude, unit S8-30 of burst-20261124. Checked only by the Lean kernel.
Binary Goldbach is OPEN.
-/
import LeanLab.Zhan1991.PartialSum1122d

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

private lemma Fprod_continuous_bp {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
  unfold Fprod fj
  refine continuous_finsetProd _ fun j _ => continuous_finsetSum _ fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact continuous_const.mul
    ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl hn0))

private lemma cpow_half_ne_zero_bp (t : ℝ) : (((1 / 2 : ℝ) : ℂ) + t * Complex.I) ≠ 0 := by
  intro h
  have hre : ((((1 / 2 : ℝ) : ℂ) + t * Complex.I)).re = 1 / 2 := by simp
  rw [h] at hre
  norm_num at hre

private lemma continuous_cpow_affine_bp (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

private lemma continuous_cpow_affine_sub_bp (x : ℝ) (hx : x ≠ 0) :
    Continuous (fun t : ℝ => (x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hx))

/-- Derivative in `x` of `(x^s - c^s) / s` on `Re s = 1/2`. -/
private lemma cpow_quot_hasDerivAt_bp (c t x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ =>
        (((y : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
          - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
        / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) x := by
  have hsne := cpow_half_ne_zero_bp t
  have h1 := ((hasDerivAt_ofReal_cpow_const hx hsne).sub_const
    ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I))).div_const
      (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
  convert h1 using 1
  field_simp

/-- LEAF: page 264, the display after "The inner integral above can be estimated by Lemma 1":
differentiation of `Vline` under the integral sign in `u > 0`,
`∂_u (1/2π) ∫ F(s) (u^s - (N-A)^s) s⁻¹ dt = (1/2π) ∫ F(s) u^{s-1} dt` on `Re s = 1/2`, `|t| ≤ T`.
Class MEDIUM. -/
theorem vline_hasDeriv_leaf_bp {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q) (N : ℕ)
    (A T u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun v => Vline_ps Nv χ N A (1 / 2) T v)
      ((1 / (2 * π) : ℂ) * ∫ t in (-T)..T, Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (u : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I - 1)) u := by
  classical
  set c : ℝ := (N : ℝ) - A with hcdef
  set Ft : ℝ → ℂ := fun t => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) with hFt
  set F : ℝ → ℝ → ℂ := fun x t => Ft t *
    (((x : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)
        - ((c : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)))
      / (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) with hF
  set F' : ℝ → ℝ → ℂ := fun x t =>
    Ft t * ((x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)) with hF'
  have hFt_cont : Continuous Ft := Fprod_continuous_bp Nv χ
  have hhalf : (0 : ℝ) < u / 2 := by linarith
  have hxpos_of : ∀ x ∈ Set.Ioi (u / 2), (0 : ℝ) < x :=
    fun x hx => lt_trans hhalf hx
  have hcont_int : ∀ x ∈ Set.Ioi (u / 2), Continuous (fun t : ℝ => F x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    rw [hF]
    refine hFt_cont.mul (((continuous_cpow_affine_bp x hx0).sub ?_).div
      (by fun_prop) fun t => cpow_half_ne_zero_bp t)
    by_cases hc0 : (c : ℂ) = 0
    · simpa [hc0] using
        (continuous_const (X := ℝ) (y := (0 : ℂ))).congr fun t =>
          (Complex.zero_cpow (cpow_half_ne_zero_bp t)).symm
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hc0)
  have hcont_int' : ∀ x ∈ Set.Ioi (u / 2), Continuous (fun t : ℝ => F' x t) := by
    intro x hx
    have hx0 : x ≠ 0 := (hxpos_of x hx).ne'
    rw [hF']
    exact hFt_cont.mul (continuous_cpow_affine_sub_bp x hx0)
  have hupos_mem : u ∈ Set.Ioi (u / 2) := by
    change u / 2 < u; linarith
  have hs_mem : Set.Ioi (u / 2) ∈ nhds u := isOpen_Ioi.mem_nhds hupos_mem
  have hF_meas : ∀ᶠ x in nhds u,
      MeasureTheory.AEStronglyMeasurable (F x)
        (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) := by
    filter_upwards [hs_mem] with x hx
    exact (hcont_int x hx).aestronglyMeasurable
  have hF_int : IntervalIntegrable (F u) MeasureTheory.volume (-T) T :=
    (hcont_int u hupos_mem).intervalIntegrable (-T) T
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' u)
      (MeasureTheory.volume.restrict (Set.uIoc (-T) T)) :=
    (hcont_int' u hupos_mem).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (u / 2), ‖F' x t‖ ≤ ‖Ft t‖ * (u / 2) ^ (-(1 / 2) : ℝ) := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    have hnorm : ‖(x : ℂ) ^ ((((1 / 2 : ℝ) : ℂ) + t * Complex.I) - 1)‖
        = x ^ (-(1 / 2) : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
      norm_num
    rw [hF', norm_mul, hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hhalf (le_of_lt hx) (by norm_num))
      (norm_nonneg _)
  have hbound_int : IntervalIntegrable
      (fun t : ℝ => ‖Ft t‖ * (u / 2) ^ (-(1 / 2) : ℝ)) MeasureTheory.volume (-T) T :=
    (hFt_cont.norm.mul_const _).intervalIntegrable (-T) T
  have hdiff : ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), t ∈ Set.uIoc (-T) T →
      ∀ x ∈ Set.Ioi (u / 2), HasDerivAt (fun x => F x t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hxpos : (0 : ℝ) < x := hxpos_of x hx
    rw [hF, hF']
    exact (cpow_quot_hasDerivAt_bp c t x hxpos.ne').const_mul (Ft t)
  obtain ⟨-, hderiv⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := u) (s := Set.Ioi (u / 2)) (a := -T) (b := T)
    (bound := fun t => ‖Ft t‖ * (u / 2) ^ (-(1 / 2) : ℝ))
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

/-- LEAF: page 264, the same display: the derivative `(1/2π) ∫_{-T}^{T} F(1/2+it) u^{-1/2+it} dt`
is continuous in `u > 0`, the integrand being continuous in `(t, u)` on the compact range of `t`.
Class EASY. -/
theorem vline_deriv_continuous_leaf_bp {q : ℕ} (Nv : Fin 20 → ℝ) (χ : DirichletCharacter ℂ q)
    (T : ℝ) :
    ContinuousOn (fun u : ℝ => (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
        Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          (u : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I - 1)) (Set.Ioi 0) := by
  have hF : Continuous (fun t : ℝ => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
    unfold Fprod fj
    refine continuous_finsetProd _ (fun j _ => continuous_finsetSum _ (fun n hn => ?_))
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    refine continuous_const.mul ?_
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg.const_cpow
      (Or.inl hn0)
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ =>
      Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) *
        (((p.1 : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + p.2 * Complex.I - 1)) := by
    refine (hF.comp continuous_snd).mul ?_
    refine Continuous.cpow (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
      ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).sub
        continuous_const) (fun p => Complex.ofReal_mem_slitPlane.mpr p.1.2)
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
      (f := fun (u : Set.Ioi (0 : ℝ)) (t : ℝ) => Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (((u : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I - 1)) hc (-T) T)

theorem hasDerivAt_ee_lin_bp (lam t : ℝ) :
    HasDerivAt (fun u : ℝ => ee (lam * u)) (2 * π * Complex.I * lam * ee (lam * t)) t := by
  have h1 : HasDerivAt (fun u : ℝ => ((lam * u : ℝ) : ℂ)) (lam : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul lam).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul (2 * π * Complex.I)).cexp
  unfold ee
  convert h2 using 1
  ring

/-- PROVED from the two LEAFs: `ByParts_ps`, integration by parts on `[N - A, N]` with
`Vline(N - A) = 0`, page 264. -/
theorem byParts_of_leaves_bp : ByParts_ps := by
  refine ⟨2, ?_⟩
  intro N A lam T q χ Nv hN hA1 hA2 hT
  have hN2 : (2 : ℝ) ≤ N := hN
  have hAN : A < N := by
    refine lt_of_le_of_lt hA2 ?_
    have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < N by linarith)
      (show (2 / 3 : ℝ) < 1 by norm_num)
    rwa [Real.rpow_one] at this
  have ha : 0 < (N : ℝ) - A := by linarith
  have hab : (N : ℝ) - A ≤ N := by linarith
  set V : ℝ → ℂ := fun v => Vline_ps Nv χ N A (1 / 2) T v with hV
  set D : ℝ → ℂ := fun u => (1 / (2 * π) : ℂ) * ∫ t in (-T)..T,
    Fprod Nv χ (((1 / 2 : ℝ) : ℂ) + t * Complex.I) *
      (u : ℂ) ^ (((1 / 2 : ℝ) : ℂ) + t * Complex.I - 1) with hD
  set w : ℝ → ℂ := fun u => 2 * π * Complex.I * lam * ee (lam * u) with hw
  have hpos : ∀ x ∈ Set.uIcc ((N : ℝ) - A) N, 0 < x := by
    intro x hx; rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]
  have hVd : ∀ x ∈ Set.uIcc ((N : ℝ) - A) N, HasDerivAt V (D x) x :=
    fun x hx => vline_hasDeriv_leaf_bp Nv χ N A T x (hpos x hx)
  have hed : ∀ x ∈ Set.uIcc ((N : ℝ) - A) N, HasDerivAt (fun u => ee (lam * u)) (w x) x :=
    fun x _ => hasDerivAt_ee_lin_bp lam x
  have hVc : ContinuousOn V (Set.uIcc ((N : ℝ) - A) N) :=
    fun x hx => (hVd x hx).continuousAt.continuousWithinAt
  have hwc : Continuous w := by simp only [hw, ee]; fun_prop
  have hDc : ContinuousOn D (Set.uIcc ((N : ℝ) - A) N) :=
    (vline_deriv_continuous_leaf_bp Nv χ T).mono (fun x hx => hpos x hx)
  have hVw : IntervalIntegrable (fun u => V u * w u) MeasureTheory.volume ((N : ℝ) - A) N :=
    (hVc.mul hwc.continuousOn).intervalIntegrable
  refine ⟨hVw, ?_⟩
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hVd hed
    hDc.intervalIntegrable hwc.continuousOn.intervalIntegrable
  have hV0 : V ((N : ℝ) - A) = 0 := by simp [hV, Vline_ps]
  have hderiv : ∫ u in ((N : ℝ) - A)..N, deriv V u * ee (lam * u)
      = ∫ u in ((N : ℝ) - A)..N, D u * ee (lam * u) :=
    intervalIntegral.integral_congr fun x hx => by simp only [(hVd x hx).deriv]
  change V N * ee (lam * N) - ∫ u in ((N : ℝ) - A)..N, V u * w u
    = ∫ u in ((N : ℝ) - A)..N, deriv V u * ee (lam * u)
  rw [hderiv, hibp, hV0]
  ring

/-- `byParts_leaf_ps` of PartialSum1122d.lean, from the two LEAFs above. -/
theorem byParts_split_bp : ByParts_ps := byParts_of_leaves_bp

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.vline_hasDeriv_leaf_bp
#print axioms LeanLab.Zhan1991.hasDerivAt_ee_lin_bp
#print axioms LeanLab.Zhan1991.byParts_of_leaves_bp
