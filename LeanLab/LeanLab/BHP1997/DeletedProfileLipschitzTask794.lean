/-
P0069 page 53. The deleted integral with varying total exponent is Lipschitz.
The moving cutoff is handled by the length of its interval in the last coordinate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129DeletedDensitySplit
import LeanLab.BHP1997.UpperDeletedIntegrable
import LeanLab.BHP1997.Decomp514a

namespace LeanLab.BHP1997.DecompC165d
open Classical MeasureTheory Set
open LeanLab.ChenDoubleSieve.Wu04Functional

/-- P0069 page 53. Joint measurability of the deleted integrand at a fixed
total exponent. -/
private theorem deleted_profile_measurable_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) (ε u : ℝ) :
    Measurable (fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε u p.1 p.2.1 p.2.2) := by
  have hm : Measurable ω := by
    have h : ω = (Set.Ici (1 : ℝ)).piecewise ω (fun _ => 0) := by
      funext t
      by_cases ht : t ∈ Set.Ici (1 : ℝ)
      · rw [Set.piecewise_eq_of_mem _ _ _ ht]
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        exact hz t (not_le.mp ht)
    rw [h]
    exact hω.1.measurable_piecewise continuousOn_const measurableSet_Ici
  unfold upperDeletedProfileIntegrand
  refine Measurable.ite (measurableSet_setOfPred.mpr (upper_deleted_region_measurable ε)) ?_
    measurable_const
  refine Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const ?_
  fun_prop

/-- P0069 page 53. The denominator of the deleted integrand is bounded away
from zero throughout its support. -/
private theorem deleted_profile_denom_task794 {ε a b c : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hc : upperC1 ε ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (1 / 10 : ℝ) ≤ c ∧ (1 / 10 : ℝ) ^ (4 : ℕ) ≤ a * b * c ^ 2 := by
  have h0 : (1 / 10 : ℝ) ≤ c := by
    unfold upperC1 at hc
    linarith
  refine ⟨h0, ?_⟩
  rw [show (1/10 : ℝ) ^ (4 : ℕ) = (1/10) * (1/10) * (1/10)^2 by ring]
  have ha := h0.trans (hcb.trans hba)
  have hb := h0.trans hcb
  gcongr

/-- P0069 page 53. The extended Buchstab bound gives a uniform bound for
the variable exponent integrand. -/
private theorem deleted_profile_bound_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (u a b c : ℝ) : ‖upperDeletedProfileIntegrand ω ε u a b c‖ ≤ 10000 := by
  unfold upperDeletedProfileIntegrand
  split_ifs with hdom hu
  · norm_num
  · obtain ⟨hc, hcb, hba, _, _⟩ := hdom
    obtain ⟨_, hd⟩ := deleted_profile_denom_task794 hε hε8 hc hcb hba
    have hd0 : 0 < a * b * c ^ 2 := by norm_num at hd; linarith
    have hw : 0 ≤ ω ((u - a - b - c) / c) := buchstab_nonneg hω (le_of_not_gt hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hw hd0.le)]
    apply (div_le_iff₀ hd0).mpr
    have h1 := extended_buchstab_le_one hω hz ((u - a - b - c) / c)
    norm_num at hd
    linarith
  · norm_num

/-- P0069 page 53. Below both cutoffs the Buchstab argument varies
Lipschitzly. Across the cutoff in the last variable the jump has bounded size. -/
private theorem deleted_profile_difference_task794 {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {u v : ℝ} (huv : u ≤ v) (a b c : ℝ) :
    ‖upperDeletedProfileIntegrand ω ε u a b c - upperDeletedProfileIntegrand ω ε v a b c‖ ≤
      100000 * (v - u) + (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)).indicator
        (fun _ => (10000 : ℝ)) c := by
  have hsum : 0 ≤ 100000 * (v - u) +
      (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)).indicator (fun _ => (10000 : ℝ)) c :=
    add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) (Set.indicator_nonneg (fun _ _ => by norm_num) _)
  by_cases hdom : upperC1 ε ≤ c ∧ c ≤ b ∧ b ≤ a ∧ a ≤ upperC4 ε ∧ ¬upperPrimeCovered ε a b c
  · obtain ⟨hc, hd⟩ := deleted_profile_denom_task794 hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
    have hc0 : 0 < c := by linarith
    have hd0 : 0 < a * b * c ^ 2 := by norm_num at hd; linarith
    let z := fun t : ℝ => (t - a - b - c) / c
    have hzv : z u ≤ z v := div_le_div_of_nonneg_right (by linarith) hc0.le
    have hcut (t : ℝ) : z t < 1 ↔ (t - a - b) / 2 < c := by
      dsimp [z]
      rw [div_lt_iff₀ hc0]
      constructor <;> intro h <;> linarith
    change ‖upperDeletedProfileIntegrand ω ε u a b c - upperDeletedProfileIntegrand ω ε v a b c‖ ≤ _
    unfold upperC1 upperC4 at hdom
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_left hdom, ite_eq_left hdom]
    change ‖(if z u < 1 then 0 else ω (z u) / _) - (if z v < 1 then 0 else ω (z v) / _)‖ ≤ _
    by_cases h₁ : z u < 1
    · by_cases h₂ : z v < 1
      · simpa only [h₁, h₂, ↓reduceIte, sub_self, norm_zero] using hsum
      · have hstrip : c ∈ Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2) :=
          ⟨(hcut u).mp h₁, le_of_not_gt (fun h => h₂ ((hcut v).mpr h))⟩
        rw [ite_eq_left h₁, ite_eq_right h₂, zero_sub, norm_neg, Set.indicator_of_mem hstrip]
        have hb := deleted_profile_bound_task794 hω hz hε hε8 v a b c
        unfold upperDeletedProfileIntegrand at hb
        rw [ite_eq_left hdom] at hb
        change ‖if z v < 1 then 0 else ω (z v) / _‖ ≤ 10000 at hb
        rw [ite_eq_right h₂] at hb
        linarith
    · have h₂ : ¬ z v < 1 := fun h => h₁ (hzv.trans_lt h)
      rw [ite_eq_right h₁, ite_eq_right h₂, ← sub_div, norm_div]
      simp only [Real.norm_eq_abs, abs_of_pos hd0]
      have hωd := Decomp514a.two_density_buchstab_lipschitz hω hz (le_of_not_gt h₁) hzv
      have hzD : z v - z u = (v - u) / c := by dsimp [z]; rw [← sub_div]; congr 1; ring
      rw [hzD] at hωd
      have hcD : (1 / 10 : ℝ) * (1 / 10) ^ (4 : ℕ) ≤ c * (a * b * c ^ 2) := by gcongr
      have hfirst : |ω (z u) - ω (z v)| / (a * b * c ^ 2) ≤ 100000 * (v - u) := calc
        _ ≤ ((v - u) / c) / (a * b * c ^ 2) := div_le_div_of_nonneg_right hωd hd0.le
        _ = (v - u) / (c * (a * b * c ^ 2)) := by rw [div_div]
        _ ≤ (v - u) / ((1 / 10 : ℝ) * (1 / 10) ^ (4 : ℕ)) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) hcD
        _ = _ := by norm_num; ring
      exact hfirst.trans (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by norm_num) _))
  · unfold upperC1 upperC4 at hdom
    unfold upperDeletedProfileIntegrand
    rw [ite_eq_right hdom, ite_eq_right hdom, sub_self, norm_zero]
    exact hsum

/-- P0069 page 53. The width of the moving cutoff strip controls the
variation of the full deleted profile. This proves the exact Lipschitz leaf. -/
theorem upslack_deleted_profile_lipschitz_task794 : type_of% @upslack_deleted_profile_lipschitz := by
  intro ω hω hz ε hε hε8
  let ν : Measure ℝ := volume.restrict upperBoxSide
  have hν_def : ν.real Set.univ = upperGridReal 64 - upperGridReal 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    simp [upperBoxSide, Real.volume_Ioc, sub_nonneg.mpr upper_grid_box_le]
  have hν_le : ν.real Set.univ ≤ 1 := by
    rw [hν_def]
    norm_num [upperGridReal, upperGridPoint]
  have : IsFiniteMeasure ν := by
    constructor
    simpa only [ν, Measure.restrict_apply_univ, upperBoxSide] using
      (measure_Ioc_lt_top : volume (Set.Ioc (upperGridReal 0) (upperGridReal 64)) < ⊤)
  let f (t : ℝ) := fun p : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε t p.1 p.2.1 p.2.2
  have hf (t : ℝ) : Measurable (f t) := deleted_profile_measurable_task794 hω hz ε t
  have hb (t : ℝ) (p : ℝ × ℝ × ℝ) : ‖f t p‖ ≤ 10000 :=
    deleted_profile_bound_task794 hω hz hε hε8 t p.1 p.2.1 p.2.2
  have hInt (t : ℝ) : Integrable (f t) (ν.prod (ν.prod ν)) :=
    Integrable.of_bound (hf t).aestronglyMeasurable _ (Filter.Eventually.of_forall (hb t))
  have hSlice (t a : ℝ) : Integrable (fun bc : ℝ × ℝ => f t (a, bc)) (ν.prod ν) :=
    Integrable.of_bound ((hf t).comp (measurable_prodMk_left (x := a))).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun bc => hb t (a, bc))
  have hLine (t a b : ℝ) : Integrable (fun c : ℝ => f t (a, b, c)) ν :=
    Integrable.of_bound ((hf t).comp (by fun_prop :
      Measurable fun c : ℝ => (a, b, c))).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun c => hb t (a, b, c))
  have hForm (t : ℝ) : upperDeletedProfile ω ε t = ∫ p, f t p ∂(ν.prod (ν.prod ν)) := by
    unfold upperDeletedProfile
    simp_rw [intervalIntegral.integral_of_le upper_grid_box_le]
    rw [integral_prod _ (hInt t)]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [integral_prod _ (hSlice t a)]
    rfl
  have horder {u v : ℝ} (huv : u ≤ v) :
      |upperDeletedProfile ω ε u - upperDeletedProfile ω ε v| ≤ 105000 * (v - u) := by
    let F := fun p => ‖f u p - f v p‖
    have hF : Integrable F (ν.prod (ν.prod ν)) := ((hInt u).sub (hInt v)).norm
    have hFslice (a : ℝ) : Integrable (fun bc : ℝ × ℝ => F (a, bc)) (ν.prod ν) :=
      ((hSlice u a).sub (hSlice v a)).norm
    have hFline (a b : ℝ) : Integrable (fun c : ℝ => F (a, b, c)) ν :=
      ((hLine u a b).sub (hLine v a b)).norm
    have hLineBound (a b : ℝ) : (∫ c, F (a, b, c) ∂ν) ≤ 105000 * (v - u) := by
      let E := Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)
      have hE : MeasurableSet E := measurableSet_Ioc
      let g := E.indicator (fun _ => (10000 : ℝ))
      have hEfin : volume E ≠ ⊤ :=
        (measure_Ioc_lt_top : volume (Set.Ioc ((u - a - b) / 2) ((v - a - b) / 2)) < ⊤).ne
      have hgi : Integrable g volume := by
        dsimp only [g]
        rw [integrable_indicator_iff hE]
        exact integrableOn_const hEfin
      have hg₀ : 0 ≤ᵐ[volume] g :=
        Filter.Eventually.of_forall (Set.indicator_nonneg (fun _ _ => by norm_num))
      have hvol : volume.real E = (v - u) / 2 := by
        rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal]
        · ring
        · linarith
      calc
        _ ≤ ∫ c, (100000 * (v - u) + g c) ∂ν :=
          integral_mono (hFline a b) ((integrable_const _).add (hgi.mono_measure Measure.restrict_le_self))
            (fun c => deleted_profile_difference_task794 hω hz hε hε8 huv a b c)
        _ = ν.real Set.univ * (100000 * (v - u)) + (∫ c, g c ∂ν) := by
          rw [integral_add (integrable_const _) (hgi.mono_measure Measure.restrict_le_self), integral_const,
            smul_eq_mul]
        _ ≤ 1 * (100000 * (v - u)) + (∫ c, g c ∂volume) :=
          add_le_add (mul_le_mul_of_nonneg_right hν_le (by linarith))
            (integral_mono_measure Measure.restrict_le_self hg₀ hgi)
        _ = _ := by
          dsimp only [g]
          rw [integral_indicator_const _ hE, smul_eq_mul, hvol]
          ring
    have hFint : (∫ p, F p ∂(ν.prod (ν.prod ν))) ≤ 105000 * (v - u) := by
      rw [integral_prod _ hF]
      have hInner (a : ℝ) : (∫ bc, F (a, bc) ∂(ν.prod ν)) ≤ 105000 * (v - u) := by
        rw [integral_prod _ (hFslice a)]
        calc
          _ ≤ ∫ _ : ℝ, 105000 * (v - u) ∂ν :=
            integral_mono (hFslice a).integral_prod_left (integrable_const _) (hLineBound a)
          _ ≤ _ := by
            rw [integral_const, smul_eq_mul]
            exact mul_le_of_le_one_left (by linarith) hν_le
      calc
        _ ≤ ∫ _ : ℝ, 105000 * (v - u) ∂ν := integral_mono hF.integral_prod_left (integrable_const _) hInner
        _ ≤ _ := by
          rw [integral_const, smul_eq_mul]
          exact mul_le_of_le_one_left (by linarith) hν_le
    rw [hForm, hForm, ← integral_sub (hInt u) (hInt v), ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hFint
  refine ⟨105000, by norm_num, fun u _ _ v _ _ => ?_⟩
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact horder h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm]
    exact horder h

end LeanLab.BHP1997.DecompC165d
