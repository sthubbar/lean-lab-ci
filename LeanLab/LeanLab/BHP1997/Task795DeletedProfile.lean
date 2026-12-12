/-
P0069 page 53, regularity of the deleted Buchstab integral.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129DeletedDensitySplit
import LeanLab.BHP1997.BuchstabIntegral517

namespace LeanLab.BHP1997.Task795

open Classical MeasureTheory Set DecompC165d
open LeanLab.ChenDoubleSieve.Wu04Functional
open scoped ENNReal

private theorem deleted_profile_measurable {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) (ε u : ℝ) :
    Measurable fun q : ℝ × ℝ × ℝ => upperDeletedProfileIntegrand ω ε u q.1 q.2.1 q.2.2 := by
  unfold upperDeletedProfileIntegrand
  have he : MeasurableSet {q : ℝ × ℝ × ℝ |
      upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
        q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2} := by
    unfold upperPrimeCovered upperPairRegion
    measurability
  unfold upperC1 upperC4 at he
  have harg : Measurable fun q : ℝ × ℝ × ℝ => (u - q.1 - q.2.1 - q.2.2) / q.2.2 := by
    fun_prop
  refine Measurable.ite he (Measurable.ite (measurableSet_lt harg measurable_const)
    measurable_const ?_) measurable_const
  exact ((Decomp514a.two_density_buchstab_measurable hω hz).comp harg).div (by fun_prop)

private theorem deleted_denominator_bounds {ε a b c : ℝ} (hε : 0 ≤ ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) (hc : upperC1 ε ≤ c) (hcb : c ≤ b) (hba : b ≤ a) :
    (1 / 10 : ℝ) ≤ c ∧ (1 / 10000 : ℝ) ≤ a * b * c ^ 2 := by
  have h₀ := (upper_grid_parameters hε hε8).1
  have hc₀ : (1 / 10 : ℝ) ≤ c := by
    unfold upperC1 at hc
    linarith
  have hb₀ := hc₀.trans hcb
  have ha₀ := hb₀.trans hba
  refine ⟨hc₀, ?_⟩
  calc
    (1 / 10000 : ℝ) = (1 / 10) * (1 / 10) * (1 / 10) ^ 2 := by norm_num
    _ ≤ _ := by gcongr

private theorem deleted_profile_integrand_bound {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8) (u a b c : ℝ) :
    ‖upperDeletedProfileIntegrand ω ε u a b c‖ ≤ 10000 := by
  unfold upperDeletedProfileIntegrand
  split_ifs with hdom hu
  · norm_num
  · obtain ⟨_, hd⟩ := deleted_denominator_bounds hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
    have hp := (show (0 : ℝ) < 1 / 10000 by norm_num).trans_le hd
    obtain ⟨hl, hh⟩ := LowerShortC165.buchstab_bounds hω (le_of_not_gt hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hp.le)]
    exact (div_le_div_of_nonneg_right hh hp.le).trans
      ((one_div_le_one_div_of_le (by norm_num) hd).trans_eq (by norm_num))
  · norm_num

private theorem deleted_profile_integrand_difference {ω : ℝ → ℝ} (hω : IsBuchstab ω)
    (hz : ZeroBelowOne ω) {ε : ℝ} (hε : 0 ≤ ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {u v : ℝ} (huv : u ≤ v) (a b c : ℝ) :
    ‖upperDeletedProfileIntegrand ω ε v a b c - upperDeletedProfileIntegrand ω ε u a b c‖ ≤
      100000 * (v - u) + (Ioc ((u - a - b) / 2) ((v - a - b) / 2)).indicator
        (fun _ => (10000 : ℝ)) c := by
  let S := Ioc ((u - a - b) / 2) ((v - a - b) / 2)
  have hI : 0 ≤ S.indicator (fun _ => (10000 : ℝ)) c :=
    indicator_nonneg (fun _ _ => by norm_num) _
  have hbase : 0 ≤ 100000 * (v - u) := by positivity
  change _ ≤ 100000 * (v - u) + S.indicator (fun _ => (10000 : ℝ)) c
  rw [upperDeletedProfileIntegrand, upperDeletedProfileIntegrand]
  split_ifs with hdom hv hu hu
  · simp
    linarith
  · obtain ⟨hc, _⟩ := deleted_denominator_bounds hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
    have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 10).trans_le hc
    have hv' := (div_lt_iff₀ hc₀).mp hv
    have hu' := (le_div_iff₀ hc₀).mp (le_of_not_gt hu)
    linarith
  · have hs : c ∈ S := by
      obtain ⟨hc, _⟩ := deleted_denominator_bounds hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
      have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 10).trans_le hc
      have hv' := (le_div_iff₀ hc₀).mp (le_of_not_gt hv)
      have hu' := (div_lt_iff₀ hc₀).mp hu
      exact ⟨by linarith, by linarith⟩
    rw [sub_zero, indicator_of_mem hs]
    have hb := deleted_profile_integrand_bound hω hε hε8 v a b c
    rw [upperDeletedProfileIntegrand, ite_eq_left hdom, ite_eq_right hv] at hb
    linarith
  · obtain ⟨hc, hd⟩ := deleted_denominator_bounds hε hε8 hdom.1 hdom.2.1 hdom.2.2.1
    have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 1 / 10).trans_le hc
    have hd₀ : 0 < a * b * c ^ 2 := (by norm_num : (0 : ℝ) < 1 / 10000).trans_le hd
    have hl := LowerShortC165.buchstab_lipschitz_abs hω hz (le_of_not_gt hv) (le_of_not_gt hu)
    rw [div_sub_div_same, Real.norm_eq_abs, abs_div, abs_of_pos hd₀]
    refine le_trans ?_ (le_add_of_nonneg_right hI)
    apply (div_le_iff₀ hd₀).mpr
    apply hl.trans
    rw [div_sub_div_same, abs_div, abs_of_pos hc₀]
    rw [show v - a - b - c - (u - a - b - c) = v - u by ring, abs_of_nonneg (sub_nonneg.mpr huv)]
    apply (div_le_iff₀ hc₀).mpr
    have hprod : (1 / 100000 : ℝ) ≤ (a * b * c ^ 2) * c := by
      calc
        (1 / 100000 : ℝ) = (1 / 10000) * (1 / 10) := by norm_num
        _ ≤ _ := mul_le_mul hd hc (by norm_num) hd₀.le
    calc
      v - u = 100000 * (v - u) * (1 / 100000 : ℝ) := by ring
      _ ≤ 100000 * (v - u) * ((a * b * c ^ 2) * c) :=
        mul_le_mul_of_nonneg_left hprod hbase
      _ = _ := by ring
  · simpa using add_nonneg hbase hI

private theorem finite_profile_difference {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {C : ℝ} (hC : 0 ≤ C) (hμ : μ.real univ ≤ 1) (h : ∀ t, ‖f t - g t‖ ≤ C) :
    ‖(∫ t, f t ∂μ) - ∫ t, g t ∂μ‖ ≤ C := by
  rw [← integral_sub hf hg]
  exact (norm_integral_le_of_norm_le_const (C := C) (Filter.Eventually.of_forall h)).trans
    (mul_le_of_le_one_right hC hμ)

/-- P0069 page 53, deleted integral for the upper coefficient.
The moving Buchstab argument gives a Lipschitz profile in the total exponent.
An indicator of the moving slab controls the single jump of the integrand. -/
theorem deleted_profile_lipschitz : type_of% @DecompC165d.upslack_deleted_profile_lipschitz := by
  intro ω hω hz ε hε hε8
  let lo := upperGridReal 0
  let hi := upperGridReal 64
  let U := Ioc lo hi
  let μ := volume.restrict U
  have hfin : volume U < ∞ := by
    change volume (Ioc lo hi) < ∞
    exact measure_Ioc_lt_top
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hfin⟩
  have hlo : lo ≤ hi := by norm_num [lo, hi, upperGridReal, upperGridPoint]
  have hμ : μ.real univ ≤ 1 := by
    change (volume.restrict (Ioc lo hi)).real univ ≤ _
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hlo]
    norm_num [lo, hi, upperGridReal, upperGridPoint]
  let f (u : ℝ) (q : ℝ × ℝ × ℝ) := upperDeletedProfileIntegrand ω ε u q.1 q.2.1 q.2.2
  let F (u : ℝ) (p : ℝ × ℝ) := ∫ c, f u (p.1, p.2, c) ∂μ
  let G (u a : ℝ) := ∫ b, F u (a, b) ∂μ
  have hfm (u : ℝ) : Measurable (f u) := deleted_profile_measurable hω hz ε u
  have hF (u : ℝ) : StronglyMeasurable (F u) := by
    exact ((hfm u).comp (by fun_prop :
      Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))).stronglyMeasurable.integral_prod_right'
  have hG (u : ℝ) : StronglyMeasurable (G u) := (hF u).integral_prod_right'
  have hb (u : ℝ) (q : ℝ × ℝ × ℝ) : ‖f u q‖ ≤ 10000 :=
    deleted_profile_integrand_bound hω hε.le hε8 u q.1 q.2.1 q.2.2
  have hfi (u a b : ℝ) : Integrable (fun c => f u (a, b, c)) μ :=
    Integrable.of_bound ((hfm u).comp (by fun_prop)).aestronglyMeasurable 10000
      (Filter.Eventually.of_forall (fun c => hb u (a, b, c)))
  have hFb (u : ℝ) (p : ℝ × ℝ) : ‖F u p‖ ≤ 10000 := by
    exact (norm_integral_le_of_norm_le_const (C := 10000)
      (Filter.Eventually.of_forall (fun c => hb u (p.1, p.2, c)))).trans
      (mul_le_of_le_one_right (by norm_num) hμ)
  have hFi (u a : ℝ) : Integrable (fun b => F u (a, b)) μ :=
    Integrable.of_bound ((hF u).measurable.comp (by fun_prop)).aestronglyMeasurable 10000
      (Filter.Eventually.of_forall (fun b => hFb u (a, b)))
  have hGb (u a : ℝ) : ‖G u a‖ ≤ 10000 := by
    exact (norm_integral_le_of_norm_le_const (C := 10000)
      (Filter.Eventually.of_forall (fun b => hFb u (a, b)))).trans
      (mul_le_of_le_one_right (by norm_num) hμ)
  have hGi (u : ℝ) : Integrable (G u) μ :=
    Integrable.of_bound (hG u).aestronglyMeasurable 10000 (Filter.Eventually.of_forall (hGb u))
  have hprofile (u : ℝ) : upperDeletedProfile ω ε u = ∫ a, G u a ∂μ := by
    change (∫ a in lo..hi, ∫ b in lo..hi, ∫ c in lo..hi,
      upperDeletedProfileIntegrand ω ε u a b c) = _
    simp only [intervalIntegral.integral_of_le hlo, G, F, f, μ, U]
  have hdiff (u v : ℝ) (huv : u ≤ v) (a b : ℝ) :
      ‖F v (a, b) - F u (a, b)‖ ≤ 105000 * (v - u) := by
    let S := Ioc ((u - a - b) / 2) ((v - a - b) / 2)
    let cst := 100000 * (v - u)
    let g := S.indicator (fun _ => (10000 : ℝ))
    have hS : MeasurableSet S := measurableSet_Ioc
    have hg : Integrable g μ := (integrable_const _).indicator hS
    have hsub : μ.real S ≤ (v - u) / 2 := by
      rw [measureReal_restrict_apply hS]
      have he : volume.real S = (v - u) / 2 := by
        rw [Real.volume_real_Ioc_of_le (by linarith)]
        ring
      rw [← he]
      exact ENNReal.toReal_mono measure_Ioc_lt_top.ne (measure_mono inter_subset_left)
    have hcst : 0 ≤ cst := by dsimp [cst]; positivity
    change ‖(∫ c, f v (a, b, c) ∂μ) - ∫ c, f u (a, b, c) ∂μ‖ ≤ _
    rw [← integral_sub (hfi v a b) (hfi u a b)]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ c, cst + g c ∂μ := integral_mono ((hfi v a b).sub (hfi u a b)).norm
        ((integrable_const cst).add hg)
        (fun c => deleted_profile_integrand_difference hω hz hε.le hε8 huv a b c)
      _ = cst * μ.real univ + 10000 * μ.real S := by
        rw [integral_add (integrable_const cst) hg, integral_const, smul_eq_mul, mul_comm _ cst]
        dsimp only [g]
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm _ (10000 : ℝ)]
      _ ≤ _ := by
        have h1 := mul_le_of_le_one_right hcst hμ
        have h2 := mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 10000)
        dsimp [cst] at h1 ⊢
        linarith
  have hmain (u v : ℝ) (huv : u ≤ v) :
      ‖upperDeletedProfile ω ε v - upperDeletedProfile ω ε u‖ ≤ 105000 * (v - u) := by
    have hh : 0 ≤ 105000 * (v - u) := by positivity
    have hmiddle (a : ℝ) : ‖G v a - G u a‖ ≤ 105000 * (v - u) :=
      finite_profile_difference (hFi v a) (hFi u a) hh hμ (hdiff u v huv a)
    rw [hprofile, hprofile]
    exact finite_profile_difference (hGi v) (hGi u) hh hμ hmiddle
  refine ⟨105000, by norm_num, ?_⟩
  intro u _ _ v _ _
  rcases le_total v u with h | h
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] using hmain v u h
  · rw [abs_sub_comm (upperDeletedProfile ω ε u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [Real.norm_eq_abs] using hmain u v h

end LeanLab.BHP1997.Task795
