/-
P0069 page 43, display 5.1. An auxiliary estimate for the exponential
average of window energies after normalizing the window length to one.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.BHP1997
open MeasureTheory Set

/-- If a nonnegative window energy satisfies the two-window inequality, its
exponential average is bounded by sixteen times its average over lengths
zero through one. -/
theorem exp_window_energy_integral_le {J : ℝ → ℝ}
    (hcont : Continuous J) (hnonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ J s)
    (hsplit : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → J (s + t) ≤ 2 * J s + 2 * J t)
    (hint : IntegrableOn (fun s : ℝ => Real.exp (-s) * J s) (Ioi 0)) :
    (∫ s in Ioi 0, Real.exp (-s) * J s) ≤ 16 * ∫ s in (0 : ℝ)..1, J s := by
  let f : ℝ → ℝ := fun s => Real.exp (-s) * J s
  let M := ∫ s in (0 : ℝ)..1, J s
  let I := ∫ s in Ioi 0, f s
  have hf : Continuous f := Real.continuous_exp.comp continuous_neg |>.mul hcont
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hM : J 1 ≤ 4 * M := by
    have hrev : Continuous (fun s : ℝ => J (1 - s)) :=
      hcont.comp (continuous_const.sub continuous_id)
    have hpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : J 1 ≤ 2 * J s + 2 * J (1 - s) := by
      have h := hsplit s (1 - s) hs.1 (sub_nonneg.mpr hs.2)
      rwa [show s + (1 - s) = 1 by ring] at h
    have h := intervalIntegral.integral_mono_on (μ := volume) h0
      (continuous_const.intervalIntegrable _ _)
      (((hcont.const_mul 2).add (hrev.const_mul 2)).intervalIntegrable _ _) hpoint
    have hrevInt : (∫ s in (0 : ℝ)..1, J (1 - s)) = M := by
      simp [M]
    simp only [Pi.add_apply] at h
    rw [intervalIntegral.integral_const, sub_zero, one_smul,
      intervalIntegral.integral_add ((hcont.const_mul 2).intervalIntegrable _ _)
        ((hrev.const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hrevInt] at h
    change J 1 ≤ 2 * M + 2 * M at h
    linarith
  have hhead : (∫ s in (0 : ℝ)..1, f s) ≤ M := by
    apply intervalIntegral.integral_mono_on (μ := volume) h0 (hf.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
    intro s hs
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)
    simpa [f] using mul_le_mul_of_nonneg_right he (hnonneg s hs.1)
  let shift : ℝ → ℝ := fun s => s + (-1)
  have hpre : shift ⁻¹' Ioi (0 : ℝ) = Ioi 1 := by
    ext s
    change 0 < s + (-1 : ℝ) ↔ 1 < s
    constructor <;> intro h <;> linarith
  have hemb : MeasurableEmbedding shift :=
    (Homeomorph.addRight (-1 : ℝ)).isClosedEmbedding.measurableEmbedding
  have hpres : MeasurePreserving shift volume volume :=
    measurePreserving_add_right volume (-1 : ℝ)
  have hshiftF : IntegrableOn (fun s => f (shift s)) (Ioi 1) := by
    have h := (hpres.integrableOn_comp_preimage hemb (s := Ioi (0 : ℝ))).mpr
      (show IntegrableOn f (Ioi 0) from hint)
    rw [hpre] at h
    exact h
  have hshiftE : IntegrableOn (fun s => Real.exp (-(shift s))) (Ioi 1) := by
    have h := (hpres.integrableOn_comp_preimage hemb (s := Ioi (0 : ℝ))).mpr
      (integrableOn_exp_neg_Ioi 0)
    rw [hpre] at h
    exact h
  have hshiftF_int : (∫ s in Ioi 1, f (shift s)) = I := by
    simpa only [hpre, I] using hpres.setIntegral_preimage_emb hemb f (Ioi 0)
  have hshiftE_int : (∫ s in Ioi 1, Real.exp (-(shift s))) = 1 := by
    have h := hpres.setIntegral_preimage_emb hemb (fun s => Real.exp (-s)) (Ioi 0)
    rw [hpre, integral_exp_neg_Ioi_zero] at h
    exact h
  have hf_tail : IntegrableOn f (Ioi 1) := hint.mono_set (Ioi_subset_Ioi h0)
  have htail : (∫ s in Ioi 1, f s) ≤ (2 * Real.exp (-1)) * (J 1 + I) := by
    have hshiftJ := hshiftE.const_mul (J 1)
    have hb := (hshiftJ.add hshiftF).const_mul (2 * Real.exp (-1))
    calc
      _ ≤ ∫ s in Ioi 1, (2 * Real.exp (-1)) *
          (J 1 * Real.exp (-(shift s)) + f (shift s)) := by
        apply setIntegral_mono_on hf_tail hb measurableSet_Ioi
        intro s hs
        have hshift0 : 0 ≤ shift s := by dsimp [shift]; linarith [mem_Ioi.mp hs]
        have hj := hsplit 1 (shift s) h0 hshift0
        have hsum : 1 + shift s = s := by dsimp [shift]; ring
        rw [hsum] at hj
        have he : Real.exp (-s) = Real.exp (-1) * Real.exp (-(shift s)) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [shift]
          ring
        calc
          f s ≤ Real.exp (-s) * (2 * J 1 + 2 * J (shift s)) :=
            mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le
          _ = _ := by
            rw [he]
            simp only [Pi.add_apply, f]
            ring
      _ = _ := by
        rw [integral_const_mul, integral_add hshiftJ hshiftF,
          integral_const_mul, hshiftE_int, hshiftF_int, mul_one]
  have hdecomp :
      I = (∫ s in (0 : ℝ)..1, f s) + ∫ s in Ioi 1, f s := by
    dsimp only [I]
    rw [intervalIntegral.integral_of_le h0, ← Ioc_union_Ioi_eq_Ioi h0,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) hf_tail]
  have hi0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun s hs =>
    mul_nonneg (Real.exp_pos _).le (hnonneg s (mem_Ioi.mp hs).le)
  have hr : Real.exp (-1) ≤ (3 / 8 : ℝ) := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have htail' := htail.trans (mul_le_mul_of_nonneg_right
    (show 2 * Real.exp (-1) ≤ (3 / 4 : ℝ) by linarith)
    (add_nonneg (hnonneg 1 h0) hi0))
  have h := add_le_add hhead htail'
  rw [← hdecomp] at h
  change I ≤ 16 * M
  linarith

open Gallagher605 Linnik.U1394Fejer

/-- Splitting a frequency window gives the two-window energy inequality.
The finitely many possible double counts at the joining endpoint have measure zero. -/
theorem frequency_window_energy_split_le {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∫ u : ℝ, ‖frequencyWindow S a freq (r + s) u‖ ^ 2) ≤
      2 * (∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2) +
      2 * (∫ u : ℝ, ‖frequencyWindow S a freq s u‖ ^ 2) := by
  classical
  let bad := S.image (fun i => freq i - r)
  have hav : ∀ᵐ u : ℝ ∂volume, u ∉ (bad : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.mp (bad.measure_zero volume)
  have hpt : ∀ᵐ u : ℝ ∂volume,
      frequencyWindow S a freq (r + s) u =
        frequencyWindow S a freq r u + frequencyWindow S a freq s (u + r) := by
    filter_upwards [hav] with u hu
    unfold frequencyWindow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    let left := u ∈ Icc (freq i - r) (freq i)
    let right := u + r ∈ Icc (freq i - s) (freq i)
    let whole := u ∈ Icc (freq i - (r + s)) (freq i)
    have hwhole : whole ↔ left ∨ right := by
      constructor
      · rintro ⟨h₁, h₂⟩
        by_cases hv : freq i ≤ u + r
        · exact Or.inl ⟨by linarith, h₂⟩
        · exact Or.inr ⟨by linarith, le_of_lt (lt_of_not_ge hv)⟩
      · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
        · exact ⟨by linarith, h₂⟩
        · exact ⟨by linarith, by linarith⟩
    have hdisj : ¬ (left ∧ right) := by
      rintro ⟨⟨hl, _⟩, ⟨_, hright⟩⟩
      exact hu (Finset.mem_image.mpr ⟨i, hi, by linarith⟩)
    by_cases hl : left
    · have hw := hwhole.mpr (Or.inl hl)
      have hn : ¬ right := fun h => hdisj ⟨hl, h⟩
      simp only [left, right, whole] at hl hn hw
      simp only [Set.indicator_of_mem hw, Set.indicator_of_mem hl,
        Set.indicator_of_notMem hn, add_zero]
    · by_cases hright : right
      · have hw := hwhole.mpr (Or.inr hright)
        simp only [left, right, whole] at hl hright hw
        simp only [Set.indicator_of_mem hw, Set.indicator_of_notMem hl,
          Set.indicator_of_mem hright, zero_add]
      · have hw : ¬ whole := fun h => (hwhole.mp h).elim hl hright
        simp only [left, right, whole] at hl hright hw
        simp only [Set.indicator_of_notMem hw, Set.indicator_of_notMem hl,
          Set.indicator_of_notMem hright, zero_add]
  let J (δ u : ℝ) := ‖frequencyWindow S a freq δ u‖ ^ 2
  have hJ (δ : ℝ) : Integrable (J δ) := integrable_frequencyWindow_energy S a freq δ
  have hpres : MeasurePreserving (fun u : ℝ => u + r) volume volume :=
    measurePreserving_add_right volume r
  have hemb : MeasurableEmbedding (fun u : ℝ => u + r) :=
    (Homeomorph.addRight r).isClosedEmbedding.measurableEmbedding
  have hshift : Integrable (fun u => J s (u + r)) :=
    (hpres.integrable_comp_emb hemb).mpr (hJ s)
  have hshift_int : (∫ u : ℝ, J s (u + r)) = ∫ u : ℝ, J s u :=
    hpres.integral_comp hemb (J s)
  change (∫ u : ℝ, J (r + s) u) ≤ 2 * (∫ u : ℝ, J r u) + 2 * (∫ u : ℝ, J s u)
  calc
    _ ≤ ∫ u : ℝ, 2 * J r u + 2 * J s (u + r) := by
      apply integral_mono_ae (hJ (r + s)) (((hJ r).const_mul 2).add (hshift.const_mul 2))
      filter_upwards [hpt] with u hu
      dsimp only [J, Pi.add_apply]
      rw [hu]
      have hnorm := norm_add_le (frequencyWindow S a freq r u)
        (frequencyWindow S a freq s (u + r))
      refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
      nlinarith [sq_nonneg (‖frequencyWindow S a freq r u‖ -
        ‖frequencyWindow S a freq s (u + r)‖)]
    _ = _ := by
      rw [integral_add ((hJ r).const_mul 2) (hshift.const_mul 2),
        integral_const_mul, integral_const_mul, hshift_int]

/-- Two frequencies contribute to the energy in proportion to the length of
the interval of window starts that contains both frequencies. -/
theorem frequency_window_energy_overlap_sum {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, (a i * (starRingEnd ℂ) (a j)).re * max (r - |freq i - freq j|) 0 := by
  have h := congrArg Complex.re (frequency_window_energy S a freq hr)
  simp only [Complex.ofReal_re, Finset.mul_sum, Complex.re_sum,
    Complex.re_ofReal_mul, Complex.re_mul_ofReal] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have htri : r * tri ((freq i - freq j) / r) = max (r - |freq i - freq j|) 0 := by
    unfold tri
    rw [abs_div, abs_of_pos hr]
    by_cases hh : |freq i - freq j| ≤ r
    · rw [max_eq_left (sub_nonneg.mpr hh),
        max_eq_right (sub_nonneg.mpr ((div_le_one hr).mpr hh))]
      field_simp
    · have hlt := le_of_not_ge hh
      rw [max_eq_right (sub_nonpos.mpr hlt),
        max_eq_left (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by simpa using hlt))), mul_zero]
  rw [← htri]
  ring

/-- Averaging the window energy up to length one gives a quadratic weight on
pairs whose frequency gap is less than one. -/
theorem short_frequency_window_energy_eq {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) :
    (∫ r in (0 : ℝ)..1, ∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S.filter (fun j => |freq i - freq j| < 1),
        (a i * (starRingEnd ℂ) (a j)).re * (1 - |freq i - freq j|) ^ 2 := by
  let d (i j : ι) := |freq i - freq j|
  let c (i j : ι) := (a i * (starRingEnd ℂ) (a j)).re
  let K (i j : ι) (r : ℝ) := c i j * max (r - d i j) 0
  have hK (i j : ι) : Continuous (K i j) :=
    continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hint (δ : ℝ) (hδ : 0 ≤ δ) :
      (∫ r in (0 : ℝ)..1, max (r - δ) 0) = if δ < 1 then (1 / 2 : ℝ) * (1 - δ) ^ 2 else 0 := by
    have hc : Continuous (fun r : ℝ => max (r - δ) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    by_cases h : δ < 1
    · rw [ite_eq_left h, ← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 δ) (hc.intervalIntegrable δ 1)]
      have hleft : (∫ r in (0 : ℝ)..δ, max (r - δ) 0) = 0 := by
        calc
          _ = ∫ _ in (0 : ℝ)..δ, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            rw [uIcc_of_le hδ]
            exact fun r hr => max_eq_right (sub_nonpos.mpr hr.2)
          _ = 0 := by simp
      rw [hleft, zero_add]
      calc
        _ = ∫ r in δ..1, r - δ := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le h.le]
          exact fun r hr => max_eq_left (sub_nonneg.mpr hr.1)
        _ = _ := by
          rw [intervalIntegral.integral_comp_sub_right (f := fun z : ℝ => z) δ,
            sub_self, integral_id]
          ring
    · rw [ite_eq_right h]
      calc
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le zero_le_one]
          exact fun r hr => max_eq_right (sub_nonpos.mpr (hr.2.trans (le_of_not_gt h)))
        _ = 0 := by simp
  have heq : (∫ r in (0 : ℝ)..1, ∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2) =
      ∫ r in (0 : ℝ)..1, ∑ i ∈ S, ∑ j ∈ S, K i j r := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr =>
      frequency_window_energy_overlap_sum S a freq hr.1
  rw [heq, intervalIntegral.integral_finsetSum
    (fun i _ => (continuous_finsetSum _ fun j _ => hK i j).intervalIntegrable _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hK i j).intervalIntegrable _ _),
    Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∫ r in (0 : ℝ)..1, c i j * max (r - d i j) 0) =
    if d i j < 1 then (1 / 2 : ℝ) * (c i j * (1 - d i j) ^ 2) else 0
  rw [intervalIntegral.integral_const_mul, hint _ (abs_nonneg _)]
  split <;> ring

/-- The normalized Cauchy kernel on a finite frequency set is controlled by
the average of the squared window sums over lengths from zero to one. -/
theorem cauchy_frequency_kernel_le_short_window_energy {ι : Type*} (S : Finset ι)
    (a : ι → ℂ) (freq : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, (a i * (starRingEnd ℂ) (a j)).re *
      Real.exp (-|freq i - freq j|)) ≤
      16 * ∫ r in (0 : ℝ)..1, ∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2 := by
  let c (i j : ι) := (a i * (starRingEnd ℂ) (a j)).re
  let d (i j : ι) := |freq i - freq j|
  let J (r : ℝ) := ∑ i ∈ S, ∑ j ∈ S, c i j * max (r - d i j) 0
  let W (r : ℝ) := ∫ u : ℝ, ‖frequencyWindow S a freq r u‖ ^ 2
  have hJcont : Continuous J := by
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
  have hJ0 : J 0 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [zero_sub, max_eq_right (neg_nonpos.mpr (abs_nonneg _)), mul_zero]
  have hJW (r : ℝ) (hr : 0 < r) : J r = W r :=
    (frequency_window_energy_overlap_sum S a freq hr).symm
  have hJnonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ J r := by
    rcases hr.eq_or_lt with h | h
    · rw [← h, hJ0]
    · rw [hJW r h]
      exact integral_nonneg fun u => sq_nonneg _
  have hJsplit (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
      J (r + s) ≤ 2 * J r + 2 * J s := by
    rcases hr.eq_or_lt with h | h
    · rw [← h, zero_add, hJ0, mul_zero, zero_add]
      linarith [hJnonneg s hs]
    rcases hs.eq_or_lt with h' | h'
    · rw [← h', add_zero, hJ0, mul_zero, add_zero]
      linarith [hJnonneg r hr]
    rw [hJW (r + s) (add_pos h h'), hJW r h, hJW s h']
    exact frequency_window_energy_split_le S a freq hr hs
  let f (r : ℝ) := Real.exp (-r) * r
  have hf : IntegrableOn f (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
    norm_num [f, Real.rpow_one] at h ⊢
    exact h
  have hfint : (∫ r in Ioi 0, f r) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (show (0 : ℝ) < 2 by norm_num) (show (0 : ℝ) < 1 by norm_num)
    norm_num [Real.rpow_one, Real.Gamma_two, f, mul_comm] at h ⊢
    exact h
  have hover (δ : ℝ) (hδ : 0 ≤ δ) :
      IntegrableOn (fun r => Real.exp (-r) * max (r - δ) 0) (Ioi 0) ∧
        (∫ r in Ioi (0 : ℝ), Real.exp (-r) * max (r - δ) 0) = Real.exp (-δ) := by
    let g (r : ℝ) := Real.exp (-r) * max (r - δ) 0
    have hgcont : Continuous g := Real.continuous_exp.comp continuous_neg |>.mul
      ((continuous_id.sub continuous_const).max continuous_const)
    have hg : IntegrableOn g (Ioi 0) := by
      refine hf.mono' hgcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi]
        with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (le_max_right _ _))]
      exact mul_le_mul_of_nonneg_left
        (max_le (sub_le_self r hδ) (mem_Ioi.mp hr).le) (Real.exp_pos _).le
    refine ⟨hg, ?_⟩
    let shift (r : ℝ) := r + (-δ)
    have hp : shift ⁻¹' Ioi (0 : ℝ) = Ioi δ := by
      ext r
      change 0 < r + -δ ↔ δ < r
      constructor <;> intro h <;> linarith
    have hemb : MeasurableEmbedding shift :=
      (Homeomorph.addRight (-δ)).isClosedEmbedding.measurableEmbedding
    have hpres : MeasurePreserving shift volume volume := measurePreserving_add_right volume (-δ)
    have hshift : (∫ r in Ioi δ, f (shift r)) = 1 := by
      simpa only [hp, hfint] using hpres.setIntegral_preimage_emb hemb f (Ioi 0)
    have hhead : (∫ r in Ioc (0 : ℝ) δ, g r) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ : ℝ => (0 : ℝ)) (fun r hr => by
          simp [g, max_eq_right (sub_nonpos.mpr hr.2)])]
      simp
    change (∫ r in Ioi 0, g r) = Real.exp (-δ)
    rw [← Ioc_union_Ioi_eq_Ioi hδ, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hδ)), hhead, zero_add]
    rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun r => Real.exp (-δ) * f (shift r)) (fun r hr => by
        have he : -δ + -(r + -δ) = -r := by ring
        dsimp only [g, f, shift]
        rw [max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hr).le),
          ← mul_assoc, ← Real.exp_add, he, sub_eq_add_neg]), integral_const_mul, hshift, mul_one]
  let G (i j : ι) (r : ℝ) := c i j * (Real.exp (-r) * max (r - d i j) 0)
  have hG (i j : ι) : IntegrableOn (G i j) (Ioi 0) :=
    (hover (d i j) (abs_nonneg _)).1.const_mul (c i j)
  have heq (r : ℝ) : Real.exp (-r) * J r = ∑ i ∈ S, ∑ j ∈ S, G i j r := by
    simp only [J, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold G
    ring
  have hInt : IntegrableOn (fun r => Real.exp (-r) * J r) (Ioi 0) := by
    simp_rw [heq]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hG i j
  have hkernel : (∫ r in Ioi (0 : ℝ), Real.exp (-r) * J r) =
      ∑ i ∈ S, ∑ j ∈ S, c i j * Real.exp (-d i j) := by
    simp_rw [heq]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hG i j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hG i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (integral_const_mul _ _).trans (congrArg (c i j * ·) (hover _ (abs_nonneg _)).2)
  have hshort : (∫ r in (0 : ℝ)..1, J r) = ∫ r in (0 : ℝ)..1, W r := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr => hJW r hr.1
  have h := exp_window_energy_integral_le hJcont hJnonneg hJsplit hInt
  rw [hkernel, hshort] at h
  exact h

end LeanLab.BHP1997
