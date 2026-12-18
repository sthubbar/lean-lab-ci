import LeanLab.KumchevLiu2007.SquareZeroKernel870
import Mathlib.MeasureTheory.Integral.Prod

/-!
Liu and Zhan 1997, Lemma 5.1, pages 388 and 389.
Integrate the finite explicit-formula zero contributions over the square window.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory

private theorem interval_norm_integral_sq_le {u : ℝ} (hu : 0 < u) {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 u)) :
    ‖∫ s in (0 : ℝ)..u, f s‖ ^ 2 ≤ u * ∫ s in (0 : ℝ)..u, ‖f s‖ ^ 2 := by
  have hg : ContinuousOn (fun s => ‖f s‖) (Set.uIcc 0 u) := by
    simpa only [Set.uIcc_of_le hu.le] using hf.norm
  let a := ∫ s in (0 : ℝ)..u, ‖f s‖
  have hint := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hu.le
  have hvar : 0 ≤ ∫ s in (0 : ℝ)..u, (‖f s‖ - a / u) ^ 2 :=
    intervalIntegral.integral_nonneg hu.le (fun _ _ => sq_nonneg _)
  have hlinear : IntervalIntegrable (fun s => (2 * (a / u)) * ‖f s‖) volume 0 u :=
    (continuousOn_const.mul hg).intervalIntegrable
  have hExpand (s : ℝ) : (‖f s‖ - a / u) ^ 2 =
      ‖f s‖ ^ 2 - (2 * (a / u)) * ‖f s‖ + (a / u) ^ 2 := by ring
  simp_rw [hExpand] at hvar
  have hsq : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume 0 u :=
    (hg.pow 2).intervalIntegrable
  rw [intervalIntegral.integral_add (hsq.sub hlinear) intervalIntegrable_const] at hvar
  rw [intervalIntegral.integral_sub hsq hlinear,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hvar
  change 0 ≤ _ - 2 * (a / u) * a + u * (a / u) ^ 2 at hvar
  refine (pow_le_pow_left₀ (norm_nonneg _) hint 2).trans ?_
  change a ^ 2 ≤ _
  have h := mul_nonneg hu.le hvar
  have heq (b : ℝ) : u * (b - 2 * (a / u) * a + u * (a / u) ^ 2) = u * b - a ^ 2 := by
    field_simp [hu.ne']
    ring
  rw [heq] at h
  linarith

theorem square_zero_increment_sum_energy_le {ι : Type*} {Y u : ℝ} (hY : 0 < Y)
    (hu : 0 ≤ u) (huY : u ≤ Y) (S : Finset ι) (ρ c : ι → ℂ)
    (hρ : ∀ i ∈ S, (ρ i).re ∈ Set.Icc (0 : ℝ) 1)
    (hnz : ∀ i ∈ S, ρ i ≠ 0) :
    (∫ t in Y / 4..Y,
      ‖∑ i ∈ S, c i * ((((t + u : ℝ) : ℂ) ^ (ρ i / 2) - (t : ℂ) ^ (ρ i / 2)) / ρ i)‖ ^ 2) ≤
      u ^ 2 / 4 * ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ * ‖c j‖) *
        (128 * Y ^ (((ρ i).re + (ρ j).re) / 2 - 1) / (1 + |(ρ i).im - (ρ j).im|)) := by
  classical
  rcases hu.eq_or_lt with heq | hu
  · simp [← heq]
  let F (t s : ℝ) : ℂ := ∑ i ∈ S, c i * ((t + s : ℝ) : ℂ) ^ (ρ i / 2 - 1)
  let G (t s : ℝ) : ℝ := ‖F t s‖ ^ 2
  let J (t : ℝ) : ℂ :=
    ∑ i ∈ S, c i * ((((t + u : ℝ) : ℂ) ^ (ρ i / 2) - (t : ℂ) ^ (ρ i / 2)) / ρ i)
  let K := ∑ i ∈ S, ∑ j ∈ S, (‖c i‖ * ‖c j‖) *
    (128 * Y ^ (((ρ i).re + (ρ j).re) / 2 - 1) / (1 + |(ρ i).im - (ρ j).im|))
  have htY : Y / 4 ≤ Y := by linarith
  have hcp (e : ℂ) : ContinuousOn (fun x : ℝ => (x : ℂ) ^ e) (Set.Ioi 0) :=
    fun x hx => (Complex.continuousAt_ofReal_cpow_const x e (Or.inr hx.ne')).continuousWithinAt
  have hbox : ContinuousOn (Function.uncurry G) (Set.Icc (Y / 4) Y ×ˢ Set.Icc 0 u) := by
    have hAdd : ContinuousOn (fun z : ℝ × ℝ => z.1 + z.2)
        (Set.Icc (Y / 4) Y ×ˢ Set.Icc 0 u) := (continuous_fst.add continuous_snd).continuousOn
    have hmap : Set.MapsTo (fun z : ℝ × ℝ => z.1 + z.2)
        (Set.Icc (Y / 4) Y ×ˢ Set.Icc 0 u) (Set.Ioi 0) := by
      intro z hz
      exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) hz.1.1) hz.2.1
    exact ((continuousOn_finsetSum _ fun i _ =>
      continuousOn_const.mul ((hcp _).comp hAdd hmap)).norm.pow 2)
  have hProd : IntegrableOn (Function.uncurry G) (Set.uIoc (Y / 4) Y ×ˢ Set.uIoc 0 u) := by
    have h := hbox.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
    rw [Set.uIoc_of_le htY, Set.uIoc_of_le hu.le]
    exact h.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hProd' : Integrable (Function.uncurry G)
      ((volume.restrict (Set.Ioc (Y / 4) Y)).prod (volume.restrict (Set.Ioc 0 u))) := by
    simpa only [IntegrableOn, Set.uIoc_of_le htY, Set.uIoc_of_le hu.le,
      Measure.volume_eq_prod, Measure.prod_restrict] using hProd
  have hG : IntervalIntegrable (fun t => ∫ s in (0 : ℝ)..u, G t s) volume (Y / 4) Y := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le htY]
    simpa only [intervalIntegral.integral_of_le hu.le, IntegrableOn, Function.uncurry] using hProd'.integral_prod_left
  have hcJ : ContinuousOn (fun t => ‖J t‖ ^ 2) (Set.uIcc (Y / 4) Y) := by
    rw [Set.uIcc_of_le htY]
    have htpos : Set.MapsTo id (Set.Icc (Y / 4) Y) (Set.Ioi 0) :=
      fun t ht => lt_of_lt_of_le (by positivity) ht.1
    have hadd : Set.MapsTo (fun t => t + u) (Set.Icc (Y / 4) Y) (Set.Ioi 0) :=
      fun t ht => add_pos_of_pos_of_nonneg (htpos ht) hu.le
    refine (continuousOn_finsetSum _ fun i _ => ?_).norm.pow 2
    exact continuousOn_const.mul
      ((((hcp _).comp (continuousOn_id.add continuousOn_const) hadd).sub
        ((hcp _).mono htpos)).div_const _)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖J t‖ ^ 2 ≤ (u / 4) * ∫ s in (0 : ℝ)..u, G t s := by
    have htpos : 0 < t := (by positivity : 0 < Y / 4).trans_le ht.1
    have hmap : Set.MapsTo (fun s => t + s) (Set.Icc 0 u) (Set.Ioi 0) :=
      fun s hs => add_pos_of_pos_of_nonneg htpos hs.1
    have hc (i : ι) : ContinuousOn
        (fun s : ℝ => c i * ((t + s : ℝ) : ℂ) ^ (ρ i / 2 - 1)) (Set.Icc 0 u) :=
      continuousOn_const.mul ((hcp _).comp (continuousOn_const.add continuousOn_id) hmap)
    have hInt : J t = (∫ s in (0 : ℝ)..u, F t s) / 2 := by
      unfold F J
      rw [intervalIntegral.integral_finsetSum (f := fun i s =>
        c i * ((t + s : ℝ) : ℂ) ^ (ρ i / 2 - 1)) (fun i _ => by
          apply ContinuousOn.intervalIntegrable
          simpa only [Set.uIcc_of_le hu.le] using hc i)]
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_const_mul, mul_assoc, ← div_eq_mul_inv,
        ← square_zero_increment_integral htpos hu.le (ρ i) (hnz i hi),
        show t + u = u + t by ring]
      congr 2
      simpa only [zero_add, add_comm t] using
        (intervalIntegral.integral_comp_add_right
          (fun s : ℝ => (s : ℂ) ^ (ρ i / 2 - 1)) (a := 0) (b := u) t).symm
    rw [hInt, norm_div, div_pow]
    norm_num
    have h := interval_norm_integral_sq_le hu (continuousOn_finsetSum S fun i _ => hc i)
    calc
      _ ≤ (u * ∫ s in (0 : ℝ)..u, G t s) / 4 := by
        exact div_le_div_of_nonneg_right h (by norm_num)
      _ = _ := by ring
  change (∫ t in Y / 4..Y, ‖J t‖ ^ 2) ≤ u ^ 2 / 4 * K
  calc
    _ ≤ ∫ t in Y / 4..Y, (u / 4) * ∫ s in (0 : ℝ)..u, G t s :=
      intervalIntegral.integral_mono_on htY hcJ.intervalIntegrable (hG.const_mul _) hpoint
    _ = (u / 4) * ∫ s in (0 : ℝ)..u, ∫ t in Y / 4..Y, G t s := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_intervalIntegral_swap hProd]
    _ ≤ (u / 4) * (u * K) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← show (∫ _ in (0 : ℝ)..u, K) = u * K by simp [smul_eq_mul]]
      have hi : IntervalIntegrable (fun s => ∫ t in Y / 4..Y, G t s) volume 0 u := by
        rw [intervalIntegrable_iff, Set.uIoc_of_le hu.le]
        simpa only [intervalIntegral.integral_of_le htY, IntegrableOn, Function.uncurry] using hProd'.integral_prod_right
      exact intervalIntegral.integral_mono_on hu.le hi intervalIntegrable_const fun s hs =>
        square_zero_sum_energy_le hY hs.1 (hs.2.trans huY) S ρ c hρ
    _ = _ := by ring

/-- Control the energy of integrals with moving endpoints by the energy of
the integrand on one containing interval. This applies to rounded endpoints
in the Davenport formula. -/
theorem varying_interval_energy_le {l r u : ℝ} (hlr : l ≤ r) (hu : 0 ≤ u)
    (f : ℝ → ℂ) (a b : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc (l - u) (r + u)))
    (hwin : ∀ t ∈ Set.Icc l r, t - u ≤ a t ∧ a t ≤ b t ∧ b t ≤ t + u)
    (hI : IntervalIntegrable (fun t => ‖∫ s in a t..b t, f s‖ ^ 2) volume l r) :
    (∫ t in l..r, ‖∫ s in a t..b t, f s‖ ^ 2) ≤
      (2 * u) ^ 2 * ∫ s in (l - u)..(r + u), ‖f s‖ ^ 2 := by
  let g (s : ℝ) := ‖f s‖ ^ 2
  have hfull : l - u ≤ r + u := by linarith
  have hgi : IntervalIntegrable g volume (l - u) (r + u) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hfull]
    change ContinuousOn ((fun s => ‖f s‖) ^ 2) _
    exact hf.norm.pow 2
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc l r) :
      ‖∫ s in a t..b t, f s‖ ^ 2 ≤ (2 * u) * ∫ s in (-u)..u, g (t + s) := by
    obtain ⟨hlo, hab, hhi⟩ := hwin t ht
    have hwinMono : (∫ s in a t..b t, g s) ≤ ∫ s in (t - u)..(t + u), g s := by
      apply intervalIntegral.integral_mono_interval hlo hab hhi
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      refine hgi.mono_set ?_
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hfull]
      exact Set.Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
    have hwin0 : 0 ≤ ∫ s in (t - u)..(t + u), g s :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
    have hCS : ‖∫ s in a t..b t, f s‖ ^ 2 ≤ (b t - a t) * ∫ s in a t..b t, g s := by
      rcases hab.eq_or_lt with eq | lt
      · simp [eq]
      have hmap : Set.MapsTo (fun s => s + a t) (Set.Icc 0 (b t - a t))
          (Set.Icc (l - u) (r + u)) := by
        intro s hs
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
      have hc : ContinuousOn (fun s : ℝ => f (s + a t)) (Set.Icc 0 (b t - a t)) :=
        hf.comp (continuousOn_id.add continuousOn_const) hmap
      have hshift : (∫ s in (0 : ℝ)..(b t - a t), ‖f (s + a t)‖ ^ 2) =
          ∫ s in a t..b t, g s := by
        change (∫ s in (0 : ℝ)..(b t - a t), g (s + a t)) = _
        rw [intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel]
      have h := interval_norm_integral_sq_le (sub_pos.mpr lt) hc
      rw [hshift, intervalIntegral.integral_comp_add_right, zero_add, sub_add_cancel] at h
      exact h
    have htranslate : (∫ s in (-u)..u, g (t + s)) = ∫ s in (t - u)..(t + u), g s := by
      simp only [add_comm t, intervalIntegral.integral_comp_add_right, sub_eq_neg_add]
    rw [htranslate]
    exact hCS.trans (mul_le_mul (by linarith) hwinMono
      (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity))
  have hbox : ContinuousOn (fun z : ℝ × ℝ => g (z.1 + z.2))
      (Set.Icc l r ×ˢ Set.Icc (-u) u) := by
    refine (hf.norm.pow 2).comp (continuous_fst.add continuous_snd).continuousOn ?_
    intro z hz
    exact ⟨by linarith [hz.1.1, hz.2.1], by linarith [hz.1.2, hz.2.2]⟩
  have hneg : -u ≤ u := by linarith
  have hprod : IntegrableOn (Function.uncurry (fun t s => g (t + s)))
      (Set.uIoc l r ×ˢ Set.uIoc (-u) u) := by
    rw [Set.uIoc_of_le hlr, Set.uIoc_of_le hneg]
    exact (hbox.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod' : Integrable (Function.uncurry (fun t s => g (t + s)))
      ((volume.restrict (Set.Ioc l r)).prod (volume.restrict (Set.Ioc (-u) u))) := by
    simpa only [IntegrableOn, Set.uIoc_of_le hlr, Set.uIoc_of_le hneg,
      Measure.volume_eq_prod, Measure.prod_restrict] using hprod
  have hit : IntervalIntegrable (fun t => ∫ s in (-u)..u, g (t + s)) volume l r := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hlr]
    simpa only [intervalIntegral.integral_of_le hneg, IntegrableOn, Function.uncurry] using
      hprod'.integral_prod_left
  have his : IntervalIntegrable (fun s => ∫ t in l..r, g (t + s)) volume (-u) u := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hneg]
    simpa only [intervalIntegral.integral_of_le hlr, IntegrableOn, Function.uncurry] using
      hprod'.integral_prod_right
  have hswap :
      (∫ t in l..r, ∫ s in (-u)..u, g (t + s)) =
        ∫ s in (-u)..u, ∫ t in l..r, g (t + s) :=
    intervalIntegral_intervalIntegral_swap hprod
  calc
    _ ≤ ∫ t in l..r, (2 * u) * ∫ s in (-u)..u, g (t + s) :=
      intervalIntegral.integral_mono_on hlr hI (hit.const_mul _) hpoint
    _ = (2 * u) * ∫ s in (-u)..u, ∫ t in l..r, g (t + s) := by
      rw [intervalIntegral.integral_const_mul, hswap]
    _ ≤ (2 * u) * (∫ _ in (-u)..u, ∫ v in (l - u)..(r + u), g v) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_on hneg his intervalIntegrable_const
      intro s hs
      rw [intervalIntegral.integral_comp_add_right]
      exact intervalIntegral.integral_mono_interval (by linarith [hs.1]) (by linarith)
        (by linarith [hs.2]) (Filter.Eventually.of_forall fun _ => sq_nonneg _) hgi
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end LeanLab.KumchevLiu2007.BlockSplit628
