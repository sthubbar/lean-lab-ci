import LeanLab.KumchevLiu2007.WindowAveraging628
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_model

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2.
Use fixed square window lengths as in Liu and Zhan Lemma 5.1.
Sources https://arxiv.org/abs/0801.0130 and https://doi.org/10.1007/s000130050136.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Real Set

/-- P0088 page 5 hypothesis A2.2 and Liu and Zhan Lemma 5.1 pages 388 and
389. A relative increment has energy at most eight times a uniform bound
for fixed increments from delta times b to three delta times b. The bounded
prefix is constant at and beyond b. -/
theorem relative_window_energy_of_additive {a b δ K M : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ)
    (F : ℝ → ℂ) (hF : Measurable F) (hFK : ∀ t, ‖F t‖ ≤ K)
    (hEnd : ∀ t, b ≤ t → F t = F b)
    (hFixed : ∀ u ∈ Icc (δ * b) (3 * (δ * b)),
      (∫ t in a..b, ‖F (t + u) - F t‖ ^ 2) ≤ M) :
    (∫ t in a..b, ‖F (t + δ * t) - F t‖ ^ 2) ≤ 8 * M := by
  let h := δ * b
  let E : ℝ → ℝ → ℝ := fun t u => ‖F (t + u) - F t‖ ^ 2
  let J : ℝ → ℝ := fun t => ∫ u in h..3 * h, E t u
  have hh : 0 < h := mul_pos hδ (ha.trans_le hab)
  have h13 : h ≤ 3 * h := by linarith
  have h23 : 2 * h ≤ 3 * h := by linarith
  have hJ0 (t : ℝ) : 0 ≤ J t := intervalIntegral.integral_nonneg h13 (fun _ _ => sq_nonneg _)
  have hEm : Measurable (Function.uncurry E) := by
    dsimp [Function.uncurry, E]
    fun_prop
  have hEb (t u : ℝ) : ‖E t u‖ ≤ (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by linarith [hFK (t + u), hFK t])
  have hInt {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hfC : ∀ t, ‖f t‖ ≤ C) (l r : ℝ) :
      IntervalIntegrable f volume l r := by
    apply intervalIntegrable_iff.mpr
    exact IntegrableOn.of_bound (measure_Ioc_lt_top (a := min l r) (b := max l r))
      hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfC)
  have hEi {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (l r : ℝ) :
      IntervalIntegrable (fun x => E (f x) (g x)) volume l r :=
    hInt (hEm.comp (hf.prodMk hg)) _ (fun x => hEb (f x) (g x)) l r
  have hJm : Measurable J := by
    simp only [J, intervalIntegral.integral_of_le h13]
    exact hEm.stronglyMeasurable.integral_prod_right'.measurable
  have hJb (t : ℝ) : ‖J t‖ ≤ (3 * h - h) * (2 * K) ^ 2 := by
    rw [Real.norm_of_nonneg (hJ0 t)]
    have hm := intervalIntegral.integral_mono_on h13
      (hEi (measurable_const (a := t)) measurable_id h (3 * h))
      (intervalIntegrable_const (c := (2 * K) ^ 2))
      (fun u _ => (Real.le_norm_self _).trans (hEb t u))
    simpa only [J, id_eq, intervalIntegral.integral_const, smul_eq_mul] using hm
  have hJi := hInt hJm _ hJb
  have hJend (t : ℝ) (ht : b ≤ t) : J t = 0 := by
    have hz (u : ℝ) (hu : u ∈ uIcc h (3 * h)) : E t u = 0 := by
      rw [uIcc_of_le h13] at hu
      have htu : b ≤ t + u := by linarith [hu.1]
      simp [E, hEnd _ ht, hEnd _ htu]
    dsimp only [J]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : h * E t (δ * t) ≤ 2 * (J t + J (t + δ * t)) := by
    let v := δ * t
    have hv : 0 ≤ v := mul_nonneg hδ.le (ha.le.trans ht.1)
    have hvh : v ≤ h := mul_le_mul_of_nonneg_left ht.2 hδ.le
    have hp (u : ℝ) : E t v ≤ 2 * (E t u + E (t + v) (u - v)) := by
      have hn := Eq33RouteD.norm_sub_sq_le (F (t + u) - F t)
        (F (t + v + (u - v)) - F (t + v))
      rw [show t + v + (u - v) = t + u by ring,
        show F (t + u) - F t - (F (t + u) - F (t + v)) = F (t + v) - F t by abel] at hn
      dsimp [E]
      rw [show t + v + (u - v) = t + u by ring]
      linarith
    have hi1 := hEi (measurable_const (a := t)) measurable_id (2 * h) (3 * h)
    have hi2 := hEi (measurable_const (a := t + v))
      (measurable_id.sub (measurable_const (a := v))) (2 * h) (3 * h)
    have hm := intervalIntegral.integral_mono_on h23
      (intervalIntegrable_const (c := E t v)) ((hi1.add hi2).const_mul 2) (fun u _ => hp u)
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hi1 hi2] at hm
    have h1 : (∫ u in 2 * h..3 * h, E t u) ≤ J t :=
      intervalIntegral.integral_mono_interval (by linarith) h23 le_rfl
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (hEi measurable_const measurable_id h (3 * h))
    have h2 : (∫ u in 2 * h..3 * h, E (t + v) (u - v)) ≤ J (t + v) := by
      rw [intervalIntegral.integral_comp_sub_right]
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
        (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (hEi measurable_const measurable_id h (3 * h))
    change (3 * h - 2 * h) * E t v ≤
      2 * ((∫ u in 2 * h..3 * h, E t u) + ∫ u in 2 * h..3 * h, E (t + v) (u - v)) at hm
    change h * E t v ≤ 2 * (J t + J (t + v))
    linarith
  have hJi' : IntervalIntegrable (fun t => J (t + δ * t)) volume a b :=
    hInt (hJm.comp (measurable_id.add (measurable_id.const_mul δ))) _
      (fun t => hJb (t + δ * t)) a b
  have hJshift : (∫ t in a..b, J (t + δ * t)) ≤ ∫ t in a..b, J t := by
    have hc : 0 < 1 + δ := by linarith
    have hca : a ≤ a * (1 + δ) := by nlinarith [mul_nonneg ha.le hδ.le]
    have hcb : b ≤ b * (1 + δ) := by nlinarith [mul_nonneg (ha.le.trans hab) hδ.le]
    have hmul : a * (1 + δ) ≤ b * (1 + δ) := mul_le_mul_of_nonneg_right hab hc.le
    have hend : (∫ t in b..b * (1 + δ), J t) = 0 := by
      rw [intervalIntegral.integral_congr (fun t ht => hJend t ((uIcc_of_le hcb) ▸ ht).1),
        intervalIntegral.integral_zero]
    have hsb := intervalIntegral.integral_mono_interval hca hmul le_rfl
      (Filter.Eventually.of_forall hJ0) (hJi a (b * (1 + δ)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hJi a b) (hJi b _),
      hend, add_zero] at hsb
    simp_rw [show ∀ t : ℝ, t + δ * t = t * (1 + δ) by intro t; ring]
    rw [intervalIntegral.integral_comp_mul_right J hc.ne', smul_eq_mul]
    exact (mul_le_of_le_one_left
      (intervalIntegral.integral_nonneg hmul (fun t _ => hJ0 t)) (by
        exact inv_le_one_of_one_le₀ (by linarith))).trans hsb
  have hbound := intervalIntegral.integral_mono_on hab
    ((hEi measurable_id (measurable_id.const_mul δ) a b).const_mul h)
    (((hJi a b).add hJi').const_mul 2) hpoint
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hJi a b) hJi'] at hbound
  have hswap : (∫ t in a..b, J t) = ∫ u in h..3 * h, ∫ t in a..b, E t u := by
    simp only [J, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le h13]
    exact integral_integral_swap (Integrable.of_bound hEm.aestronglyMeasurable _
      (Filter.Eventually.of_forall fun v => hEb v.1 v.2))
  have hJtotal : (∫ t in a..b, J t) ≤ (3 * h - h) * M := by
    rw [hswap]
    have hFixedM : Measurable (fun u => ∫ t in a..b, E t u) := by
      simp only [intervalIntegral.integral_of_le hab]
      exact (hEm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
    have hi := hInt hFixedM ((b - a) * (2 * K) ^ 2) (fun u => by
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _))]
        have hm := intervalIntegral.integral_mono_on hab (hEi measurable_id measurable_const a b)
          (intervalIntegrable_const (c := (2 * K) ^ 2))
          (fun t _ => (Real.le_norm_self _).trans (hEb t u))
        simpa only [id_eq, intervalIntegral.integral_const, smul_eq_mul] using hm) h (3 * h)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on h13 hi (intervalIntegrable_const (c := M)) hFixed
  change h * (∫ t in a..b, E t (δ * t)) ≤
    2 * ((∫ t in a..b, J t) + ∫ t in a..b, J (t + δ * t)) at hbound
  change (∫ t in a..b, E t (δ * t)) ≤ 8 * M
  exact le_of_mul_le_mul_left (by nlinarith [hbound, hJshift, hJtotal]) hh


/-- P0088 page 5 hypothesis A2.2, using the fixed length in Liu and Zhan
Lemma 5.1 on pages 388 and 389. Keep the square frequencies in I2. -/
noncomputable def additiveSquareEnergy (Y u : ℝ) (c : ℕ → ℂ) : ℝ :=
  ∫ t in Y / 4..Y, ‖∑ m ∈ (Task556a.squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2

/-- P0088 page 5 hypothesis A2.2. Uniform additive energy near the relative
length times Y bounds the relative square energy with the same cutoff. -/
theorem relativeSquareEnergy_le_additive {Y δ M : ℝ} (hY : 0 < Y) (hδ : 0 < δ)
    (c : ℕ → ℂ) (hFixed : ∀ u ∈ Set.Icc (δ * Y) (3 * (δ * Y)), additiveSquareEnergy Y u c ≤ M) :
    relativeSquareEnergy Y δ c ≤ 8 * M := by
  classical
  let S := Task556a.squareWindow Y
  let F (t : ℝ) : ℂ := ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ^ 2 ≤ t), c m
  have hF : Measurable F := by
    simp only [F, Finset.sum_filter]
    exact Finset.measurable_sum S (fun m _ => measurable_const.piecewise measurableSet_Ici measurable_const)
  have hFk (t : ℝ) : ‖F t‖ ≤ ∑ m ∈ S, ‖c m‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  have hSq (m : ℕ) (hm : m ∈ S) : (m : ℝ) ^ 2 ≤ Y := by
    have hm' := (Finset.mem_filter.mp hm).2.2
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hm'.le 2).trans_eq (Real.sq_sqrt hY.le)
  have hEnd (t : ℝ) (ht : Y ≤ t) : F t = F Y := by
    dsimp [F]
    rw [Finset.filter_true_of_mem (fun m hm => (hSq m hm).trans ht), Finset.filter_true_of_mem hSq]
  have hPrefix {t u : ℝ} (htu : t ≤ u) : F u - F t =
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ u), c m := by
    simp only [F, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases hmt : (m : ℝ) ^ 2 ≤ t
    · simp [hmt, hmt.trans htu, not_lt_of_ge hmt]
    · simp [hmt, lt_of_not_ge hmt]
  have hFixed' (u : ℝ) (hu : u ∈ Set.Icc (δ * Y) (3 * (δ * Y))) :
      (∫ t in Y / 4..Y, ‖F (t + u) - F t‖ ^ 2) ≤ M := by
    have hu0 := (mul_pos hδ hY).le.trans hu.1
    convert hFixed u hu using 1
    exact intervalIntegral.integral_congr (fun t _ => by rw [hPrefix (le_add_of_nonneg_right hu0)])
  have h := relative_window_energy_of_additive (by positivity : 0 < Y / 4) (by linarith) hδ F hF hFk hEnd hFixed'
  convert h using 1
  unfold relativeSquareEnergy
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  rw [uIcc_of_le (show Y / 4 ≤ Y by linarith)] at ht
  rw [hPrefix (le_add_of_nonneg_right (mul_nonneg hδ.le (by linarith [ht.1])))]

end LeanLab.KumchevLiu2007.BlockSplit628
