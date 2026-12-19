import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_four_half

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

private theorem integrable_of_isCompact_of_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} {s : Set X} {C : ℝ} (hs : IsCompact s)
    (hmeas : MeasureTheory.StronglyMeasurable f) (hsupp : ∀ x ∉ s, f x = 0)
    (hbound : ∀ x ∈ s, ‖f x‖ ≤ C) : MeasureTheory.Integrable f μ := by
  have hOn : MeasureTheory.IntegrableOn f s μ :=
    MeasureTheory.IntegrableOn.of_bound hs.measure_lt_top
      hmeas.aestronglyMeasurable.restrict C
      ((MeasureTheory.ae_restrict_iff' hs.measurableSet).2
        (Filter.Eventually.of_forall hbound))
  have heq : f = s.indicator f := by
    funext x
    by_cases hx : x ∈ s
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, hsupp x hx]
  rw [heq]
  exact hOn.integrable_indicator hs.measurableSet

private theorem integrable_section_of_isCompact_of_bound
    {X : Type*} [MeasurableSpace X] {f : X → ℝ → ℝ} {s : Set X} {a b C : ℝ}
    (hmeas : MeasureTheory.StronglyMeasurable (Function.uncurry f))
    (hsupp : ∀ z : X × ℝ, z ∉ s ×ˢ Set.Icc a b → f z.1 z.2 = 0)
    (hbound : ∀ z : X × ℝ, z ∈ s ×ˢ Set.Icc a b → ‖f z.1 z.2‖ ≤ C) (x : X) :
    MeasureTheory.Integrable (f x) MeasureTheory.volume := by
  by_cases hx : x ∈ s
  · exact integrable_of_isCompact_of_bound isCompact_Icc
      (hmeas.comp_measurable (measurable_const.prodMk measurable_id))
      (fun y hy => hsupp (x, y) (fun hxy => hy hxy.2))
      (fun y hy => hbound (x, y) ⟨hx, hy⟩)
  · have hzero : f x = fun _ => 0 := by
      funext y
      exact hsupp (x, y) (fun hxy => hx hxy.1)
    rw [hzero]
    fun_prop

private theorem integral_section_compact_data
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ → ℝ} {s : Set X} {a b C : ℝ}
    (hs : IsCompact s) (hab : a ≤ b)
    (hmeas : MeasureTheory.StronglyMeasurable (Function.uncurry f))
    (hsupp : ∀ z : X × ℝ, z ∉ s ×ˢ Set.Icc a b → f z.1 z.2 = 0)
    (hbound : ∀ z : X × ℝ, z ∈ s ×ˢ Set.Icc a b → ‖f z.1 z.2‖ ≤ C) :
    MeasureTheory.StronglyMeasurable (fun x => ∫ y, f x y) ∧
      (∀ x ∉ s, (∫ y, f x y) = 0) ∧
      (∀ x ∈ s, ‖∫ y, f x y‖ ≤ C * (b - a)) ∧
      MeasureTheory.Integrable (fun x => ∫ y, f x y) μ := by
  have hm : MeasureTheory.StronglyMeasurable (fun x => ∫ y, f x y) :=
    hmeas.integral_prod_right
  have hz : ∀ x ∉ s, (∫ y, f x y) = 0 := by
    intro x hx
    have hzero : f x = fun _ => 0 := by
      funext y
      exact hsupp (x, y) (fun hxy => hx hxy.1)
    rw [hzero, MeasureTheory.integral_zero]
  have hb : ∀ x ∈ s, ‖∫ y, f x y‖ ≤ C * (b - a) := by
    intro x hx
    have heq : (∫ y, f x y) = ∫ y in Set.Icc a b, f x y := by
      rw [← MeasureTheory.integral_indicator measurableSet_Icc]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ Set.Icc a b
      · simp [Set.indicator_of_mem hy]
      · simpa [Set.indicator_of_notMem hy] using
          hsupp (x, y) (fun hxy => hy hxy.2)
    rw [heq]
    calc
      ‖∫ y in Set.Icc a b, f x y‖ ≤ C * MeasureTheory.volume.real (Set.Icc a b) :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const_ae' (by simp)
          (Filter.Eventually.of_forall (fun y hy => hbound (x, y) ⟨hx, hy⟩))
      _ = C * (b - a) := by
        simp [MeasureTheory.measureReal_def, Real.volume_Icc, hab]
  exact ⟨hm, hz, hb, integrable_of_isCompact_of_bound hs hm hz hb⟩

private theorem integral_integral_add_of_isCompact_of_bound
    {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {μ : MeasureTheory.Measure X} [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    {f fA fB : X → ℝ → ℝ} {s : Set X} {a b C : ℝ}
    (hs : IsCompact s) (hab : a ≤ b)
    (hmA : MeasureTheory.StronglyMeasurable (Function.uncurry fA))
    (hsA : ∀ z : X × ℝ, z ∉ s ×ˢ Set.Icc a b → fA z.1 z.2 = 0)
    (hbA : ∀ z : X × ℝ, z ∈ s ×ˢ Set.Icc a b → ‖fA z.1 z.2‖ ≤ C)
    (hmB : MeasureTheory.StronglyMeasurable (Function.uncurry fB))
    (hsB : ∀ z : X × ℝ, z ∉ s ×ˢ Set.Icc a b → fB z.1 z.2 = 0)
    (hbB : ∀ z : X × ℝ, z ∈ s ×ˢ Set.Icc a b → ‖fB z.1 z.2‖ ≤ C)
    (hsum : ∀ x y, f x y = fA x y + fB x y) :
    ∫ x : X, (∫ y : ℝ, f x y) ∂μ =
      (∫ x : X, (∫ y : ℝ, fA x y) ∂μ) +
        ∫ x : X, (∫ y : ℝ, fB x y) ∂μ := by
  have hdataA := integral_section_compact_data (μ := μ) hs hab hmA hsA hbA
  have hdataB := integral_section_compact_data (μ := μ) hs hab hmB hsB hbB
  calc
    ∫ x : X, (∫ y : ℝ, f x y) ∂μ =
        ∫ x : X, ((∫ y : ℝ, fA x y) + ∫ y : ℝ, fB x y) ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with x
      calc
        (∫ y : ℝ, f x y) = ∫ y : ℝ, (fA x y + fB x y) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards with y
          exact hsum x y
        _ = (∫ y : ℝ, fA x y) + ∫ y : ℝ, fB x y :=
          MeasureTheory.integral_add
            (integrable_section_of_isCompact_of_bound hmA hsA hbA x)
            (integrable_section_of_isCompact_of_bound hmB hsB hbB x)
    _ = (∫ x : X, (∫ y : ℝ, fA x y) ∂μ) +
        ∫ x : X, (∫ y : ℝ, fB x y) ∂μ :=
      MeasureTheory.integral_add hdataA.2.2.2 hdataB.2.2.2

private theorem leaf118Four_mem_compact {a b c d e : ℝ}
    (h : 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
      3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) :
    a ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ∧ b ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ∧
      c ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ∧ d ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ∧
      e ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) := by
  rcases h with ⟨he0, hed, hdc, hcb, hba, ha2, ha3, habc, hsum⟩
  have h4 : a + b + c + d < 8 / 9 := by
    by_cases hc : c ≤ 1 / 9
    · nlinarith
    · nlinarith
  have he : (1 / 27 : ℝ) < e := by nlinarith
  have haL : (1 / 27 : ℝ) < a := by linarith
  have hbL : (1 / 27 : ℝ) < b := by linarith
  have hcL : (1 / 27 : ℝ) < c := by linarith
  have hdL : (1 / 27 : ℝ) < d := by linarith
  have hbU : b < 1 / 2 := by linarith
  have hcU : c < 1 / 2 := by linarith
  have hdU : d < 1 / 2 := by linarith
  have heU : e < 1 / 2 := by linarith
  exact ⟨⟨haL.le, ha2.le⟩, ⟨hbL.le, hbU.le⟩, ⟨hcL.le, hcU.le⟩,
    ⟨hdL.le, hdU.le⟩, ⟨he.le, heU.le⟩⟩

private theorem leaf118Four_norm_inv_le {a b c d e : ℝ}
    (h : 0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
      3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) :
    ‖(a * b * c * d * e ^ 2)⁻¹‖ ≤ (27 : ℝ) ^ 6 := by
  obtain ⟨ha, hb, hc, hd, he⟩ := leaf118Four_mem_compact h
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hc0 : 0 < c := by linarith [hc.1]
  have hd0 : 0 < d := by linarith [hd.1]
  have he0 : 0 < e := by linarith [he.1]
  have hp0 : 0 < a * b * c * d * e ^ 2 := by positivity
  have hsmall0 : 0 < (1 / 27 : ℝ) ^ 6 := by positivity
  have hprod : (1 / 27 : ℝ) ^ 6 ≤ a * b * c * d * e ^ 2 := by
    calc
      (1 / 27 : ℝ) ^ 6 = (1 / 27) * (1 / 27) * (1 / 27) * (1 / 27) * (1 / 27) ^ 2 := by ring
      _ ≤ a * b * c * d * e ^ 2 := by
        gcongr <;>
          first
            | exact ha.1
            | exact hb.1
            | exact hc.1
            | exact hd.1
            | exact he.1
            | positivity
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hp0.le)]
  calc
    (a * b * c * d * e ^ 2)⁻¹ ≤ ((1 / 27 : ℝ) ^ 6)⁻¹ :=
      (inv_le_inv₀ hp0 hsmall0).2 hprod
    _ = (27 : ℝ) ^ 6 := by norm_num [div_pow]

open Classical in
private theorem leaf118Four_piece_compact_data
    (R : Set (ℝ × ℝ × ℝ × ℝ × ℝ)) (hR : MeasurableSet R) :
    MeasureTheory.StronglyMeasurable (fun z : ℝ × ℝ × ℝ × ℝ × ℝ =>
      if (0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
          z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧
          3 * z.1 < 1 ∧ z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
          1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2) ∧ z ∈ R then
        (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0) ∧
    (∀ z : ℝ × ℝ × ℝ × ℝ × ℝ,
      z ∉ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ
        (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)))) →
      (if (0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
          z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧
          3 * z.1 < 1 ∧ z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
          1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2) ∧ z ∈ R then
        (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0) = 0) ∧
    (∀ z : ℝ × ℝ × ℝ × ℝ × ℝ,
      ‖(if (0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
          z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧
          3 * z.1 < 1 ∧ z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
          1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2) ∧ z ∈ R then
        (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0)‖ ≤ (27 : ℝ) ^ 6) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Measurable.ite (by measurability) (by fun_prop) measurable_const).stronglyMeasurable
  · intro z hz
    by_cases hc : ((0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
        z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧
        3 * z.1 < 1 ∧ z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
        1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2) ∧ z ∈ R)
    · exact (hz (leaf118Four_mem_compact hc.1)).elim
    · rw [if_neg hc]
  · intro z
    by_cases hc : ((0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
        z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧
        3 * z.1 < 1 ∧ z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
        1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2) ∧ z ∈ R)
    · rw [if_pos hc]
      exact leaf118Four_norm_inv_le hc.1
    · rw [if_neg hc, norm_zero]
      positivity

open Classical in
/-- LEAF: Split the five-variable model integral into the two complementary product ranges, according to whether the four prime logarithms sum below one. -/
theorem leaf118Four_region_split_identity :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    let FA : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            t1 + t2 + t3 + t4 < 2 / 3 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    let FB : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    F = FA + FB := by
  dsimp only
  let R0 : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := Set.univ
  let RA : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {z | z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3}
  let RB : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {z | ¬ z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3}
  let f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e =>
    if (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) ∧
        (a, b, c, d, e) ∈ R0 then
      (a * b * c * d * e ^ 2)⁻¹ else 0
  let fA : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e =>
    if (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) ∧
        (a, b, c, d, e) ∈ RA then
      (a * b * c * d * e ^ 2)⁻¹ else 0
  let fB : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d e =>
    if (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e) ∧
        (a, b, c, d, e) ∈ RB then
      (a * b * c * d * e ^ 2)⁻¹ else 0
  have hR0 : MeasurableSet R0 := by simp [R0]
  have hRA : MeasurableSet RA := by dsimp [RA]; measurability
  have hRB : MeasurableSet RB := by dsimp [RB]; measurability
  have hpA := leaf118Four_piece_compact_data RA hRA
  have hpB := leaf118Four_piece_compact_data RB hRB
  have hpoint : ∀ a b c d e, f a b c d e = fA a b c d e + fB a b c d e := by
    intro a b c d e
    simp only [f, fA, fB, R0, RA, RB, Set.mem_univ, and_true, Set.mem_setOf_eq]
    by_cases hbase : (0 < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧ a < 1 / 2 ∧
        3 * a < 1 ∧ a + b + 3 * c < 1 ∧ 1 < a + b + c + d + 3 * e)
    · by_cases hlow : a + b + c + d < 2 / 3
      · rw [if_pos hbase, if_pos ⟨hbase, hlow⟩,
          if_neg (fun h => h.2 hlow)]
        simp
      · rw [if_pos hbase, if_neg (fun h => hlow h.2), if_pos ⟨hbase, hlow⟩]
        simp
    · rw [if_neg hbase, if_neg (fun h => hbase h.1), if_neg (fun h => hbase h.1)]
      simp
  have h5 : ∀ a b c d : ℝ,
      (∫ e : ℝ, f a b c d e) =
        (∫ e : ℝ, fA a b c d e) + ∫ e : ℝ, fB a b c d e := by
    intro a b c d
    have hAm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun d e : ℝ => fA a b c d e)) := by
      have hm := hpA.1.comp_measurable (g := fun z : ℝ × ℝ => (a, b, c, z.1, z.2)) (by fun_prop)
      simpa only [fA, Function.comp_def, Function.uncurry_def] using hm
    have hAs : ∀ z : ℝ × ℝ,
        z ∉ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fA a b c z.1 z.2 = 0 := by
      intro z hz
      have hzero := hpA.2.1 (a, b, c, z.1, z.2) (fun hm => hz hm.2.2.2)
      simpa only [fA] using hzero
    have hAb : ∀ z : ℝ × ℝ,
        z ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fA a b c z.1 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fA] using hpA.2.2 (a, b, c, z.1, z.2)
    have hBm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun d e : ℝ => fB a b c d e)) := by
      have hm := hpB.1.comp_measurable (g := fun z : ℝ × ℝ => (a, b, c, z.1, z.2)) (by fun_prop)
      simpa only [fB, Function.comp_def, Function.uncurry_def] using hm
    have hBs : ∀ z : ℝ × ℝ,
        z ∉ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fB a b c z.1 z.2 = 0 := by
      intro z hz
      have hzero := hpB.2.1 (a, b, c, z.1, z.2) (fun hm => hz hm.2.2.2)
      simpa only [fB] using hzero
    have hBb : ∀ z : ℝ × ℝ,
        z ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fB a b c z.1 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fB] using hpB.2.2 (a, b, c, z.1, z.2)
    calc
      (∫ e : ℝ, f a b c d e) = ∫ e : ℝ, (fA a b c d e + fB a b c d e) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with e
        exact hpoint a b c d e
      _ = (∫ e : ℝ, fA a b c d e) + ∫ e : ℝ, fB a b c d e :=
        MeasureTheory.integral_add
          (integrable_section_of_isCompact_of_bound hAm hAs hAb d)
          (integrable_section_of_isCompact_of_bound hBm hBs hBb d)
  have h4 : ∀ a b c : ℝ,
      (∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
        (∫ d : ℝ, ∫ e : ℝ, fA a b c d e) + ∫ d : ℝ, ∫ e : ℝ, fB a b c d e := by
    intro a b c
    have hAm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun d e : ℝ => fA a b c d e)) := by
      have hm := hpA.1.comp_measurable (g := fun z : ℝ × ℝ => (a, b, c, z.1, z.2)) (by fun_prop)
      simpa only [fA, Function.comp_def, Function.uncurry_def] using hm
    have hAs : ∀ z : ℝ × ℝ,
        z ∉ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fA a b c z.1 z.2 = 0 := by
      intro z hz
      have hzero := hpA.2.1 (a, b, c, z.1, z.2) (fun hm => hz hm.2.2.2)
      simpa only [fA] using hzero
    have hAb : ∀ z : ℝ × ℝ,
        z ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fA a b c z.1 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fA] using hpA.2.2 (a, b, c, z.1, z.2)
    have hBm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun d e : ℝ => fB a b c d e)) := by
      have hm := hpB.1.comp_measurable (g := fun z : ℝ × ℝ => (a, b, c, z.1, z.2)) (by fun_prop)
      simpa only [fB, Function.comp_def, Function.uncurry_def] using hm
    have hBs : ∀ z : ℝ × ℝ,
        z ∉ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fB a b c z.1 z.2 = 0 := by
      intro z hz
      have hzero := hpB.2.1 (a, b, c, z.1, z.2) (fun hm => hz hm.2.2.2)
      simpa only [fB] using hzero
    have hBb : ∀ z : ℝ × ℝ,
        z ∈ Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fB a b c z.1 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fB] using hpB.2.2 (a, b, c, z.1, z.2)
    exact integral_integral_add_of_isCompact_of_bound isCompact_Icc
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hAm hAs hAb hBm hBs hBb (fun d e => hpoint a b c d e)
  have h3 : ∀ a b : ℝ,
      (∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
        (∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
          ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e := by
    intro a b
    have hAm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : ℝ × ℝ => fun e : ℝ => fA a b z.1 z.2 e)) := by
      have hm := hpA.1.comp_measurable
        (g := fun z : (ℝ × ℝ) × ℝ => (a, b, z.1.1, z.1.2, z.2)) (by fun_prop)
      simpa only [fA, Function.comp_def, Function.uncurry_def] using hm
    have hAs : ∀ z : (ℝ × ℝ) × ℝ,
        z ∉ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fA a b z.1.1 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpA.2.1 (a, b, z.1.1, z.1.2, z.2) (fun hm => hz
        (show z ∈ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨hm.2.2.1, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fA] using hzero
    have hAb : ∀ z : (ℝ × ℝ) × ℝ,
        z ∈ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fA a b z.1.1 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fA] using hpA.2.2 (a, b, z.1.1, z.1.2, z.2)
    have hBm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : ℝ × ℝ => fun e : ℝ => fB a b z.1 z.2 e)) := by
      have hm := hpB.1.comp_measurable
        (g := fun z : (ℝ × ℝ) × ℝ => (a, b, z.1.1, z.1.2, z.2)) (by fun_prop)
      simpa only [fB, Function.comp_def, Function.uncurry_def] using hm
    have hBs : ∀ z : (ℝ × ℝ) × ℝ,
        z ∉ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fB a b z.1.1 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpB.2.1 (a, b, z.1.1, z.1.2, z.2) (fun hm => hz
        (show z ∈ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨hm.2.2.1, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fB] using hzero
    have hBb : ∀ z : (ℝ × ℝ) × ℝ,
        z ∈ (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fB a b z.1.1 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fB] using hpB.2.2 (a, b, z.1.1, z.1.2, z.2)
    have hdA := integral_section_compact_data (μ := MeasureTheory.volume)
      (isCompact_Icc.prod isCompact_Icc) (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hAm hAs hAb
    have hdB := integral_section_compact_data (μ := MeasureTheory.volume)
      (isCompact_Icc.prod isCompact_Icc) (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hBm hBs hBb
    exact integral_integral_add_of_isCompact_of_bound isCompact_Icc
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hdA.1 hdA.2.1 hdA.2.2.1 hdB.1 hdB.2.1 hdB.2.2.1
      (fun c d => h5 a b c d)
  have h2 : ∀ a : ℝ,
      (∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
        (∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
          ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e := by
    intro a
    have hAm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : (ℝ × ℝ) × ℝ => fun e : ℝ => fA a z.1.1 z.1.2 z.2 e)) := by
      have hm := hpA.1.comp_measurable
        (g := fun z : ((ℝ × ℝ) × ℝ) × ℝ => (a, z.1.1.1, z.1.1.2, z.1.2, z.2)) (by fun_prop)
      simpa only [fA, Function.comp_def, Function.uncurry_def] using hm
    have hAs : ∀ z : ((ℝ × ℝ) × ℝ) × ℝ,
        z ∉ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fA a z.1.1.1 z.1.1.2 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpA.2.1 (a, z.1.1.1, z.1.1.2, z.1.2, z.2) (fun hm => hz
        (show z ∈ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨⟨hm.2.1, hm.2.2.1⟩, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fA] using hzero
    have hAb : ∀ z : ((ℝ × ℝ) × ℝ) × ℝ,
        z ∈ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fA a z.1.1.1 z.1.1.2 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fA] using hpA.2.2 (a, z.1.1.1, z.1.1.2, z.1.2, z.2)
    have hBm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : (ℝ × ℝ) × ℝ => fun e : ℝ => fB a z.1.1 z.1.2 z.2 e)) := by
      have hm := hpB.1.comp_measurable
        (g := fun z : ((ℝ × ℝ) × ℝ) × ℝ => (a, z.1.1.1, z.1.1.2, z.1.2, z.2)) (by fun_prop)
      simpa only [fB, Function.comp_def, Function.uncurry_def] using hm
    have hBs : ∀ z : ((ℝ × ℝ) × ℝ) × ℝ,
        z ∉ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fB a z.1.1.1 z.1.1.2 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpB.2.1 (a, z.1.1.1, z.1.1.2, z.1.2, z.2) (fun hm => hz
        (show z ∈ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨⟨hm.2.1, hm.2.2.1⟩, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fB] using hzero
    have hBb : ∀ z : ((ℝ × ℝ) × ℝ) × ℝ,
        z ∈ ((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fB a z.1.1.1 z.1.1.2 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fB] using hpB.2.2 (a, z.1.1.1, z.1.1.2, z.1.2, z.2)
    have heA := integral_section_compact_data (μ := MeasureTheory.volume)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hAm hAs hAb
    have heB := integral_section_compact_data (μ := MeasureTheory.volume)
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hBm hBs hBb
    have hdA := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : ℝ × ℝ => fun d : ℝ => ∫ e : ℝ, fA a z.1 z.2 d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27))
      (isCompact_Icc.prod isCompact_Icc) (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      heA.1 heA.2.1 heA.2.2.1
    have hdB := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : ℝ × ℝ => fun d : ℝ => ∫ e : ℝ, fB a z.1 z.2 d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27))
      (isCompact_Icc.prod isCompact_Icc) (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      heB.1 heB.2.1 heB.2.2.1
    exact integral_integral_add_of_isCompact_of_bound isCompact_Icc
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hdA.1 hdA.2.1 hdA.2.2.1 hdB.1 hdB.2.1 hdB.2.2.1
      (fun b c => h4 a b c)
  have h1 :
      (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
        (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
          ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e := by
    have hAm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : ((ℝ × ℝ) × ℝ) × ℝ => fun e : ℝ =>
          fA z.1.1.1 z.1.1.2 z.1.2 z.2 e)) := by
      have hm := hpA.1.comp_measurable
        (g := fun z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)) (by fun_prop)
      simpa only [fA, Function.comp_def, Function.uncurry_def] using hm
    have hAs : ∀ z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ,
        z ∉ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fA z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpA.2.1 (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2) (fun hm => hz
        (show z ∈ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨⟨⟨hm.1, hm.2.1⟩, hm.2.2.1⟩, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fA] using hzero
    have hAb : ∀ z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ,
        z ∈ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fA z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fA] using hpA.2.2 (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)
    have hBm : MeasureTheory.StronglyMeasurable (Function.uncurry
        (fun z : ((ℝ × ℝ) × ℝ) × ℝ => fun e : ℝ =>
          fB z.1.1.1 z.1.1.2 z.1.2 z.2 e)) := by
      have hm := hpB.1.comp_measurable
        (g := fun z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ =>
          (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)) (by fun_prop)
      simpa only [fB, Function.comp_def, Function.uncurry_def] using hm
    have hBs : ∀ z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ,
        z ∉ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        fB z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2 = 0 := by
      intro z hz
      have hzero := hpB.2.1 (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2) (fun hm => hz
        (show z ∈ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) from
          ⟨⟨⟨⟨hm.1, hm.2.1⟩, hm.2.2.1⟩, hm.2.2.2.1⟩, hm.2.2.2.2⟩))
      simpa only [fB] using hzero
    have hBb : ∀ z : (((ℝ × ℝ) × ℝ) × ℝ) × ℝ,
        z ∈ (((Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
          Set.Icc (1 / 27 : ℝ) (1 / 2) →
        ‖fB z.1.1.1.1 z.1.1.1.2 z.1.1.2 z.1.2 z.2‖ ≤ (27 : ℝ) ^ 6 :=
      fun z _ => by simpa only [fB] using hpB.2.2 (z.1.1.1.1, z.1.1.1.2, z.1.1.2, z.1.2, z.2)
    have heA := integral_section_compact_data (μ := MeasureTheory.volume)
      (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hAm hAs hAb
    have heB := integral_section_compact_data (μ := MeasureTheory.volume)
      (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hBm hBs hBb
    have hdA := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : (ℝ × ℝ) × ℝ => fun d : ℝ =>
        ∫ e : ℝ, fA z.1.1 z.1.2 z.2 d e)
      (s := (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
        Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27))
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) heA.1 heA.2.1 heA.2.2.1
    have hdB := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : (ℝ × ℝ) × ℝ => fun d : ℝ =>
        ∫ e : ℝ, fB z.1.1 z.1.2 z.2 d e)
      (s := (Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2)) ×ˢ
        Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27))
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) heB.1 heB.2.1 heB.2.2.1
    have hcA := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : ℝ × ℝ => fun c : ℝ =>
        ∫ d : ℝ, ∫ e : ℝ, fA z.1 z.2 c d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27))
      (isCompact_Icc.prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hdA.1 hdA.2.1 hdA.2.2.1
    have hcB := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun z : ℝ × ℝ => fun c : ℝ =>
        ∫ d : ℝ, ∫ e : ℝ, fB z.1 z.2 c d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27))
      (isCompact_Icc.prod isCompact_Icc)
      (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2) hdB.1 hdB.2.1 hdB.2.2.1
    have hbA := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun a : ℝ => fun b : ℝ =>
        ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27))
      isCompact_Icc (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hcA.1 hcA.2.1 hcA.2.2.1
    have hbB := integral_section_compact_data (μ := MeasureTheory.volume)
      (f := fun a : ℝ => fun b : ℝ =>
        ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e)
      (s := Set.Icc (1 / 27 : ℝ) (1 / 2))
      (C := (27 : ℝ) ^ 6 * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27) * (1 / 2 - 1 / 27))
      isCompact_Icc (by norm_num : (1 / 27 : ℝ) ≤ 1 / 2)
      hcB.1 hcB.2.1 hcB.2.2.1
    calc
      (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
          ∫ a : ℝ, ((∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
            ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with a
        exact h2 a
      _ = (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
          ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e :=
        MeasureTheory.integral_add hbA.2.2.2 hbB.2.2.2
  have hfull :
      (1 / 2 : ℝ) * (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, f a b c d e) =
        (1 / 2 : ℝ) * (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fA a b c d e) +
        (1 / 2 : ℝ) * (∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, ∫ d : ℝ, ∫ e : ℝ, fB a b c d e) := by
    rw [h1]
    ring
  simpa [f, fA, fB, R0, RA, RB, and_assoc] using hfull

open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number below D to the two thirds power by the low-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_low_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FA : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            t1 + t2 + t3 + t4 < 2 / 3 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) := by
  sorry

open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number at least D to the two thirds power by the high-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_high_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FB : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := by
  sorry

open Classical in
/-- Helper identity splitting the inner chain sum into its low-product and high-product parts. -/
private theorem leaf118Four_inner_sum_split (D : ℝ) (q : ℕ) (PP : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
        ∏ p ∈ T, g p
      = (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p)
        + (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4))
    (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)) (fun T => ∏ p ∈ T, g p)]
  congr 1
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl

open Classical in
/-- Assembly of the two complementary product-range estimates and the model-integral split into the exact rank-five statement. -/
theorem leaf118TwoF_card_four_simplex_approx_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) : let F : ℝ := (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ 1 < t1 + t2 + t3 + t4 + 3 * t5 then (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0); ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ, (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) → ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) → (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D → ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤ Real.log z' / Real.log w * (1 + K / Real.log w)) → ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q * ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4), ∏ p ∈ T, g p ≤ (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
  dsimp only
  set F : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFdef
  set FA : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          t1 + t2 + t3 + t4 < 2 / 3 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFAdef
  set FB : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFBdef
  obtain ⟨DA, hA⟩ := leaf118Four_low_product_half K hK ε hε
  obtain ⟨DB, hB⟩ := leaf118Four_high_product_half K hK ε hε
  have hF : F = FA + FB := by
    simpa only [hFdef, hFAdef, hFBdef] using leaf118Four_region_split_identity
  refine ⟨max DA DB, fun D hD PP hPP g hg hAgrow => ?_⟩
  have hA' := hA D (le_trans (le_max_left _ _) hD) PP hPP g hg hAgrow
  have hB' := hB D (le_trans (le_max_right _ _) hD) PP hPP g hg hAgrow
  simp only [← hFAdef] at hA'
  simp only [← hFBdef] at hB'
  have hsum :
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
          ∏ p ∈ T, g p)
      = (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p)
        + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [leaf118Four_inner_sum_split D q PP g, mul_add]
  rw [hsum]
  calc
    (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p) +
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) +
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := add_le_add hA' hB'
    _ = (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
      rw [hF]
      ring

end LeanLab.Cai2002
