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

-- copied basic helper block

section ApproxPrelude

section HelperInline
open MeasureTheory

private lemma ite_to_propDec {α : Type*} (p : Prop) (d : Decidable p) (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  by_cases h : p <;> simp [h]

section ApproxIntegral
private lemma integral_Ioo_indicator (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a < x ∧ x < b then f x else 0) = ∫ x in a..b, f x := by
  have hfun : (fun x : ℝ => if a < x ∧ x < b then f x else 0) = (Set.Ioo a b).indicator f := by
    ext x
    by_cases h : a < x ∧ x < b <;> simp [Set.indicator, Set.mem_Ioo, h]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma integral_inv_sq_Ioo {L U : ℝ} (hL : 0 < L) (hLU : L < U) :
    (∫ e : ℝ, if L < e ∧ e < U then (e ^ 2)⁻¹ else 0) = L⁻¹ - U⁻¹ := by
  rw [integral_Ioo_indicator L U (fun e : ℝ => (e ^ 2)⁻¹) hLU.le]
  have hderiv : ∀ x ∈ Set.uIcc L U, HasDerivAt (fun y : ℝ => -(y)⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hLU.le] at hx
    have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
    have h := (hasDerivAt_id x).inv hx0
    convert h.neg using 1
    · ext y; simp
    · simp [id_eq]; field_simp
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) volume L U := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hLU.le]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    nlinarith [hx.1, hL]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  ring

private lemma integral_inv_interval (a b c : ℝ) (ha : 0 < a) (hab : a < b)
    (P : Prop) [Decidable P] :
    (∫ x : ℝ, if P ∧ (a < x ∧ x < b) then c * x⁻¹ else 0)
      = if P then c * (Real.log b - Real.log a) else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    have hfun : (fun x : ℝ => if P ∧ (a < x ∧ x < b) then c * x⁻¹ else 0)
        = fun x : ℝ => if a < x ∧ x < b then c * x⁻¹ else 0 := by
      funext x; by_cases hx : a < x ∧ x < b <;> simp [hP, hx]
    rw [hfun, integral_Ioo_indicator a b (fun x : ℝ => c * x⁻¹) hab.le]
    rw [intervalIntegral.integral_const_mul]
    have hnot : (0 : ℝ) ∉ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab.le]; rintro ⟨h1, h2⟩; linarith
    rw [integral_inv hnot, Real.log_div (by linarith) ha.ne']
  · rw [if_neg hP]
    have hzero : (fun x : ℝ => if P ∧ (a < x ∧ x < b) then c * x⁻¹ else 0) = fun _ => 0 := by
      funext x; rw [if_neg]; intro h; exact hP h.1
    rw [hzero, MeasureTheory.integral_zero]
private lemma integral_inv_sq_interval (a b c : ℝ) (ha : 0 < a) (hab : a < b)
    (P : Prop) [Decidable P] :
    (∫ x : ℝ, if P ∧ (a < x ∧ x < b) then c * (x ^ 2)⁻¹ else 0)
      = if P then c * (a⁻¹ - b⁻¹) else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    have hfun : (fun x : ℝ => if P ∧ (a < x ∧ x < b) then c * (x ^ 2)⁻¹ else 0)
        = fun x : ℝ => if a < x ∧ x < b then c * (x ^ 2)⁻¹ else 0 := by
      funext x; by_cases hx : a < x ∧ x < b <;> simp [hP, hx]
    rw [hfun, integral_Ioo_indicator a b (fun x : ℝ => c * (x ^ 2)⁻¹) hab.le]
    rw [intervalIntegral.integral_const_mul]
    rw [← integral_Ioo_indicator a b (fun x : ℝ => (x ^ 2)⁻¹) hab.le, integral_inv_sq_Ioo ha hab]
  · rw [if_neg hP]
    have hzero : (fun x : ℝ => if P ∧ (a < x ∧ x < b) then c * (x ^ 2)⁻¹ else 0) = fun _ => 0 := by
      funext x; rw [if_neg]; intro h; exact hP h.1
    rw [hzero, MeasureTheory.integral_zero]
private lemma box_integral5 (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℝ)
    (h1a : 0 < a1) (h1b : a1 < b1) (h2a : 0 < a2) (h2b : a2 < b2)
    (h3a : 0 < a3) (h3b : a3 < b3) (h4a : 0 < a4) (h4b : a4 < b4)
    (h5a : 0 < a5) (h5b : a5 < b5) :
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if ((((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3)) ∧
          (a4 < t4 ∧ t4 < b4)) ∧ (a5 < t5 ∧ t5 < b5) then
        (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
    = (1 / 2 : ℝ) * ((Real.log b1 - Real.log a1) * (Real.log b2 - Real.log a2) *
        (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4)) *
        (a5⁻¹ - b5⁻¹) := by
  have h5 : ∀ t1 t2 t3 t4 : ℝ,
      (∫ t5 : ℝ, if ((((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧
          (a3 < t3 ∧ t3 < b3)) ∧ (a4 < t4 ∧ t4 < b4)) ∧ (a5 < t5 ∧ t5 < b5) then
        (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
      = if (((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧
          (a3 < t3 ∧ t3 < b3)) ∧ (a4 < t4 ∧ t4 < b4) then
          ((1 / 2 : ℝ) * (t1 * t2 * t3 * t4)⁻¹) * (a5⁻¹ - b5⁻¹) else 0 := by
    intro t1 t2 t3 t4
    set P : Prop := (((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧
      (a3 < t3 ∧ t3 < b3)) ∧ (a4 < t4 ∧ t4 < b4) with hPdef
    have hfun : (fun t5 : ℝ => if P ∧ (a5 < t5 ∧ t5 < b5) then
          (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
        = fun t5 : ℝ => if P ∧ (a5 < t5 ∧ t5 < b5) then
            ((1 / 2 : ℝ) * (t1 * t2 * t3 * t4)⁻¹) * (t5 ^ 2)⁻¹ else 0 := by
      funext t5
      by_cases h : P ∧ (a5 < t5 ∧ t5 < b5)
      · rw [if_pos h, if_pos h]
        rw [show t1 * t2 * t3 * t4 * t5 ^ 2 = (t1 * t2 * t3 * t4) * (t5 ^ 2) by ring,
          mul_inv_rev]
        ring
      · rw [if_neg h, if_neg h]
    rw [hfun]
    exact integral_inv_sq_interval a5 b5 ((1 / 2 : ℝ) * (t1 * t2 * t3 * t4)⁻¹) h5a h5b P
  have h4 : ∀ t1 t2 t3 : ℝ,
      (∫ t4 : ℝ, ∫ t5 : ℝ,
        if ((((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3)) ∧
            (a4 < t4 ∧ t4 < b4)) ∧ (a5 < t5 ∧ t5 < b5) then
          (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
      = if ((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3) then
          ((1 / 2 : ℝ) * (t1 * t2 * t3)⁻¹ * (a5⁻¹ - b5⁻¹)) *
            (Real.log b4 - Real.log a4) else 0 := by
    intro t1 t2 t3
    simp_rw [h5]
    set P : Prop := ((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3)
      with hPdef
    have hfun : (fun t4 : ℝ => if P ∧ (a4 < t4 ∧ t4 < b4) then
          ((1 / 2 : ℝ) * (t1 * t2 * t3 * t4)⁻¹) * (a5⁻¹ - b5⁻¹) else 0)
        = fun t4 : ℝ => if P ∧ (a4 < t4 ∧ t4 < b4) then
            ((1 / 2 : ℝ) * (t1 * t2 * t3)⁻¹ * (a5⁻¹ - b5⁻¹)) * t4⁻¹ else 0 := by
      funext t4
      by_cases h : P ∧ (a4 < t4 ∧ t4 < b4)
      · rw [if_pos h, if_pos h]
        rw [show t1 * t2 * t3 * t4 = (t1 * t2 * t3) * t4 by ring, mul_inv_rev]
        ring
      · rw [if_neg h, if_neg h]
    rw [hfun]
    exact integral_inv_interval a4 b4 ((1 / 2 : ℝ) * (t1 * t2 * t3)⁻¹ * (a5⁻¹ - b5⁻¹))
      h4a h4b P
  have h3 : ∀ t1 t2 : ℝ,
      (∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if ((((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3)) ∧
            (a4 < t4 ∧ t4 < b4)) ∧ (a5 < t5 ∧ t5 < b5) then
          (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
      = if (a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2) then
          ((1 / 2 : ℝ) * (t1 * t2)⁻¹ * (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹)) *
            (Real.log b3 - Real.log a3) else 0 := by
    intro t1 t2
    simp_rw [h4]
    set P : Prop := (a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2) with hPdef
    have hfun : (fun t3 : ℝ => if P ∧ (a3 < t3 ∧ t3 < b3) then
          ((1 / 2 : ℝ) * (t1 * t2 * t3)⁻¹ * (a5⁻¹ - b5⁻¹)) *
            (Real.log b4 - Real.log a4) else 0)
        = fun t3 : ℝ => if P ∧ (a3 < t3 ∧ t3 < b3) then
            ((1 / 2 : ℝ) * (t1 * t2)⁻¹ * (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹)) *
              t3⁻¹ else 0 := by
      funext t3
      by_cases h : P ∧ (a3 < t3 ∧ t3 < b3)
      · rw [if_pos h, if_pos h]
        rw [show t1 * t2 * t3 = (t1 * t2) * t3 by ring, mul_inv_rev]
        ring
      · rw [if_neg h, if_neg h]
    rw [hfun]
    exact integral_inv_interval a3 b3
      ((1 / 2 : ℝ) * (t1 * t2)⁻¹ * (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹))
      h3a h3b P
  have h2 : ∀ t1 : ℝ,
      (∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if ((((a1 < t1 ∧ t1 < b1) ∧ (a2 < t2 ∧ t2 < b2)) ∧ (a3 < t3 ∧ t3 < b3)) ∧
            (a4 < t4 ∧ t4 < b4)) ∧ (a5 < t5 ∧ t5 < b5) then
          (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
      = if (a1 < t1 ∧ t1 < b1) then
          ((1 / 2 : ℝ) * t1⁻¹ * (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4) *
            (a5⁻¹ - b5⁻¹)) * (Real.log b2 - Real.log a2) else 0 := by
    intro t1
    simp_rw [h3]
    set P : Prop := (a1 < t1 ∧ t1 < b1) with hPdef
    have hfun : (fun t2 : ℝ => if P ∧ (a2 < t2 ∧ t2 < b2) then
          ((1 / 2 : ℝ) * (t1 * t2)⁻¹ * (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹)) *
            (Real.log b3 - Real.log a3) else 0)
        = fun t2 : ℝ => if P ∧ (a2 < t2 ∧ t2 < b2) then
            ((1 / 2 : ℝ) * t1⁻¹ * (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4) *
              (a5⁻¹ - b5⁻¹)) * t2⁻¹ else 0 := by
      funext t2
      by_cases h : P ∧ (a2 < t2 ∧ t2 < b2)
      · rw [if_pos h, if_pos h]
        rw [show t1 * t2 = t1 * t2 by rfl, mul_inv_rev]
        ring
      · rw [if_neg h, if_neg h]
    rw [hfun]
    exact integral_inv_interval a2 b2
      ((1 / 2 : ℝ) * t1⁻¹ * (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4) *
        (a5⁻¹ - b5⁻¹)) h2a h2b P
  simp_rw [h2]
  have h1 : (∫ t1 : ℝ, if (a1 < t1 ∧ t1 < b1) then
      ((1 / 2 : ℝ) * t1⁻¹ * (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4) *
        (a5⁻¹ - b5⁻¹)) * (Real.log b2 - Real.log a2) else 0)
      = (1 / 2 : ℝ) * ((Real.log b1 - Real.log a1) * (Real.log b2 - Real.log a2) *
          (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4)) * (a5⁻¹ - b5⁻¹) := by
    have hfun : (fun t1 : ℝ => if (a1 < t1 ∧ t1 < b1) then
        ((1 / 2 : ℝ) * t1⁻¹ * (Real.log b3 - Real.log a3) * (Real.log b4 - Real.log a4) *
          (a5⁻¹ - b5⁻¹)) * (Real.log b2 - Real.log a2) else 0)
        = fun t1 : ℝ => if True ∧ (a1 < t1 ∧ t1 < b1) then
            ((1 / 2 : ℝ) * (Real.log b2 - Real.log a2) * (Real.log b3 - Real.log a3) *
              (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹)) * t1⁻¹ else 0 := by
      funext t1; by_cases h1 : a1 < t1 ∧ t1 < b1
      · rw [if_pos h1, if_pos ⟨trivial, h1⟩]; ring
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    rw [hfun]
    rw [integral_inv_interval a1 b1
      ((1 / 2 : ℝ) * (Real.log b2 - Real.log a2) * (Real.log b3 - Real.log a3) *
        (Real.log b4 - Real.log a4) * (a5⁻¹ - b5⁻¹)) h1a h1b True]
    simp only [if_true]
    ring
  exact h1
end ApproxIntegral

section Leaf118Assembly

private lemma integrate_prod2 (f : ℝ × ℝ → ℝ) (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    (∫ z : ℝ × ℝ, f z) = ∫ t1 : ℝ, ∫ t2 : ℝ, f (t1, t2) := by
  rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) =
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod (MeasureTheory.volume : MeasureTheory.Measure ℝ) from rfl]
  exact MeasureTheory.integral_prod f hf

private lemma integrate_prod3 (f : ℝ × (ℝ × ℝ) → ℝ)
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    (∫ z : ℝ × (ℝ × ℝ), f z) =
      ∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, f (t1, (t2, t3)) := by
  rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (ℝ × ℝ))) =
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) from rfl]
  rw [MeasureTheory.integral_prod f hf]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.prod_right_ae] with t1 ht1
  exact integrate_prod2 (fun z : ℝ × ℝ => f (t1, z)) ht1

private lemma integrate_prod4 (f : ℝ × (ℝ × (ℝ × ℝ)) → ℝ)
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    (∫ z : ℝ × (ℝ × (ℝ × ℝ)), f z) =
      ∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, f (t1, (t2, (t3, t4))) := by
  rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (ℝ × (ℝ × ℝ)))) =
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (ℝ × ℝ))) from rfl]
  rw [MeasureTheory.integral_prod f hf]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.prod_right_ae] with t1 ht1
  exact integrate_prod3 (fun z : ℝ × (ℝ × ℝ) => f (t1, z)) ht1

private lemma integrate_prod5 (f : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) → ℝ)
    (hf : MeasureTheory.Integrable f MeasureTheory.volume) :
    (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))), f z) =
      ∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        f (t1, (t2, (t3, (t4, t5)))) := by
  rw [show (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) =
      (MeasureTheory.volume : MeasureTheory.Measure ℝ).prod
        (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (ℝ × (ℝ × ℝ)))) from rfl]
  rw [MeasureTheory.integral_prod f hf]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [hf.prod_right_ae] with t1 ht1
  exact integrate_prod4 (fun z : ℝ × (ℝ × (ℝ × ℝ)) => f (t1, z)) ht1

private lemma exists_geometric_grid (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (N : ℕ) (ρ : ℝ), 1 ≤ N ∧ 1 < ρ ∧ ρ ≤ 1 + δ ∧ ρ ^ N = 15 ∧
      Real.log ρ = Real.log 15 / N ∧ 2 * Real.log 15 / δ ≤ (N : ℝ) ∧
      (N : ℝ) ≤ 2 * Real.log 15 / δ + 1 := by
  have hlog15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
  let N : ℕ := Nat.ceil (2 * Real.log 15 / δ)
  have hNge : 2 * Real.log 15 / δ ≤ (N : ℝ) := Nat.le_ceil _
  have hNlt : (N : ℝ) < 2 * Real.log 15 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNpos : 0 < N := by
    have : 0 < 2 * Real.log 15 / δ := by positivity
    exact Nat.ceil_pos.mpr this
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt hNpos
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hNpos)
  let ρ : ℝ := (15 : ℝ) ^ ((1 : ℝ) / (N : ℝ))
  have hρpos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  have hlogρ : Real.log ρ = Real.log 15 / N := by
    rw [show ρ = (15 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) from rfl, Real.log_rpow (by norm_num)]
    ring
  have hρgt : 1 < ρ := by
    rw [show ρ = (15 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) from rfl]
    have h := Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 15)
      (by positivity : (0 : ℝ) < (1 : ℝ) / (N : ℝ))
    simpa using h
  have hρN : ρ ^ N = 15 := by
    rw [show ρ = (15 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) from rfl, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 15)]
    have h1 : ((1 : ℝ) / (N : ℝ)) * (N : ℝ) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  have hlog1δ : δ / 2 ≤ Real.log (1 + δ) := by
    have hinvpos : (0 : ℝ) < 1 / (1 + δ) := by positivity
    have h := Real.log_le_sub_one_of_pos hinvpos
    have hval : (1 : ℝ) / (1 + δ) - 1 = -(δ / (1 + δ)) := by field_simp; ring
    have hlogeq : Real.log (1 / (1 + δ)) = - Real.log (1 + δ) := by
      rw [one_div, Real.log_inv]
    rw [hlogeq, hval] at h
    have hge : δ / 2 ≤ δ / (1 + δ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have hlogρle : Real.log ρ ≤ Real.log (1 + δ) := by
    rw [hlogρ]
    have hdiv : Real.log 15 / (N : ℝ) ≤ δ / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
      have hmul := (div_le_iff₀ hδ0).mp hNge
      nlinarith
    linarith
  have hρle : ρ ≤ 1 + δ := by
    have h := (Real.log_le_log_iff hρpos (by positivity : (0 : ℝ) < 1 + δ)).mp hlogρle
    exact h
  exact ⟨N, ρ, hN1, hρgt, hρle, hρN, hlogρ, hNge, le_of_lt hNlt⟩

private lemma sum_comp_bins (N : ℕ) (S : Finset ℕ) (b : ℕ → ℕ)
    (hb : ∀ p ∈ S, b p ∈ Finset.range N) (F : ℕ → ℝ) :
    ∑ p ∈ S, F p = ∑ k ∈ Finset.range N, ∑ p ∈ S.filter (fun p => b p = k), F p := by
  classical
  symm
  calc
    ∑ k ∈ Finset.range N, ∑ p ∈ S.filter (fun p => b p = k), F p
        = ∑ k ∈ Finset.range N, ∑ p ∈ S, if b p = k then F p else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_filter]
    _ = ∑ p ∈ S, ∑ k ∈ Finset.range N, if b p = k then F p else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ p ∈ S, F p := by
          apply Finset.sum_congr rfl
          intro p hp
          have hmem : b p ∈ Finset.range N := hb p hp
          rw [Finset.sum_eq_single (b p)]
          · simp
          · intro k hk hne
            rw [if_neg (Ne.symm hne)]
          · intro hnot
            exact absurd hmem hnot

private lemma exists_binIndex (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hρN : ρ ^ N = 15)
    {t : ℝ} (ht0 : (1 / 45 : ℝ) ≤ t) (ht1 : t < 1 / 3) :
    ∃ k : ℕ, k < N ∧ (1 / 45 : ℝ) * ρ ^ k ≤ t ∧ t < (1 / 45 : ℝ) * ρ ^ (k + 1) := by
  have hNpos : 0 < N := by
    by_contra h
    have hz : N = 0 := by omega
    rw [hz, pow_zero] at hρN
    norm_num at hρN
  have hρ0 : 0 < ρ := by linarith
  have hex : ∃ k : ℕ, t < (1 / 45 : ℝ) * ρ ^ (k + 1) := by
    refine ⟨N - 1, ?_⟩
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
    rw [hN1, hρN]
    norm_num
    linarith
  let k : ℕ := Nat.find hex
  have hk_spec : t < (1 / 45 : ℝ) * ρ ^ (k + 1) := Nat.find_spec hex
  have hk_le : k ≤ N - 1 := Nat.find_min' hex (by
    have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)
    rw [hN1, hρN]; norm_num; linarith)
  have hkN : k < N := lt_of_le_of_lt hk_le (Nat.sub_lt hNpos Nat.zero_lt_one)
  have hak : (1 / 45 : ℝ) * ρ ^ k ≤ t := by
    by_cases hk0 : k = 0
    · rw [hk0]; simpa using ht0
    · have hprev : ¬ t < (1 / 45 : ℝ) * ρ ^ ((k - 1) + 1) :=
        Nat.find_min hex (by omega)
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0))
      rw [hk1] at hprev
      linarith
  exact ⟨k, hkN, hak, hk_spec⟩

private lemma binIndex_unique (ρ : ℝ) (hρ : 1 < ρ) {k l : ℕ} {t : ℝ}
    (hk : (1 / 45 : ℝ) * ρ ^ k ≤ t ∧ t < (1 / 45 : ℝ) * ρ ^ (k + 1))
    (hl : (1 / 45 : ℝ) * ρ ^ l ≤ t ∧ t < (1 / 45 : ℝ) * ρ ^ (l + 1)) :
    k = l := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · have hpow : ρ ^ (k + 1) ≤ ρ ^ l :=
      pow_le_pow_right₀ hρ.le (by omega)
    have hle' : (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ (1 / 45 : ℝ) * ρ ^ l :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith [hk.2, hl.1]
  · have hpow : ρ ^ (l + 1) ≤ ρ ^ k :=
      pow_le_pow_right₀ hρ.le (by omega)
    have hle' : (1 / 45 : ℝ) * ρ ^ (l + 1) ≤ (1 / 45 : ℝ) * ρ ^ k :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    linarith [hl.2, hk.1]

private lemma leaf118_region_mem_cube {t1 t2 t3 t4 t5 : ℝ}
    (h : 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ 1 < t1 + t2 + t3 + t4 + 3 * t5) :
    (1 / 45 : ℝ) < t1 ∧ t1 < 1 / 3 ∧
    (1 / 45 : ℝ) < t2 ∧ t2 < 1 / 3 ∧
    (1 / 45 : ℝ) < t3 ∧ t3 < 1 / 3 ∧
    (1 / 45 : ℝ) < t4 ∧ t4 < 1 / 3 ∧
    (1 / 45 : ℝ) < t5 ∧ t5 < 1 / 3 := by
  rcases h with ⟨ht50, h54, h43, h32, h21, ht12, ht13, hsum3, hsum5⟩
  have ht1lt : t1 < 1 / 3 := by linarith
  have ht2lt : t2 < 1 / 3 := by linarith
  have ht12sum : t1 + t2 < 2 / 3 := by linarith
  have ht3gt15 : (1 / 15 : ℝ) < t3 := by
    have h1 : (1 / 3 : ℝ) < t3 + t4 + 3 * t5 := by linarith
    have h2 : t3 + t4 + 3 * t5 < 5 * t3 := by linarith
    linarith
  have ht5gt : (1 / 45 : ℝ) < t5 := by
    have h1 : t1 + t2 + t3 + t4 < 1 - t3 := by
      have h2 : t1 + t2 + t3 + t4 < t1 + t2 + 2 * t3 := by linarith
      linarith
    linarith
  have ht4gt : (1 / 45 : ℝ) < t4 := by linarith
  have ht3gt : (1 / 45 : ℝ) < t3 := by linarith
  have ht2gt : (1 / 45 : ℝ) < t2 := by linarith
  have ht1gt : (1 / 45 : ℝ) < t1 := by linarith
  have ht3lt : t3 < 1 / 3 := by linarith
  have ht4lt : t4 < 1 / 3 := by linarith
  have ht5lt : t5 < 1 / 3 := by linarith
  exact ⟨ht1gt, ht1lt, ht2gt, ht2lt, ht3gt, ht3lt, ht4gt, ht4lt, ht5gt, ht5lt⟩


private lemma card_geom_fiber_le (ρ : ℝ) (hρ : 1 < ρ) (hδ : ρ - 1 < 1 / 45)
    (A W : ℝ) (hW0 : 0 ≤ W) (hW : W ≤ ρ - 1) (N : ℕ) :
    ((Finset.range N).filter (fun k => A < (1 / 45 : ℝ) * ρ ^ k ∧
      (1 / 45 : ℝ) * ρ ^ k ≤ A + W)).card ≤ 46 := by
  classical
  let S : Finset ℕ := (Finset.range N).filter (fun k => A < (1 / 45 : ℝ) * ρ ^ k ∧
    (1 / 45 : ℝ) * ρ ^ k ≤ A + W)
  change S.card ≤ 46
  by_cases h0 : S.card = 0
  · rw [h0]; norm_num
  have hm0 : 0 < S.card := Nat.pos_of_ne_zero h0
  let e := S.orderEmbOfFin (rfl : S.card = S.card)
  have hmem : ∀ i : Fin S.card, e i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl i
  have hmono : StrictMono e := (S.orderEmbOfFin (rfl : S.card = S.card)).strictMono
  have hstep : ∀ j (hj : j + 1 < S.card),
      (1 / 45 : ℝ) * ρ ^ (e ⟨j + 1, hj⟩) ≥
        (1 / 45 : ℝ) * ρ ^ (e ⟨j, Nat.lt_of_succ_lt hj⟩) +
          (1 / 45 : ℝ) * (ρ - 1) := by
    intro j hj
    have hjlt : j < S.card := Nat.lt_of_succ_lt hj
    have hlt : (⟨j, hjlt⟩ : Fin S.card) < ⟨j + 1, hj⟩ := by
      simp [Fin.lt_def]
    have hidx : e ⟨j, hjlt⟩ < e ⟨j + 1, hj⟩ := hmono hlt
    have hpowle : ρ ^ (e ⟨j, hjlt⟩ + 1) ≤ ρ ^ (e ⟨j + 1, hj⟩) :=
      pow_le_pow_right₀ hρ.le (Nat.succ_le_of_lt hidx)
    have h1 : (1 : ℝ) ≤ ρ ^ (e ⟨j, hjlt⟩) := one_le_pow₀ hρ.le
    have hδnn : 0 ≤ (1 / 45 : ℝ) * (ρ - 1) := by positivity
    have hmul : (1 / 45 : ℝ) * (ρ - 1) ≤ ((1 / 45 : ℝ) * (ρ - 1)) * ρ ^ (e ⟨j, hjlt⟩) := by
      simpa using mul_le_mul_of_nonneg_left h1 hδnn
    calc (1 / 45 : ℝ) * ρ ^ (e ⟨j + 1, hj⟩)
        ≥ (1 / 45 : ℝ) * ρ ^ (e ⟨j, hjlt⟩ + 1) := by gcongr
      _ = (1 / 45 : ℝ) * (ρ ^ (e ⟨j, hjlt⟩) * ρ) := by rw [pow_succ]
      _ = (1 / 45 : ℝ) * ρ ^ (e ⟨j, hjlt⟩) + ((1 / 45 : ℝ) * (ρ - 1)) * ρ ^ (e ⟨j, hjlt⟩) := by ring
      _ ≥ (1 / 45 : ℝ) * ρ ^ (e ⟨j, hjlt⟩) + (1 / 45 : ℝ) * (ρ - 1) := by linarith
  have hbound : ∀ j (hj : j < S.card),
      (1 / 45 : ℝ) * ρ ^ (e ⟨j, hj⟩) ≥
        (1 / 45 : ℝ) * ρ ^ (e ⟨0, hm0⟩) + (j : ℝ) * ((1 / 45 : ℝ) * (ρ - 1)) := by
    intro j
    induction j with
    | zero =>
        intro hj
        have heq : (⟨0, hj⟩ : Fin S.card) = ⟨0, hm0⟩ := by ext; rfl
        simp [heq]
    | succ j ih =>
        intro hj
        have hprev := ih (Nat.lt_of_succ_lt hj)
        have hst := hstep j hj
        have hcast : ((j + 1 : ℕ) : ℝ) * ((1 / 45 : ℝ) * (ρ - 1)) =
            (j : ℝ) * ((1 / 45 : ℝ) * (ρ - 1)) + (1 / 45 : ℝ) * (ρ - 1) := by
          push_cast; ring
        rw [hcast]
        linarith
  have hm1lt : S.card - 1 < S.card := Nat.sub_lt hm0 (by norm_num)
  have hmax := hbound (S.card - 1) hm1lt
  have hmem0 := (Finset.mem_filter.mp (hmem ⟨0, hm0⟩)).2
  have hmemmax := (Finset.mem_filter.mp (hmem ⟨S.card - 1, hm1lt⟩)).2
  have hA0 : A < (1 / 45 : ℝ) * ρ ^ (e ⟨0, hm0⟩) := hmem0.1
  have hAWmax : (1 / 45 : ℝ) * ρ ^ (e ⟨S.card - 1, hm1lt⟩) ≤ A + W := hmemmax.2
  have hcardcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℝ)) (Nat.sub_add_cancel (Nat.succ_le_of_lt hm0))
    push_cast at hc
    linarith
  have hgpos : 0 < (1 / 45 : ℝ) * (ρ - 1) := by positivity
  have hineq : ((S.card : ℝ) - 1) * ((1 / 45 : ℝ) * (ρ - 1)) < W := by
    rw [← hcardcast]
    nlinarith
  have hle46 : (S.card : ℝ) ≤ 46 := by
    have hlt : (S.card : ℝ) - 1 < W / ((1 / 45 : ℝ) * (ρ - 1)) := by
      rw [lt_div_iff₀ hgpos]
      linarith
    have hratio : W / ((1 / 45 : ℝ) * (ρ - 1)) ≤ 45 := by
      rw [div_le_iff₀ hgpos]
      nlinarith
    linarith
  exact_mod_cast hle46

private lemma sum_BI_telescope (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hρN : ρ ^ N = 15) :
    ∑ k ∈ Finset.range N,
      ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹))
      = 21 * (Real.log ρ) ^ 4 := by
  have hρ0 : 0 < ρ := by linarith
  have hsum : ∑ k ∈ Finset.range N,
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
      = 42 := by
    have hfun : ∀ k : ℕ,
        (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
          = 45 * (ρ ^ k)⁻¹ - 45 * (ρ ^ (k + 1))⁻¹ := by
      intro k
      have hpk : ρ ^ k ≠ 0 := by positivity
      have hpk1 : ρ ^ (k + 1) ≠ 0 := by positivity
      field_simp [hpk, hpk1]
    simp_rw [hfun]
    have hsplit : ∑ k ∈ Finset.range N, (45 * (ρ ^ k)⁻¹ - 45 * (ρ ^ (k + 1))⁻¹)
        = 45 * ∑ k ∈ Finset.range N, ((ρ ^ k)⁻¹ - (ρ ^ (k + 1))⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk; ring
    rw [hsplit]
    have htel : ∑ k ∈ Finset.range N, ((ρ ^ k)⁻¹ - (ρ ^ (k + 1))⁻¹)
        = (ρ ^ 0)⁻¹ - (ρ ^ N)⁻¹ := by
      have h := Finset.sum_range_sub (fun k : ℕ => (ρ ^ k)⁻¹) N
      have hneg : ∑ k ∈ Finset.range N, ((ρ ^ k)⁻¹ - (ρ ^ (k + 1))⁻¹)
          = - ∑ k ∈ Finset.range N, ((ρ ^ (k + 1))⁻¹ - (ρ ^ k)⁻¹) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro k hk; ring
      rw [hneg, h]; ring
    rw [htel, hρN]
    norm_num
  have hfactor : ∑ k ∈ Finset.range N,
      ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹))
      = ((1 / 2 : ℝ) * (Real.log ρ) ^ 4) *
        ∑ k ∈ Finset.range N,
          (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹) := by
    rw [Finset.mul_sum]
  rw [hfactor, hsum]
  ring

private lemma sum5_reorder (S : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ k1 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, ∑ k5 ∈ S, F k1 k2 k3 k4 k5)
      = ∑ k5 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, ∑ k1 ∈ S, F k1 k2 k3 k4 k5 := by
  calc
    (∑ k1 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, ∑ k5 ∈ S, F k1 k2 k3 k4 k5)
        = ∑ k1 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k5 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k1 h1
          apply Finset.sum_congr rfl; intro k2 h2
          apply Finset.sum_congr rfl; intro k3 h3
          exact Finset.sum_comm
    _ = ∑ k1 ∈ S, ∑ k2 ∈ S, ∑ k5 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k1 h1
          apply Finset.sum_congr rfl; intro k2 h2
          exact Finset.sum_comm
    _ = ∑ k1 ∈ S, ∑ k5 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k1 h1
          exact Finset.sum_comm
    _ = ∑ k5 ∈ S, ∑ k1 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          exact Finset.sum_comm
    _ = ∑ k5 ∈ S, ∑ k2 ∈ S, ∑ k1 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k5 h5
          exact Finset.sum_comm
    _ = ∑ k5 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k1 ∈ S, ∑ k4 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k5 h5
          apply Finset.sum_congr rfl; intro k2 h2
          exact Finset.sum_comm
    _ = ∑ k5 ∈ S, ∑ k2 ∈ S, ∑ k3 ∈ S, ∑ k4 ∈ S, ∑ k1 ∈ S, F k1 k2 k3 k4 k5 := by
          apply Finset.sum_congr rfl; intro k5 h5
          apply Finset.sum_congr rfl; intro k2 h2
          apply Finset.sum_congr rfl; intro k3 h3
          exact Finset.sum_comm

private lemma slab_boxI_sum_le (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hδ : ρ - 1 < 1 / 45)
    (hρN : ρ ^ N = 15) (A W : ℝ) (hW0 : 0 ≤ W) (hW : W ≤ ρ - 1)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
            (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
        else 0)
    ≤ 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
  classical
  set BI : ℕ → ℝ := fun k =>
    ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)) with hBIdef
  have hBI_nonneg : ∀ k : ℕ, 0 ≤ BI k := by
    intro k
    rw [hBIdef]
    have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
    have hpos : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
    have hpos1 : 0 < (1 / 45 : ℝ) * ρ ^ (k + 1) := by positivity
    have hge : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
      apply inv_anti₀ hpos
      have hpow : ρ ^ k ≤ ρ ^ (k + 1) := pow_le_pow_right₀ hρ.le (Nat.le_succ k)
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 45)
      linarith
    have hfac : 0 ≤ (1 / 2 : ℝ) * (Real.log ρ) ^ 4 := by positivity
    nlinarith
  have hsum5 : ∑ k5 ∈ Finset.range N, BI k5 = 21 * (Real.log ρ) ^ 4 := by
    rw [hBIdef]
    exact sum_BI_telescope N ρ hρ hρN
  have hinner : ∀ k2 k3 k4 k5 : ℕ,
      (∑ k1 ∈ Finset.range N,
        if A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
            (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W
        then BI k5 else 0) ≤ 46 * BI k5 := by
    intro k2 k3 k4 k5
    set A' : ℝ := A - f k2 k3 k4 k5 with hA'def
    have hcard := card_geom_fiber_le ρ hρ hδ A' W hW0 hW N
    have hfilter : (Finset.range N).filter (fun k1 =>
          A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
            (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W) =
        (Finset.range N).filter (fun k1 =>
          A' < (1 / 45 : ℝ) * ρ ^ k1 ∧ (1 / 45 : ℝ) * ρ ^ k1 ≤ A' + W) := by
      ext k1
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hk, h1, h2⟩
        exact ⟨hk, by linarith, by linarith⟩
      · rintro ⟨hk, h1, h2⟩
        exact ⟨hk, by linarith, by linarith⟩
    calc
      (∑ k1 ∈ Finset.range N,
        if A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
            (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W
        then BI k5 else 0)
          = ∑ k1 ∈ (Finset.range N).filter (fun k1 =>
              A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
                (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W), BI k5 := by
            rw [Finset.sum_filter]
      _ = ((Finset.range N).filter (fun k1 =>
              A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
                (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W) |>.card : ℝ) * BI k5 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 46 * BI k5 := by
            apply mul_le_mul_of_nonneg_right _ (hBI_nonneg k5)
            exact_mod_cast (by rw [hfilter]; exact hcard)
  have hreorder := sum5_reorder (Finset.range N) (fun k1 k2 k3 k4 k5 =>
    if A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
        (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W then
      ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
    else 0)
  rw [hreorder]
  calc
    (∑ k5 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k1 ∈ Finset.range N,
          if A < (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ∧
              (1 / 45 : ℝ) * ρ ^ k1 + f k2 k3 k4 k5 ≤ A + W then
            ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
              (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
          else 0)
      ≤ ∑ k5 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, (46 * BI k5) := by
            apply Finset.sum_le_sum; intro k5 hk5
            apply Finset.sum_le_sum; intro k2 hk2
            apply Finset.sum_le_sum; intro k3 hk3
            apply Finset.sum_le_sum; intro k4 hk4
            exact hinner k2 k3 k4 k5
    _ = ∑ k5 ∈ Finset.range N, (N : ℝ) ^ 3 * (46 * BI k5) := by
          apply Finset.sum_congr rfl; intro k5 hk5
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    _ = (N : ℝ) ^ 3 * (46 * ∑ k5 ∈ Finset.range N, BI k5) := by
          have h1 : ∑ k5 ∈ Finset.range N, (N : ℝ) ^ 3 * (46 * BI k5) =
              (N : ℝ) ^ 3 * ∑ k5 ∈ Finset.range N, (46 * BI k5) := by
            rw [Finset.mul_sum]
          have h2 : ∑ k5 ∈ Finset.range N, (46 * BI k5) =
              46 * ∑ k5 ∈ Finset.range N, BI k5 := by
            rw [Finset.mul_sum]
          rw [h2] at h1
          exact h1
    _ = 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          rw [hsum5]; ring


private lemma mem_cube5_iff {z : ℝ × (ℝ × (ℝ × (ℝ × ℝ)))} :
    z ∈ (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ
      (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ
        Set.Icc (1 / 45 : ℝ) (1 / 3))))) ↔
      (1 / 45 : ℝ) ≤ z.1 ∧ z.1 ≤ 1 / 3 ∧
      (1 / 45 : ℝ) ≤ z.2.1 ∧ z.2.1 ≤ 1 / 3 ∧
      (1 / 45 : ℝ) ≤ z.2.2.1 ∧ z.2.2.1 ≤ 1 / 3 ∧
      (1 / 45 : ℝ) ≤ z.2.2.2.1 ∧ z.2.2.2.1 ≤ 1 / 3 ∧
      (1 / 45 : ℝ) ≤ z.2.2.2.2 ∧ z.2.2.2.2 ≤ 1 / 3 := by
  simp only [Set.mem_prod, Set.mem_Icc]
  tauto

private lemma isCompact_cube5 :
    IsCompact (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ
      (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ (Set.Icc (1 / 45 : ℝ) (1 / 3) ×ˢ
        Set.Icc (1 / 45 : ℝ) (1 / 3))))) := by
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))

open Classical in
private lemma integrable_cube_piece
    (S : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) (hS : MeasurableSet S)
    (hsub : ∀ z ∈ S, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3) :
    MeasureTheory.Integrable
      (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
        if z ∈ S then (1 / 2 : ℝ) *
          (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0)
      MeasureTheory.volume := by
  classical
  have hmeas : Measurable (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
      if z ∈ S then (1 / 2 : ℝ) *
        (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0) :=
    Measurable.ite hS (by fun_prop) measurable_const
  refine integrable_of_isCompact_of_bound (μ := MeasureTheory.volume) (C := (45 : ℝ) ^ 6)
    isCompact_cube5 hmeas.stronglyMeasurable ?_ ?_
  · intro z hz
    by_cases hzS : z ∈ S
    · exfalso
      apply hz
      obtain ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩ := hsub z hzS
      rw [mem_cube5_iff]
      exact ⟨le_of_lt h1a, le_of_lt h1b, le_of_lt h2a, le_of_lt h2b,
        le_of_lt h3a, le_of_lt h3b, le_of_lt h4a, le_of_lt h4b,
        le_of_lt h5a, le_of_lt h5b⟩
    · simp [hzS]
  · intro z hz
    rw [mem_cube5_iff] at hz
    obtain ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩ := hz
    by_cases hzS : z ∈ S
    · rw [if_pos hzS, Real.norm_of_nonneg (by positivity)]
      have hprod : (1 / 45 : ℝ) ^ 6 ≤
          z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2 := by
        calc (1 / 45 : ℝ) ^ 6 =
            (1 / 45) * (1 / 45) * (1 / 45) * (1 / 45) * (1 / 45) ^ 2 := by ring
          _ ≤ z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2 := by
            gcongr <;> first
              | exact h1a | exact h2a | exact h3a | exact h4a | exact h5a
              | exact h1b | exact h2b | exact h3b | exact h4b | exact h5b
              | positivity
      have hpos : 0 < z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2 := by positivity
      have hinv : (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ ≤
          ((1 / 45 : ℝ) ^ 6)⁻¹ := (inv_le_inv₀ hpos (by positivity)).2 hprod
      have h45 : ((1 / 45 : ℝ) ^ 6)⁻¹ = (45 : ℝ) ^ 6 := by norm_num [div_pow]
      have hnn : 0 ≤ (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ := by positivity
      nlinarith
    · rw [if_neg hzS, norm_zero]; positivity

private lemma log_geom_diff (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) :
    Real.log ((1 / 45 : ℝ) * ρ ^ (k + 1)) - Real.log ((1 / 45 : ℝ) * ρ ^ k) = Real.log ρ := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

open Classical in
private lemma box_integral_grid5 (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hρN : ρ ^ N = 15)
    (k1 k2 k3 k4 k5 : ℕ) (hk1 : k1 < N) (hk2 : k2 < N) (hk3 : k3 < N)
    (hk4 : k4 < N) (hk5 : k5 < N) :
    (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      if (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) then
        (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0)
      = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹) := by
  classical
  have hρpos : 0 < ρ := by linarith
  let S : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) := {z |
    (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
    (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
    (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
    (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
    (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1)}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hle3 : ∀ k : ℕ, k < N → (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ 1 / 3 := by
    intro k hk
    have hle : k + 1 ≤ N := Nat.succ_le_of_lt hk
    have hpow : ρ ^ (k + 1) ≤ ρ ^ N := pow_le_pow_right₀ hρ.le hle
    rw [hρN] at hpow
    nlinarith
  have hge0 : ∀ k : ℕ, (1 / 45 : ℝ) ≤ (1 / 45 : ℝ) * ρ ^ k := by
    intro k
    have hpow : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρ.le
    nlinarith
  have hsub : ∀ z ∈ S, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro z hz
    dsimp [S] at hz
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    refine ⟨lt_of_le_of_lt (hge0 k1) h1a, lt_of_lt_of_le h1b (hle3 k1 hk1),
      lt_of_le_of_lt (hge0 k2) h2a, lt_of_lt_of_le h2b (hle3 k2 hk2),
      lt_of_le_of_lt (hge0 k3) h3a, lt_of_lt_of_le h3b (hle3 k3 hk3),
      lt_of_le_of_lt (hge0 k4) h4a, lt_of_lt_of_le h4b (hle3 k4 hk4),
      lt_of_le_of_lt (hge0 k5) h5a, lt_of_lt_of_le h5b (hle3 k5 hk5)⟩
  have hint := integrable_cube_piece S hS hsub
  let g : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    if z ∈ S then (1 / 2 : ℝ) *
      (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0
  have hgint : MeasureTheory.Integrable g MeasureTheory.volume := by simpa [g] using hint
  have hFub := integrate_prod5 g hgint
  change (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))), g z) = _
  rw [hFub]
  dsimp only [g]
  have hpowpos : ∀ k : ℕ, (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k := fun k => by positivity
  have h1a : (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k1 := hpowpos k1
  have h2a : (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k2 := hpowpos k2
  have h3a : (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k3 := hpowpos k3
  have h4a : (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k4 := hpowpos k4
  have h5a : (0 : ℝ) < (1 / 45 : ℝ) * ρ ^ k5 := hpowpos k5
  have hltpow : ∀ k : ℕ, (1 / 45 : ℝ) * ρ ^ k < (1 / 45 : ℝ) * ρ ^ (k + 1) := by
    intro k; rw [pow_succ]; nlinarith [hpowpos k]
  have h1b := hltpow k1
  have h2b := hltpow k2
  have h3b := hltpow k3
  have h4b := hltpow k4
  have h5b := hltpow k5
  have hbox := box_integral5 ((1 / 45 : ℝ) * ρ ^ k1) ((1 / 45 : ℝ) * ρ ^ (k1 + 1))
    ((1 / 45 : ℝ) * ρ ^ k2) ((1 / 45 : ℝ) * ρ ^ (k2 + 1))
    ((1 / 45 : ℝ) * ρ ^ k3) ((1 / 45 : ℝ) * ρ ^ (k3 + 1))
    ((1 / 45 : ℝ) * ρ ^ k4) ((1 / 45 : ℝ) * ρ ^ (k4 + 1))
    ((1 / 45 : ℝ) * ρ ^ k5) ((1 / 45 : ℝ) * ρ ^ (k5 + 1))
    h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b
  have hbox_r : (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if (1 / 45 : ℝ) * ρ ^ k1 < t1 ∧ t1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k2 < t2 ∧ t2 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k3 < t3 ∧ t3 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k4 < t4 ∧ t4 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k5 < t5 ∧ t5 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) then
        (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0)
      = (1 / 2 : ℝ) *
        ((Real.log ((1 / 45 : ℝ) * ρ ^ (k1 + 1)) - Real.log ((1 / 45 : ℝ) * ρ ^ k1)) *
         (Real.log ((1 / 45 : ℝ) * ρ ^ (k2 + 1)) - Real.log ((1 / 45 : ℝ) * ρ ^ k2)) *
         (Real.log ((1 / 45 : ℝ) * ρ ^ (k3 + 1)) - Real.log ((1 / 45 : ℝ) * ρ ^ k3)) *
         (Real.log ((1 / 45 : ℝ) * ρ ^ (k4 + 1)) - Real.log ((1 / 45 : ℝ) * ρ ^ k4))) *
        (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹) := by
    simpa only [and_assoc] using hbox
  change (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if (1 / 45 : ℝ) * ρ ^ k1 < t1 ∧ t1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k2 < t2 ∧ t2 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k3 < t3 ∧ t3 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k4 < t4 ∧ t4 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
         (1 / 45 : ℝ) * ρ ^ k5 < t5 ∧ t5 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) then
        (1 / 2 : ℝ) * (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0) = _
  rw [hbox_r]
  simp only [log_geom_diff ρ hρpos]
  ring


private lemma measurable_boxSet5 (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : ℝ) :
    MeasurableSet {z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) |
      a1 < z.1 ∧ z.1 < b1 ∧ a2 < z.2.1 ∧ z.2.1 < b2 ∧
      a3 < z.2.2.1 ∧ z.2.2.1 < b3 ∧ a4 < z.2.2.2.1 ∧ z.2.2.2.1 < b4 ∧
      a5 < z.2.2.2.2 ∧ z.2.2.2.2 < b5} := by
  measurability

open Classical in
private lemma box_sum_le_region_integral
    (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hρN : ρ ^ N = 15)
    (T : Finset (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
    (hT : ∀ s ∈ T, s.1 < N ∧ s.2.1 < N ∧ s.2.2.1 < N ∧ s.2.2.2.1 < N ∧ s.2.2.2.2 < N)
    (R : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) (hR : MeasurableSet R)
    (hbox : ∀ s ∈ T, ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ s.1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (s.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.1 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.1 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.2.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.2.2 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1) → z ∈ R)
    (hcube : ∀ z ∈ R, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3) :
    (∑ s ∈ T, ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹)))
      ≤ ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
          (if z ∈ R then (1 / 2 : ℝ) *
            (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0)
          ∂MeasureTheory.volume := by
  classical
  have hρ0 : 0 < ρ := by linarith
  let raw : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹
  let boxOp : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → Prop :=
    fun s z =>
      (1 / 45 : ℝ) * ρ ^ s.1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (s.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.1 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.1 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.2.1 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (s.2.2.2.1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ s.2.2.2.2 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1)
  have hge0 : ∀ k : ℕ, (1 / 45 : ℝ) ≤ (1 / 45 : ℝ) * ρ ^ k := by
    intro k; have := one_le_pow₀ hρ.le (n := k); nlinarith
  have hle3 : ∀ k : ℕ, k < N → (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ 1 / 3 := by
    intro k hk
    have hpow : ρ ^ (k + 1) ≤ ρ ^ N := pow_le_pow_right₀ hρ.le (Nat.succ_le_of_lt hk)
    rw [hρN] at hpow
    nlinarith
  have hboxsub : ∀ s ∈ T, ∀ z, boxOp s z →
      (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro s hs z hz
    obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := hT s hs
    dsimp [boxOp] at hz
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    exact ⟨lt_of_le_of_lt (hge0 s.1) h1a, lt_of_lt_of_le h1b (hle3 s.1 hk1),
      lt_of_le_of_lt (hge0 s.2.1) h2a, lt_of_lt_of_le h2b (hle3 s.2.1 hk2),
      lt_of_le_of_lt (hge0 s.2.2.1) h3a, lt_of_lt_of_le h3b (hle3 s.2.2.1 hk3),
      lt_of_le_of_lt (hge0 s.2.2.2.1) h4a, lt_of_lt_of_le h4b (hle3 s.2.2.2.1 hk4),
      lt_of_le_of_lt (hge0 s.2.2.2.2) h5a, lt_of_lt_of_le h5b (hle3 s.2.2.2.2 hk5)⟩
  have hboxmeas : ∀ s, MeasurableSet {z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) | boxOp s z} := by
    intro s
    exact measurable_boxSet5 _ _ _ _ _ _ _ _ _ _
  have hint_box : ∀ s ∈ T, MeasureTheory.Integrable
      (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => if boxOp s z then raw z else 0)
      MeasureTheory.volume := by
    intro s hs
    simpa [raw, boxOp] using integrable_cube_piece {z | boxOp s z} (hboxmeas s)
      (fun z hz => hboxsub s hs z hz)
  have hint_R : MeasureTheory.Integrable
      (fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => if z ∈ R then raw z else 0)
      MeasureTheory.volume := integrable_cube_piece R hR hcube
  have hboxint : ∀ s ∈ T,
      (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))), (if boxOp s z then raw z else 0)
        ∂MeasureTheory.volume)
      = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
          (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹) := by
    intro s hs
    obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := hT s hs
    simpa only [boxOp, raw] using box_integral_grid5 N ρ hρ hρN
      s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hk1 hk2 hk3 hk4 hk5
  have hraw_nonneg_box : ∀ s ∈ T, ∀ z, boxOp s z → 0 ≤ raw z := by
    intro s hs z hz
    obtain ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩ := hboxsub s hs z hz
    dsimp [raw]
    positivity
  have hraw_nonneg_R : ∀ z ∈ R, 0 ≤ raw z := by
    intro z hz
    obtain ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩ := hcube z hz
    dsimp [raw]; positivity
  have hdisj : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → ∀ z, ¬ (boxOp s z ∧ boxOp s' z) := by
    intro s hs s' hs' hne z hboth
    apply hne
    rcases s with ⟨k1,k2,k3,k4,k5⟩
    rcases s' with ⟨k1',k2',k3',k4',k5'⟩
    rcases hboth with ⟨h, h'⟩
    dsimp [boxOp] at h h'
    rcases h with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    rcases h' with ⟨h1a',h1b',h2a',h2b',h3a',h3b',h4a',h4b',h5a',h5b'⟩
    have e1 : k1 = k1' := binIndex_unique ρ hρ ⟨le_of_lt h1a, h1b⟩ ⟨le_of_lt h1a', h1b'⟩
    have e2 : k2 = k2' := binIndex_unique ρ hρ ⟨le_of_lt h2a, h2b⟩ ⟨le_of_lt h2a', h2b'⟩
    have e3 : k3 = k3' := binIndex_unique ρ hρ ⟨le_of_lt h3a, h3b⟩ ⟨le_of_lt h3a', h3b'⟩
    have e4 : k4 = k4' := binIndex_unique ρ hρ ⟨le_of_lt h4a, h4b⟩ ⟨le_of_lt h4a', h4b'⟩
    have e5 : k5 = k5' := binIndex_unique ρ hρ ⟨le_of_lt h5a, h5b⟩ ⟨le_of_lt h5a', h5b'⟩
    simp only [e1, e2, e3, e4, e5]
  have hsum_nonneg : ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      0 ≤ ∑ s ∈ T, (if boxOp s z then raw z else 0) := by
    intro z
    apply Finset.sum_nonneg
    intro s hs
    by_cases h : boxOp s z
    · rw [if_pos h]; exact hraw_nonneg_box s hs z h
    · rw [if_neg h]
  have hpoint : ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (∑ s ∈ T, (if boxOp s z then raw z else 0)) ≤
        (if z ∈ R then raw z else 0) := by
    intro z
    by_cases hzR : z ∈ R
    · rw [if_pos hzR]
      by_cases hex : ∃ s ∈ T, boxOp s z
      · obtain ⟨s0, hs0, hbs0⟩ := hex
        have hsum_eq : (∑ s ∈ T, (if boxOp s z then raw z else 0)) =
            (if boxOp s0 z then raw z else 0) := by
          apply Finset.sum_eq_single s0
          · intro s hs hne
            by_cases hb : boxOp s z
            · exact absurd ⟨hb, hbs0⟩ (hdisj s hs s0 hs0 hne z)
            · rw [if_neg hb]
          · intro hnot; exact (hnot hs0).elim
        rw [hsum_eq, if_pos hbs0]
      · have hzero : ∀ s ∈ T, (if boxOp s z then raw z else 0) = 0 := by
          intro s hs
          have : ¬ boxOp s z := by
            intro hb; exact hex ⟨s, hs, hb⟩
          rw [if_neg this]
        rw [Finset.sum_eq_zero hzero]
        exact hraw_nonneg_R z hzR
    · rw [if_neg hzR]
      have hzero : ∀ s ∈ T, (if boxOp s z then raw z else 0) = 0 := by
        intro s hs
        have : ¬ boxOp s z := by
          intro hb
          exact hzR (hbox s hs z (by simpa [boxOp] using hb))
        rw [if_neg this]
      rw [Finset.sum_eq_zero hzero]
  have hintsum := MeasureTheory.integral_finsetSum (μ := MeasureTheory.volume) T
    (f := fun s z => if boxOp s z then raw z else 0) hint_box
  calc
    (∑ s ∈ T, ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹)))
        = ∑ s ∈ T, (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
            (if boxOp s z then raw z else 0) ∂MeasureTheory.volume) := by
          apply Finset.sum_congr rfl; intro s hs; exact (hboxint s hs).symm
    _ = (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
          (∑ s ∈ T, (if boxOp s z then raw z else 0)) ∂MeasureTheory.volume) := hintsum.symm
    _ ≤ (∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
          (if z ∈ R then raw z else 0) ∂MeasureTheory.volume) :=
        MeasureTheory.integral_mono_of_nonneg
          (Filter.Eventually.of_forall hsum_nonneg) hint_R
          (Filter.Eventually.of_forall hpoint)


private lemma eq_boxI_sum_le (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hρN : ρ ^ N = 15) :
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
            ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
        else 0)
      ≤ 4 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
  classical
  let BI : ℕ → ℝ := fun k =>
    ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹))
  have hBI_nonneg : ∀ k : ℕ, 0 ≤ BI k := by
    intro k
    have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
    have hpos : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
    have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
      apply inv_anti₀ hpos
      have hpow : ρ ^ k ≤ ρ ^ (k + 1) := pow_le_pow_right₀ hρ.le (by omega)
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 45)
      linarith
    dsimp [BI]
    nlinarith [mul_nonneg hlog4 (sub_nonneg.mpr hle)]
  have hsum5 : ∑ k5 ∈ Finset.range N, BI k5 = 21 * (Real.log ρ) ^ 4 := by
    dsimp [BI]; exact sum_BI_telescope N ρ hρ hρN
  have hreorder := sum5_reorder (Finset.range N) (fun k1 k2 k3 k4 k5 =>
    if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
        ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then
      ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
        (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
    else 0)
  rw [hreorder]
  have hinner : ∀ k5 ∈ Finset.range N,
      (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N,
          if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then BI k5 else 0)
        ≤ 4 * (N : ℝ) ^ 3 * BI k5 := by
    intro k5 hk5mem
    have hpt : ∀ k1 k2 k3 k4 : ℕ,
        (if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
            ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then BI k5 else 0)
        ≤ (if k1 = k2 then BI k5 else 0) + (if k2 = k3 then BI k5 else 0) +
          (if k3 = k4 then BI k5 else 0) + (if k4 = k5 then BI k5 else 0) := by
      intro k1 k2 k3 k4
      have hnn : ∀ P : Prop, 0 ≤ (if P then BI k5 else 0) := by
        intro P; by_cases hP : P <;> simp [hP, hBI_nonneg k5]
      have h0 := hBI_nonneg k5
      have hT1 := hnn (k1 = k2); have hT2 := hnn (k2 = k3)
      have hT3 := hnn (k3 = k4); have hT4 := hnn (k4 = k5)
      by_cases h : k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
          ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5)
      · rw [if_pos h]
        have hdisj : k1 = k2 ∨ k2 = k3 ∨ k3 = k4 ∨ k4 = k5 := by omega
        rcases hdisj with h1 | h1 | h1 | h1
        · rw [if_pos h1]; split_ifs <;> linarith [hBI_nonneg k5]
        · rw [if_pos h1]; split_ifs <;> linarith [hBI_nonneg k5]
        · rw [if_pos h1]; split_ifs <;> linarith [hBI_nonneg k5]
        · rw [if_pos h1]; split_ifs <;> linarith [hBI_nonneg k5]
      · rw [if_neg h]; split_ifs <;> linarith [hBI_nonneg k5]
    have hsum : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N,
          (if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then BI k5 else 0))
        ≤ ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N,
              ((if k1 = k2 then BI k5 else 0) + (if k2 = k3 then BI k5 else 0) +
                (if k3 = k4 then BI k5 else 0) + (if k4 = k5 then BI k5 else 0)) := by
      apply Finset.sum_le_sum; intro k2 hk2
      apply Finset.sum_le_sum; intro k3 hk3
      apply Finset.sum_le_sum; intro k4 hk4
      apply Finset.sum_le_sum; intro k1 hk1
      exact hpt k1 k2 k3 k4
    have he1 : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N, (if k1 = k2 then BI k5 else 0)) = (N : ℝ) ^ 3 * BI k5 := by
      have hinner : ∀ k2 ∈ Finset.range N,
          (∑ k1 ∈ Finset.range N, (if k1 = k2 then BI k5 else 0)) = BI k5 := by
        intro k2 hk2
        rw [Finset.sum_eq_single k2]
        · simp
        · intro k1 hk1 hne; simp [hne]
        · intro hnot; exact absurd hk2 hnot
      calc (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N, (if k1 = k2 then BI k5 else 0))
          = ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, BI k5 := by
            apply Finset.sum_congr rfl; intro k2 hk2
            apply Finset.sum_congr rfl; intro k3 hk3
            apply Finset.sum_congr rfl; intro k4 hk4
            exact hinner k2 hk2
        _ = (N : ℝ) ^ 3 * BI k5 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have he2 : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N, (if k2 = k3 then BI k5 else 0)) = (N : ℝ) ^ 3 * BI k5 := by
      have hdouble : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          (if k2 = k3 then BI k5 else 0)) = (N : ℝ) * BI k5 := by
        have hinner : ∀ k2 ∈ Finset.range N,
            (∑ k3 ∈ Finset.range N, (if k2 = k3 then BI k5 else 0)) = BI k5 := by
          intro k2 hk2
          rw [Finset.sum_eq_single k2]
          · simp
          · intro k3 hk3 hne; simp [Ne.symm hne]
          · intro hnot; exact absurd hk2 hnot
        calc (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, (if k2 = k3 then BI k5 else 0))
            = ∑ k2 ∈ Finset.range N, BI k5 := Finset.sum_congr rfl hinner
          _ = (N : ℝ) * BI k5 := by simp [Finset.sum_const, nsmul_eq_mul]
      calc (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N, (if k2 = k3 then BI k5 else 0))
          = ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
              (N : ℝ) ^ 2 * (if k2 = k3 then BI k5 else 0) := by
            apply Finset.sum_congr rfl; intro k2 hk2
            apply Finset.sum_congr rfl; intro k3 hk3
            simp [Finset.sum_const, nsmul_eq_mul]; ring
        _ = (N : ℝ) ^ 2 * (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
              (if k2 = k3 then BI k5 else 0)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k2 hk2
            rw [Finset.mul_sum]
        _ = (N : ℝ) ^ 3 * BI k5 := by rw [hdouble]; ring
    have he3 : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N, (if k3 = k4 then BI k5 else 0)) = (N : ℝ) ^ 3 * BI k5 := by
      have hinner : ∀ k3 ∈ Finset.range N,
          (∑ k4 ∈ Finset.range N, ∑ k1 ∈ Finset.range N,
            (if k3 = k4 then BI k5 else 0)) = (N : ℝ) * BI k5 := by
        intro k3 hk3
        have h4 : ∀ k4 ∈ Finset.range N,
            (∑ k1 ∈ Finset.range N, (if k3 = k4 then BI k5 else 0)) =
              if k3 = k4 then (N : ℝ) * BI k5 else 0 := by
          intro k4 hk4
          by_cases h : k3 = k4 <;> simp [h, Finset.sum_const, nsmul_eq_mul]
        calc (∑ k4 ∈ Finset.range N, ∑ k1 ∈ Finset.range N,
              (if k3 = k4 then BI k5 else 0))
            = ∑ k4 ∈ Finset.range N, (if k3 = k4 then (N : ℝ) * BI k5 else 0) :=
              Finset.sum_congr rfl h4
          _ = (N : ℝ) * BI k5 := by
              rw [Finset.sum_eq_single k3]
              · simp
              · intro k4 hk4 hne; simp [Ne.symm hne]
              · intro hnot; exact absurd hk3 hnot
      calc (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N, (if k3 = k4 then BI k5 else 0))
          = ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ((N : ℝ) * BI k5) := by
            apply Finset.sum_congr rfl; intro k2 hk2
            apply Finset.sum_congr rfl; intro k3 hk3
            exact hinner k3 hk3
        _ = (N : ℝ) ^ 3 * BI k5 := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have he4 : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
        ∑ k1 ∈ Finset.range N, (if k4 = k5 then BI k5 else 0)) = (N : ℝ) ^ 3 * BI k5 := by
      have h4 : (∑ k4 ∈ Finset.range N, (if k4 = k5 then BI k5 else 0)) = BI k5 := by
        rw [Finset.sum_eq_single k5]
        · simp
        · intro k4 hk4 hne; simp [hne]
        · intro hnot; exact absurd hk5mem hnot
      calc (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N, (if k4 = k5 then BI k5 else 0))
          = ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
              ((N : ℝ) * (if k4 = k5 then BI k5 else 0)) := by
            apply Finset.sum_congr rfl; intro k2 hk2
            apply Finset.sum_congr rfl; intro k3 hk3
            apply Finset.sum_congr rfl; intro k4 hk4
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (N : ℝ) ^ 2 * ((N : ℝ) * (∑ k4 ∈ Finset.range N,
              (if k4 = k5 then BI k5 else 0))) := by
            have hstep : (∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
                ∑ k4 ∈ Finset.range N, (N : ℝ) * (if k4 = k5 then BI k5 else 0)) =
                ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
                  ((N : ℝ) * ∑ k4 ∈ Finset.range N, (if k4 = k5 then BI k5 else 0)) := by
              apply Finset.sum_congr rfl; intro k2 hk2
              apply Finset.sum_congr rfl; intro k3 hk3
              rw [Finset.mul_sum]
            rw [hstep]
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
        _ = (N : ℝ) ^ 3 * BI k5 := by rw [h4]; ring
    calc _ ≤ ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N,
            ∑ k1 ∈ Finset.range N,
              ((if k1 = k2 then BI k5 else 0) + (if k2 = k3 then BI k5 else 0) +
                (if k3 = k4 then BI k5 else 0) + (if k4 = k5 then BI k5 else 0)) := hsum
      _ = (N : ℝ) ^ 3 * BI k5 + (N : ℝ) ^ 3 * BI k5 +
          (N : ℝ) ^ 3 * BI k5 + (N : ℝ) ^ 3 * BI k5 := by
            simp_rw [Finset.sum_add_distrib]
            rw [he1, he2, he3, he4]
      _ = 4 * (N : ℝ) ^ 3 * BI k5 := by ring
  calc
    (∑ k5 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k1 ∈ Finset.range N,
        if k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
            ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5) then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
        else 0)
      ≤ ∑ k5 ∈ Finset.range N, (4 * (N : ℝ) ^ 3 * BI k5) := by
        apply Finset.sum_le_sum; intro k5 hk5; exact hinner k5 hk5
    _ = 4 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have h1 : ∑ k5 ∈ Finset.range N, (4 * (N : ℝ) ^ 3 * BI k5) =
            4 * (N : ℝ) ^ 3 * ∑ k5 ∈ Finset.range N, BI k5 := by
          rw [Finset.mul_sum]
        rw [h1, hsum5]

end Leaf118Assembly


private lemma ite_disj_le_sum (a : ℝ) (ha : 0 ≤ a) (P1 P2 P3 P4 : Prop)
    [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    [Decidable (P1 ∨ P2 ∨ P3 ∨ P4)] :
    (if P1 ∨ P2 ∨ P3 ∨ P4 then a else 0) ≤
      (if P1 then a else 0) + (if P2 then a else 0) +
        (if P3 then a else 0) + (if P4 then a else 0) := by
  by_cases h1 : P1
  · rw [if_pos (Or.inl h1), if_pos h1]; split_ifs <;> linarith
  · by_cases h2 : P2
    · rw [if_pos (Or.inr (Or.inl h2)), if_pos h2]; split_ifs <;> linarith
    · by_cases h3 : P3
      · rw [if_pos (Or.inr (Or.inr (Or.inl h3))), if_pos h3]; split_ifs <;> linarith
      · by_cases h4 : P4
        · rw [if_pos (Or.inr (Or.inr (Or.inr h4))), if_pos h4]; split_ifs <;> linarith
        · rw [if_neg (by tauto)]; split_ifs <;> linarith

open Classical in
private lemma bad_boxI_sum_le_gen (N : ℕ) (ρ : ℝ) (a BI : ℕ → ℝ)
    (ha : ∀ k, a k = (1 / 45 : ℝ) * ρ ^ k)
    (hBIdef : ∀ k, BI k = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((a k)⁻¹ - (a (k + 1))⁻¹))
    (hρ : 1 < ρ) (hδ : ρ - 1 < 1 / 45) (hρN : ρ ^ N = 15) :
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
            (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
              a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
            (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
              a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
            (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) then BI k5 else 0)
      ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
  classical
  have hBI : ∀ k, 0 ≤ BI k := by
    intro k
    rw [hBIdef k]
    have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
    have hpos : 0 < a k := by rw [ha k]; positivity
    have hpow : ρ ^ k ≤ ρ ^ (k + 1) := pow_le_pow_right₀ hρ.le (by omega)
    have hle : (a k)⁻¹ ≥ (a (k + 1))⁻¹ := by
      apply inv_anti₀ hpos
      rw [ha k, ha (k+1)]
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 45)
      linarith
    nlinarith [mul_nonneg hlog4 (sub_nonneg.mpr hle)]
  have hW1 : (0 : ℝ) ≤ 1 - 1 / ρ ∧ 1 - 1 / ρ ≤ ρ - 1 := by
    constructor
    · have : (1 : ℝ) / ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · have hpos : 0 < ρ := by linarith
      have heq : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
      rw [heq, div_le_iff₀ hpos]
      nlinarith [sq_nonneg (ρ - 1)]
  have hW3 : (0 : ℝ) ≤ 2 / 3 - 2 / (3 * ρ) ∧ 2 / 3 - 2 / (3 * ρ) ≤ ρ - 1 := by
    constructor
    · have h2 : (2 : ℝ) / (3 * ρ) ≤ 2 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · have hpos : 0 < ρ := by linarith
      have heq : 2 / 3 - 2 / (3 * ρ) = 2 * (ρ - 1) / (3 * ρ) := by field_simp
      rw [heq, div_le_iff₀ (by positivity : 0 < 3 * ρ)]
      nlinarith [sq_nonneg (ρ - 1)]
  have hA1 : (1 : ℝ) / ρ + (1 - 1 / ρ) = 1 := by field_simp; ring
  have hA3 : (2 : ℝ) / (3 * ρ) + (2 / 3 - 2 / (3 * ρ)) = 2 / 3 := by field_simp; ring
  have hB1 := slab_boxI_sum_le N ρ hρ hδ hρN (1 / ρ) (1 - 1 / ρ) hW1.1 hW1.2
    (fun k2 k3 k4 k5 => a k2 + 3 * a k3)
  have hB2 := slab_boxI_sum_le N ρ hρ hδ hρN (1 / ρ) (1 - 1 / ρ) hW1.1 hW1.2
    (fun k2 k3 k4 k5 => a k2 + a k3 + a k4 + 3 * a k5)
  have hB3 := slab_boxI_sum_le N ρ hρ hδ hρN (2 / (3 * ρ)) (2 / 3 - 2 / (3 * ρ)) hW3.1 hW3.2
    (fun k2 k3 k4 k5 => a k2 + a k3 + a k4)
  have hB4 := eq_boxI_sum_le N ρ hρ hρN
  have hB1' : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if (1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) then BI k5 else 0)
      ≤ 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    simpa only [hBIdef, hA1, ha] using hB1
  have hB2' : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
            a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) then BI k5 else 0)
      ≤ 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    simpa only [hBIdef, hA1, ha] using hB2
  have hB3' : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
            a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) then BI k5 else 0)
      ≤ 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    simpa only [hBIdef, hA3, ha] using hB3
  have hB4' : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
            ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5)) then BI k5 else 0)
      ≤ 4 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    simpa only [hBIdef, ha] using hB4
  have hsumle : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
            (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
              a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
            (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
              a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
            (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) then BI k5 else 0)
      ≤ (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if (1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) then BI k5 else 0) +
        (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
              a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) then BI k5 else 0) +
        (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
              a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) then BI k5 else 0) +
        (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5)) then BI k5 else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro k1 hk1
    apply Finset.sum_le_sum; intro k2 hk2
    apply Finset.sum_le_sum; intro k3 hk3
    apply Finset.sum_le_sum; intro k4 hk4
    apply Finset.sum_le_sum; intro k5 hk5
    exact ite_disj_le_sum (BI k5) (hBI k5) _ _ _ _
  calc _ ≤ _ := hsumle
    _ ≤ 46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) +
        46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) +
        46 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) +
        4 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by linarith [hB1', hB2', hB3', hB4']
    _ = 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by ring

open Classical in
private lemma bad_boxI_sum_le (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hδ : ρ - 1 < 1 / 45)
    (hρN : ρ ^ N = 15) :
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if ((1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ≤ 1) ∨
            (1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ≤ 1) ∨
            (2 / (3 * ρ) < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4) ≤ 2 / 3) ∨
            (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
        else 0)
      ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
  simpa only using bad_boxI_sum_le_gen N ρ (fun k => (1 / 45 : ℝ) * ρ ^ k)
    (fun k => (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹))
    (fun k => rfl) (fun k => rfl) hρ hδ hρN

private lemma leaf118_region_mem_cube_weak {t1 t2 t3 t4 t5 : ℝ}
    (h : 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ 1 ≤ t1 + t2 + t3 + t4 + 3 * t5) :
    (1 / 45 : ℝ) ≤ t1 ∧ t1 < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ t2 ∧ t2 < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ t3 ∧ t3 < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ t4 ∧ t4 < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ t5 ∧ t5 < 1 / 3 := by
  rcases h with ⟨ht50, h54, h43, h32, h21, ht12, ht13, hsum3, hsum5⟩
  have ht1lt : t1 < 1 / 3 := by linarith
  have ht2lt : t2 < 1 / 3 := by linarith
  have ht12sum : t1 + t2 < 2 / 3 := by linarith
  have ht3gt15 : (1 / 15 : ℝ) ≤ t3 := by
    have h1 : (1 / 3 : ℝ) ≤ t3 + t4 + 3 * t5 := by linarith
    have h2 : t3 + t4 + 3 * t5 < 5 * t3 := by linarith
    linarith
  have ht5ge : (1 / 45 : ℝ) ≤ t5 := by
    have h1 : t1 + t2 + t3 + t4 < 1 - t3 := by
      have h2 : t1 + t2 + t3 + t4 < t1 + t2 + 2 * t3 := by linarith
      linarith
    linarith
  have ht4ge : (1 / 45 : ℝ) ≤ t4 := by linarith
  have ht3ge : (1 / 45 : ℝ) ≤ t3 := by linarith
  have ht2ge : (1 / 45 : ℝ) ≤ t2 := by linarith
  have ht1ge : (1 / 45 : ℝ) ≤ t1 := by linarith
  have ht3lt : t3 < 1 / 3 := by linarith
  have ht4lt : t4 < 1 / 3 := by linarith
  have ht5lt : t5 < 1 / 3 := by linarith
  exact ⟨ht1ge, ht1lt, ht2ge, ht2lt, ht3ge, ht3lt, ht4ge, ht4lt, ht5ge, ht5lt⟩

private lemma mem_prod5_iff (S : Finset ℕ) {x : ℕ × (ℕ × (ℕ × (ℕ × ℕ)))} :
    x ∈ S ×ˢ (S ×ˢ (S ×ˢ (S ×ˢ S))) ↔
      x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2.1 ∈ S ∧ x.2.2.2.1 ∈ S ∧ x.2.2.2.2 ∈ S := by
  simp only [Finset.mem_product]

private lemma sum_prod5_factor (Q1 Q2 Q3 Q4 Q5 : Finset ℕ)
    (W1 W2 W3 W4 W5 : ℕ → ℝ) :
    (∑ x ∈ Q1 ×ˢ (Q2 ×ˢ (Q3 ×ˢ (Q4 ×ˢ Q5))),
      W5 x.1 * W4 x.2.1 * W3 x.2.2.1 * W2 x.2.2.2.1 * W1 x.2.2.2.2)
    = (∑ q ∈ Q1, W5 q) * (∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) *
      (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by
  simp only [Finset.sum_product]
  have hD : ∀ q a b c,
      (∑ d ∈ Q5, W5 q * W4 a * W3 b * W2 c * W1 d) =
        W5 q * W4 a * W3 b * W2 c * (∑ d ∈ Q5, W1 d) := by
    intro q a b c; rw [Finset.mul_sum]
  simp_rw [hD]
  have hC : ∀ q a b,
      (∑ c ∈ Q4, W5 q * W4 a * W3 b * W2 c * (∑ d ∈ Q5, W1 d)) =
        W5 q * W4 a * W3 b * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by
    intro q a b
    calc
      (∑ c ∈ Q4, W5 q * W4 a * W3 b * W2 c * (∑ d ∈ Q5, W1 d))
          = ∑ c ∈ Q4, W2 c * (W5 q * W4 a * W3 b * (∑ d ∈ Q5, W1 d)) := by
            apply Finset.sum_congr rfl; intro c _; ring
      _ = (∑ c ∈ Q4, W2 c) * (W5 q * W4 a * W3 b * (∑ d ∈ Q5, W1 d)) := by
            rw [Finset.sum_mul]
      _ = W5 q * W4 a * W3 b * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by ring
  simp_rw [hC]
  have hB : ∀ q a,
      (∑ b ∈ Q3, W5 q * W4 a * W3 b * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) =
        W5 q * W4 a * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by
    intro q a
    calc
      (∑ b ∈ Q3, W5 q * W4 a * W3 b * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d))
          = ∑ b ∈ Q3, W3 b * (W5 q * W4 a * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) := by
            apply Finset.sum_congr rfl; intro b _; ring
      _ = (∑ b ∈ Q3, W3 b) * (W5 q * W4 a * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) := by
            rw [Finset.sum_mul]
      _ = W5 q * W4 a * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by ring
  simp_rw [hB]
  have hA : ∀ q,
      (∑ a ∈ Q2, W5 q * W4 a * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) =
        W5 q * (∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by
    intro q
    calc
      (∑ a ∈ Q2, W5 q * W4 a * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d))
          = ∑ a ∈ Q2, W4 a * (W5 q * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) := by
            apply Finset.sum_congr rfl; intro a _; ring
      _ = (∑ a ∈ Q2, W4 a) * (W5 q * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) := by
            rw [Finset.sum_mul]
      _ = W5 q * (∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by ring
  simp_rw [hA]
  calc
    (∑ q ∈ Q1, W5 q * (∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d))
        = ∑ q ∈ Q1, (((∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) * W5 q) := by
            apply Finset.sum_congr rfl; intro q _; ring
    _ = ((∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d)) * (∑ q ∈ Q1, W5 q) := by
            exact (Finset.mul_sum Q1 W5 _).symm
    _ = (∑ q ∈ Q1, W5 q) * (∑ a ∈ Q2, W4 a) * (∑ b ∈ Q3, W3 b) * (∑ c ∈ Q4, W2 c) * (∑ d ∈ Q5, W1 d) := by ring

open Classical in
private lemma five_sum_le_bin_sum
    (N : ℕ) (S : Finset ℕ) (bf : ℕ → ℕ) (hb : ∀ p ∈ S, bf p ∈ Finset.range N)
    (W1 W2 W3 W4 W5 : ℕ → ℝ)
    (hW1 : ∀ p ∈ S, 0 ≤ W1 p) (hW2 : ∀ p ∈ S, 0 ≤ W2 p)
    (hW3 : ∀ p ∈ S, 0 ≤ W3 p) (hW4 : ∀ p ∈ S, 0 ≤ W4 p)
    (hW5 : ∀ p ∈ S, 0 ≤ W5 p)
    (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (T : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hPT : ∀ q a b c d, P q a b c d → T (bf d) (bf c) (bf b) (bf a) (bf q)) :
    (∑ q ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      if P q a b c d then W5 q * W4 a * W3 b * W2 c * W1 d else 0)
    ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if T k1 k2 k3 k4 k5 then
          (∑ d ∈ S.filter (fun p => bf p = k1), W1 d) *
          (∑ c ∈ S.filter (fun p => bf p = k2), W2 c) *
          (∑ b ∈ S.filter (fun p => bf p = k3), W3 b) *
          (∑ a ∈ S.filter (fun p => bf p = k4), W4 a) *
          (∑ q ∈ S.filter (fun p => bf p = k5), W5 q)
        else 0 := by
  classical
  let S5 : Finset (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) := S ×ˢ (S ×ˢ (S ×ˢ (S ×ˢ S)))
  let B5 : Finset (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
      (Finset.range N ×ˢ Finset.range N)))
  let bmap : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
    fun x => (bf x.2.2.2.2, (bf x.2.2.2.1, (bf x.2.2.1, (bf x.2.1, bf x.1))))
  let wt : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → ℝ :=
    fun x => W5 x.1 * W4 x.2.1 * W3 x.2.2.1 * W2 x.2.2.2.1 * W1 x.2.2.2.2
  let Pf : (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Prop :=
    fun x => P x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hmem : ∀ x : ℕ × (ℕ × (ℕ × (ℕ × ℕ))),
      x ∈ S5 ↔ x.1 ∈ S ∧ x.2.1 ∈ S ∧ x.2.2.1 ∈ S ∧ x.2.2.2.1 ∈ S ∧ x.2.2.2.2 ∈ S := by
    intro x
    simp only [S5, mem_prod5_iff]
  have hS5sum : (∑ q ∈ S, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
      if P q a b c d then W5 q * W4 a * W3 b * W2 c * W1 d else 0)
      = ∑ x ∈ S5, if Pf x then wt x else 0 := by
    simp only [S5, Finset.sum_product, Pf, wt]
  have hwt_nonneg : ∀ x ∈ S5, 0 ≤ wt x := by
    intro x hx
    rcases (hmem x).1 hx with ⟨hq, ha, hb', hc, hd⟩
    dsimp [wt]
    have := hW5 x.1 hq; have := hW4 x.2.1 ha; have := hW3 x.2.2.1 hb'
    have := hW2 x.2.2.2.1 hc; have := hW1 x.2.2.2.2 hd
    positivity
  have hmap : ∀ x ∈ S5, bmap x ∈ B5 := by
    intro x hx
    rcases (hmem x).1 hx with ⟨hq, ha, hb', hc, hd⟩
    change bmap x ∈ Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
      (Finset.range N ×ˢ Finset.range N)))
    rw [mem_prod5_iff]
    simp only [bmap]
    exact ⟨hb x.2.2.2.2 hd, hb x.2.2.2.1 hc, hb x.2.2.1 hb',
      hb x.2.1 ha, hb x.1 hq⟩
  rw [hS5sum]
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hRHS : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if T k1 k2 k3 k4 k5 then
          (∑ d ∈ S.filter (fun p => bf p = k1), W1 d) *
          (∑ c ∈ S.filter (fun p => bf p = k2), W2 c) *
          (∑ b ∈ S.filter (fun p => bf p = k3), W3 b) *
          (∑ a ∈ S.filter (fun p => bf p = k4), W4 a) *
          (∑ q ∈ S.filter (fun p => bf p = k5), W5 q)
        else 0)
      = ∑ kt ∈ B5,
        if T kt.1 kt.2.1 kt.2.2.1 kt.2.2.2.1 kt.2.2.2.2 then
          (∑ d ∈ S.filter (fun p => bf p = kt.1), W1 d) *
          (∑ c ∈ S.filter (fun p => bf p = kt.2.1), W2 c) *
          (∑ b ∈ S.filter (fun p => bf p = kt.2.2.1), W3 b) *
          (∑ a ∈ S.filter (fun p => bf p = kt.2.2.2.1), W4 a) *
          (∑ q ∈ S.filter (fun p => bf p = kt.2.2.2.2), W5 q)
        else 0 := by
    simp only [B5, Finset.sum_product]
  rw [hRHS]
  apply Finset.sum_le_sum
  intro kt hkt
  rcases kt with ⟨k1, k2, k3, k4, k5⟩
  change (k1, k2, k3, k4, k5) ∈ Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
    (Finset.range N ×ˢ Finset.range N))) at hkt
  rw [mem_prod5_iff] at hkt
  rcases hkt with ⟨hk1, hk2, hk3, hk4, hk5⟩
  let Q1 := S.filter (fun p => bf p = k1)
  let Q2 := S.filter (fun p => bf p = k2)
  let Q3 := S.filter (fun p => bf p = k3)
  let Q4 := S.filter (fun p => bf p = k4)
  let Q5 := S.filter (fun p => bf p = k5)
  have hfiber : ∀ x ∈ S5.filter (fun x => bmap x = (k1, k2, k3, k4, k5)),
      x ∈ Q5 ×ˢ (Q4 ×ˢ (Q3 ×ˢ (Q2 ×ˢ Q1))) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxS, hxbmap⟩
    rcases (hmem x).1 hxS with ⟨hq, ha, hb', hc, hd⟩
    simp only [bmap, Prod.mk.injEq] at hxbmap
    rcases hxbmap with ⟨e1, e2, e3, e4, e5⟩
    simp only [Q5, Q4, Q3, Q2, Q1, Finset.mem_product, Finset.mem_filter]
    exact ⟨⟨hq, e5⟩, ⟨ha, e4⟩, ⟨hb', e3⟩, ⟨hc, e2⟩, ⟨hd, e1⟩⟩
  by_cases hT : T k1 k2 k3 k4 k5
  · rw [if_pos hT]
    have hstep1 : (∑ x ∈ S5.filter (fun x => bmap x = (k1, k2, k3, k4, k5)),
        if Pf x then wt x else 0) ≤
        ∑ x ∈ S5.filter (fun x => bmap x = (k1, k2, k3, k4, k5)), wt x := by
      apply Finset.sum_le_sum; intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      by_cases hPf : Pf x
      · rw [if_pos hPf]
      · rw [if_neg hPf]; exact hwt_nonneg x hxS
    have hstep2 : (∑ x ∈ S5.filter (fun x => bmap x = (k1, k2, k3, k4, k5)), wt x) ≤
        ∑ x ∈ Q5 ×ˢ (Q4 ×ˢ (Q3 ×ˢ (Q2 ×ˢ Q1))), wt x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact hfiber
      · intro x hx hxnot
        simp only [Q5, Q4, Q3, Q2, Q1, Finset.mem_product] at hx
        rcases hx with ⟨hq, ha, hb', hc, hd⟩
        have hxS : x ∈ S5 := by
          apply (hmem x).2
          exact ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp ha).1,
            (Finset.mem_filter.mp hb').1, (Finset.mem_filter.mp hc).1,
            (Finset.mem_filter.mp hd).1⟩
        exact hwt_nonneg x hxS
    refine hstep1.trans (hstep2.trans (le_of_eq ?_))
    have hfac := sum_prod5_factor Q5 Q4 Q3 Q2 Q1 W1 W2 W3 W4 W5
    simp only [wt]
    rw [hfac]
    simp only [Q1, Q2, Q3, Q4, Q5]
    ring
  · rw [if_neg hT]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hxS, hxbmap⟩
    rcases (hmem x).1 hxS with ⟨hq, ha, hb', hc, hd⟩
    simp only [bmap, Prod.mk.injEq] at hxbmap
    rcases hxbmap with ⟨e1, e2, e3, e4, e5⟩
    have hPf_false : ¬ Pf x := by
      intro hPf
      apply hT
      have hP := hPf
      dsimp [Pf] at hP
      have := hPT x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 hP
      simpa only [e1, e2, e3, e4, e5] using this
    simp [hPf_false]

open Classical in
private lemma bin_sum_le_region
    (N : ℕ) (ρ : ℝ) (hρ : 1 < ρ) (hδ : ρ - 1 < 1 / 45) (hρN : ρ ^ N = 15)
    (R : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ))))) (hR : MeasurableSet R) (FA : ℝ)
    (hFA : FA = ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (if z ∈ R then (1 / 2 : ℝ) *
        (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹ else 0)
      ∂MeasureTheory.volume)
    (hcube : ∀ z ∈ R, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3)
    (Tcond GoodCond : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (hTg : ∀ k1 k2 k3 k4 k5, GoodCond k1 k2 k3 k4 k5 → Tcond k1 k2 k3 k4 k5)
    (hbox : ∀ k1 k2 k3 k4 k5, k1 < N → k2 < N → k3 < N → k4 < N → k5 < N →
      GoodCond k1 k2 k3 k4 k5 → ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) → z ∈ R)
    (hbad : ∀ k1 k2 k3 k4 k5, Tcond k1 k2 k3 k4 k5 → ¬ GoodCond k1 k2 k3 k4 k5 →
      ((1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ∧
        (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ≤ 1) ∨
       (1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
           (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ∧
        (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
           (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ≤ 1) ∨
       (2 / (3 * ρ) < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
           (1 / 45 : ℝ) * ρ ^ k4) ∧
        (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
           (1 / 45 : ℝ) * ρ ^ k4) ≤ 2 / 3) ∨
       (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
         ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5)))) :
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tcond k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹))
        else 0)
      ≤ FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
  classical
  let BI : ℕ → ℝ := fun k =>
    ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹))
  have hBI : ∀ k, 0 ≤ BI k := by
    intro k
    have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
    have hpos : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
    have hpow : ρ ^ k ≤ ρ ^ (k + 1) := pow_le_pow_right₀ hρ.le (by omega)
    have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
      apply inv_anti₀ hpos
      have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 45)
      linarith
    dsimp [BI]
    nlinarith [mul_nonneg hlog4 (sub_nonneg.mpr hle)]
  let B5 : Finset (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
    Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
      (Finset.range N ×ˢ Finset.range N)))
  let Tg : Finset (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) :=
    B5.filter (fun s => GoodCond s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
  have hgood_eq : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if GoodCond k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      = ∑ s ∈ Tg, ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
          (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹)) := by
    simp only [Tg, B5, Finset.sum_filter, Finset.sum_product]
  have hgood_le : (∑ s ∈ Tg, ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹))) ≤ FA := by
    have h := box_sum_le_region_integral N ρ hρ hρN Tg
      (by
        intro s hs
        have hsB := (Finset.mem_filter.mp hs).1
        rw [show B5 = Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
          (Finset.range N ×ˢ Finset.range N))) from rfl, mem_prod5_iff] at hsB
        simpa only [Finset.mem_range] using hsB)
      R hR (by
        intro s hs z hz
        have hsB := (Finset.mem_filter.mp hs).1
        rw [show B5 = Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ
          (Finset.range N ×ˢ Finset.range N))) from rfl, mem_prod5_iff] at hsB
        simp only [Finset.mem_range] at hsB
        exact hbox s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
          hsB.1 hsB.2.1 hsB.2.2.1 hsB.2.2.2.1 hsB.2.2.2.2
          (Finset.mem_filter.mp hs).2 z hz)
      hcube
    rw [hFA]
    exact h
  have hbad_le : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if (Tcond k1 k2 k3 k4 k5 ∧ ¬ GoodCond k1 k2 k3 k4 k5) then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    have hpoint : ∀ k1 k2 k3 k4 k5 : ℕ,
        (if (Tcond k1 k2 k3 k4 k5 ∧ ¬ GoodCond k1 k2 k3 k4 k5) then BI k5 else 0)
        ≤ (if ((1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + ((1 / 45 : ℝ) * ρ ^ k2 + 3 * ((1 / 45 : ℝ) * ρ ^ k3)) ≤ 1) ∨
            (1 / ρ < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4 + 3 * ((1 / 45 : ℝ) * ρ ^ k5)) ≤ 1) ∨
            (2 / (3 * ρ) < (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4) ∧
             (1 / 45 : ℝ) * ρ ^ k1 + (((1 / 45 : ℝ) * ρ ^ k2 + (1 / 45 : ℝ) * ρ ^ k3) +
                (1 / 45 : ℝ) * ρ ^ k4) ≤ 2 / 3) ∨
            (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
              ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) then BI k5 else 0) := by
      intro k1 k2 k3 k4 k5
      by_cases h : Tcond k1 k2 k3 k4 k5 ∧ ¬ GoodCond k1 k2 k3 k4 k5
      · rw [if_pos h]
        rw [if_pos (hbad k1 k2 k3 k4 k5 h.1 h.2)]
      · rw [if_neg h]
        split_ifs
        · exact hBI k5
        · exact le_rfl
    have hle := bad_boxI_sum_le N ρ hρ hδ hρN
    refine le_trans ?_ hle
    apply Finset.sum_le_sum; intro k1 hk1
    apply Finset.sum_le_sum; intro k2 hk2
    apply Finset.sum_le_sum; intro k3 hk3
    apply Finset.sum_le_sum; intro k4 hk4
    apply Finset.sum_le_sum; intro k5 hk5
    simpa only [BI] using hpoint k1 k2 k3 k4 k5
  have hsplit : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tcond k1 k2 k3 k4 k5 then BI k5 else 0)
      = (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if GoodCond k1 k2 k3 k4 k5 then BI k5 else 0) +
        (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if (Tcond k1 k2 k3 k4 k5 ∧ ¬ GoodCond k1 k2 k3 k4 k5) then BI k5 else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k1 h1
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k2 h2
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k3 h3
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k4 h4
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro k5 h5
    by_cases hT : Tcond k1 k2 k3 k4 k5
    · by_cases hG : GoodCond k1 k2 k3 k4 k5
      · rw [if_pos hT, if_pos hG, if_neg (fun h => h.2 hG)]; ring
      · rw [if_pos hT, if_neg hG, if_pos ⟨hT, hG⟩]; ring
    · have hGfalse : ¬ GoodCond k1 k2 k3 k4 k5 := fun hG => hT (hTg k1 k2 k3 k4 k5 hG)
      rw [if_neg hT, if_neg hGfalse, if_neg (fun h => hT h.1)]; ring
  calc
    (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
      ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tcond k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      = ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tcond k1 k2 k3 k4 k5 then BI k5 else 0 := by
        simp only [BI]
    _ = (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if GoodCond k1 k2 k3 k4 k5 then BI k5 else 0) +
        (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if (Tcond k1 k2 k3 k4 k5 ∧ ¬ GoodCond k1 k2 k3 k4 k5) then BI k5 else 0) := hsplit
    _ ≤ FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have h1 : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
            ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
              if GoodCond k1 k2 k3 k4 k5 then BI k5 else 0) ≤ FA := by
          rw [show (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
              ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
                if GoodCond k1 k2 k3 k4 k5 then BI k5 else 0)
              = ∑ s ∈ Tg, ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
                (((1 / 45 : ℝ) * ρ ^ s.2.2.2.2)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (s.2.2.2.2 + 1))⁻¹)) by
              simpa only [BI] using hgood_eq]
          exact hgood_le
        linarith [h1, hbad_le]



end HelperInline

private lemma filter_d_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p) = {d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩ <;> omega
  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), le_rfl⟩

private lemma filter_d_lt (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => d < p) = ∅ := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
  rintro ⟨hp | hp | hp | hp, hlt⟩ <;> omega

private lemma filter_c_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => c ≤ p) = {c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩
    · omega
    · omega
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), le_rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

private lemma filter_b_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p) = {b, c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hle⟩
    · omega
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr hp)
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), le_rfl⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

private lemma filter_b_lt (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => b < p) = {c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp | hp | hp | hp, hlt⟩
    · omega
    · omega
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by omega⟩

private lemma filter_a_le (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).filter (fun p => a ≤ p) = {a, b, c, d} := by
  ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hle⟩
    exact hp
  · intro hp
    refine ⟨hp, ?_⟩
    rcases hp with rfl | rfl | rfl | rfl <;> omega

private lemma card_four_card (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℕ).card = 4 := by
  rw [Finset.card_eq_four]
  exact ⟨a, b, c, d, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

private lemma card_three_card (b c d : ℕ) (hbc : b < c) (hcd : c < d) :
    ({b, c, d} : Finset ℕ).card = 3 := by
  rw [Finset.card_eq_three]
  exact ⟨b, c, d, by omega, by omega, by omega, rfl⟩

private lemma card_two_card (c d : ℕ) (hcd : c < d) :
    ({c, d} : Finset ℕ).card = 2 := by
  rw [Finset.card_eq_two]
  exact ⟨c, d, by omega, rfl⟩

private lemma rosserUpper118TwoI_card_four (D : ℝ) (a b c d : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ↔
      (d : ℝ) ^ 3 < D ∧ (b : ℝ) ^ 3 * (c : ℝ) * (d : ℝ) < D := by
  have f1 := filter_d_le a b c d hab hbc hcd
  have f2 := filter_d_lt a b c d hab hbc hcd
  have f3 := filter_c_le a b c d hab hbc hcd
  have f4 := filter_b_le a b c d hab hbc hcd
  have f5 := filter_b_lt a b c d hab hbc hcd
  have f6 := filter_a_le a b c d hab hbc hcd
  have hcard4 := card_four_card a b c d hab hbc hcd
  unfold rosserUpper118TwoI
  constructor
  · intro h
    constructor
    · have hmem : d ∈ ({a, b, c, d} : Finset ℕ) := by simp
      have hcard : (({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p)).card = 1 := by
        rw [f1]; simp
      have hodd : Odd (({a, b, c, d} : Finset ℕ).filter (fun p => d ≤ p)).card := by
        rw [hcard]; exact odd_one
      have hc := h d hmem hodd
      rw [f2] at hc
      simpa using hc
    · have hmem : b ∈ ({a, b, c, d} : Finset ℕ) := by simp
      have hcard : (({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p)).card = 3 := by
        rw [f4, card_three_card b c d hbc hcd]
      have hodd : Odd (({a, b, c, d} : Finset ℕ).filter (fun p => b ≤ p)).card := by
        rw [hcard]; decide
      have hc := h b hmem hodd
      rw [f5] at hc
      have hprod : ((∏ p ∈ ({c, d} : Finset ℕ), p : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := by
        rw [Finset.prod_pair hcd.ne]
        push_cast
        ring
      rw [hprod] at hc
      linarith
  · rintro ⟨hd3, hb3⟩ r hr hodd
    rcases (by simpa using hr : r = a ∨ r = b ∨ r = c ∨ r = d) with h1 | h1 | h1 | h1
    · subst r
      rw [f6, hcard4] at hodd
      exact absurd hodd (by decide)
    · subst r
      rw [f5]
      have hprod : ((∏ p ∈ ({c, d} : Finset ℕ), p : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := by
        rw [Finset.prod_pair hcd.ne]
        push_cast
        ring
      rw [hprod]
      linarith
    · subst r
      rw [f3] at hodd
      rw [card_two_card c d hcd] at hodd
      exact absurd hodd (by decide)
    · subst r
      rw [f2]
      simpa using hd3

private lemma prod_card_four_cast (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp; omega
  have hc : c ∉ ({d} : Finset ℕ) := by simp; omega
  have hT : ({a, b, c, d} : Finset ℕ) = insert a (insert b (insert c {d})) := rfl
  rw [hT]
  push_cast
  rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_insert hc, Finset.prod_singleton]
  ring

private lemma window_sum_le {K : ℝ} (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz' : z' ≤ Real.sqrt D) :
    ∑ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), g p
      ≤ Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w) := by
  set S := PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') with hS
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  have hzlog : 0 < Real.log z' := Real.log_pos (by linarith)
  have hrat : 0 < Real.log z' / Real.log w := div_pos hzlog hwlog
  have h1K : 0 < 1 + K / Real.log w := by positivity
  have hpos : ∀ p ∈ S, 0 < 1 - g p := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have := hg p hp'.1
    linarith
  have hpoint : ∀ p ∈ S, g p ≤ -Real.log (1 - g p) := by
    intro p hp
    have h := Real.log_le_sub_one_of_pos (hpos p hp)
    linarith
  have hprod_pos : 0 < ∏ p ∈ S, (1 - g p) := Finset.prod_pos hpos
  calc ∑ p ∈ S, g p
      ≤ ∑ p ∈ S, (-Real.log (1 - g p)) := Finset.sum_le_sum hpoint
    _ = -∑ p ∈ S, Real.log (1 - g p) := by rw [Finset.sum_neg_distrib]
    _ = -Real.log (∏ p ∈ S, (1 - g p)) := by rw [Real.log_prod (fun p hp => (hpos p hp).ne')]
    _ = Real.log ((∏ p ∈ S, (1 - g p))⁻¹) := by rw [Real.log_inv]
    _ = Real.log (∏ p ∈ S, (1 - g p)⁻¹) := by rw [Finset.prod_inv_distrib]
    _ ≤ Real.log (Real.log z' / Real.log w * (1 + K / Real.log w)) :=
        Real.log_le_log (Finset.prod_pos (fun p hp => inv_pos.mpr (hpos p hp)))
          (hA w z' hw hwz hz')
    _ = Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w) := by
        rw [Real.log_mul hrat.ne' h1K.ne']

private lemma one_sub_g_inv_le_two_mul {K D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {p : ℕ} (hp : p ∈ PP) (hp2 : 2 ≤ p) (hpD : 2 * (p : ℝ) ≤ Real.sqrt D) :
    (1 - g p)⁻¹ ≤ (Real.log (2 * (p : ℝ)) / Real.log p) * (1 + K / Real.log p) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hw : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp2
  have hlt : (p:ℝ) < 2 * (p:ℝ) := by linarith
  have h := hA (p:ℝ) (2*(p:ℝ)) hw hlt hpD
  have hpS : p ∈ PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)) := by
    simp only [Finset.mem_filter]
    exact ⟨hp, le_rfl, hlt⟩
  have hprod_ge : (1 - g p)⁻¹ ≤
      ∏ x ∈ PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)), (1 - g x)⁻¹ := by
    rw [← Finset.mul_prod_erase (PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ)))
      (fun x => (1 - g x)⁻¹) hpS]
    have h1 : 1 ≤ ∏ x ∈ (PP.filter (fun x : ℕ => (p:ℝ) ≤ (x:ℝ) ∧ (x:ℝ) < 2*(p:ℝ))).erase p,
        (1 - g x)⁻¹ := by
      apply Finset.one_le_prod₀
      intro x hx
      have hxS := Finset.mem_of_mem_erase hx
      have hgx := hg x (Finset.mem_filter.mp hxS).1
      have hxpos : 0 < 1 - g x := by linarith
      exact (one_le_inv₀ hxpos).mpr (by linarith)
    calc (1 - g p)⁻¹ = (1 - g p)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by have h := hg p hp; linarith))
  exact hprod_ge.trans h

private lemma g_div_one_sub_g_le {K D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {p : ℕ} (hp : p ∈ PP) (hp2 : 2 ≤ p) (hpD : 2 * (p : ℝ) ≤ Real.sqrt D) :
    g p / (1 - g p) ≤ Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
  have h := one_sub_g_inv_le_two_mul hg hA hp hp2 hpD
  have hg' := hg p hp
  have hpos : 0 < 1 - g p := by linarith
  have hp1 : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have heq : g p / (1 - g p) = (1 - g p)⁻¹ - 1 := by
    field_simp
    ring
  have hlog2p : Real.log (2 * (p:ℝ)) = Real.log 2 + Real.log p :=
    Real.log_mul (by norm_num) (by positivity)
  rw [heq]
  calc (1 - g p)⁻¹ - 1
      ≤ (Real.log (2 * (p:ℝ)) / Real.log p) * (1 + K / Real.log p) - 1 := by linarith
    _ = Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
        rw [hlog2p]
        field_simp [hlogp.ne']
        ring

private lemma x_window_sum_le {K D : ℝ} (hK : 0 < K) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz' : 2 * z' ≤ Real.sqrt D) :
    ∑ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), g p / (1 - g p)
      ≤ (Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w)) *
          (1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2)) := by
  set S := PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') with hS
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith)
  set B : ℝ := (Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2 with hB
  have hxle : ∀ p ∈ S, g p / (1 - g p) ≤ B := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hg' := hg p hp'.1
    have hwle : w ≤ (p : ℝ) := hp'.2.1
    have hp2 : 2 ≤ p := by exact_mod_cast (le_trans hw hwle)
    have hpD : 2 * (p : ℝ) ≤ Real.sqrt D := by linarith [hp'.2.2]
    have hx := g_div_one_sub_g_le hg hA hp'.1 hp2 hpD
    have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlogw_le : Real.log w ≤ Real.log p := Real.log_le_log (by linarith) hwle
    have hx' : Real.log 2 / Real.log p + K / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2
        = (Real.log 2 + K) / Real.log p + (Real.log 2 * K) / (Real.log p) ^ 2 := by
      field_simp [hlogp.ne']
    rw [hx'] at hx
    have h1 : (Real.log 2 + K) / Real.log p ≤ (Real.log 2 + K) / Real.log w :=
      div_le_div_of_nonneg_left (by positivity) hwlog hlogw_le
    have h2 : (Real.log 2 * K) / (Real.log p) ^ 2 ≤ (Real.log 2 * K) / (Real.log w) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    rw [hB]
    linarith
  have hxb : ∀ p ∈ S, g p / (1 - g p) ≤ g p * (1 + B) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hg' := hg p hp'.1
    have hpos : 0 < 1 - g p := by linarith
    have hxg : g p / (1 - g p) = g p + g p * (g p / (1 - g p)) := by
      field_simp; ring
    have h := mul_le_mul_of_nonneg_left (hxle p hp) hg'.1
    nlinarith [hxg, h]
  calc ∑ p ∈ S, g p / (1 - g p)
      ≤ ∑ p ∈ S, g p * (1 + B) := Finset.sum_le_sum hxb
    _ = (1 + B) * ∑ p ∈ S, g p := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        ring
    _ ≤ (1 + B) * (Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w)) := by
        apply mul_le_mul_of_nonneg_left (window_sum_le hK hg hA hw hwz (by linarith)) (by positivity)
    _ = _ := by rw [hB]; ring


private lemma inv_V_rpow_window_le {K D t : ℝ} (hK : 0 < K) (hD : 1 < D) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (ht0 : 0 < t) (ht2 : 2 ≤ D ^ t) (ht : t < 1 / 2) :
    (∏ p ∈ PP.filter (fun p : ℕ => D ^ t ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D), (1 - g p))⁻¹
      ≤ (1 / (2 * t)) * (1 + K / (t * Real.log D)) := by
  have hD0 : (0:ℝ) < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hD
  have hlogDt : Real.log (D ^ t) = t * Real.log D := Real.log_rpow hD0 t
  have hlt : D ^ t < Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_lt_rpow_left_iff hD).mpr (by linarith)
  have h := hA (D ^ t) (Real.sqrt D) ht2 hlt le_rfl
  have hsqrt : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hD0.le
  rw [hlogDt, hsqrt] at h
  rw [← Finset.prod_inv_distrib]
  refine h.trans (le_of_eq ?_)
  have htpos : 0 < t * Real.log D := by positivity
  field_simp [htpos.ne', ht0.ne']


open MeasureTheory

private lemma card_four_sorted (T : Finset ℕ) (hT : T.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ T = {a, b, c, d} := by
  let e := T.orderEmbOfFin hT
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have h23 : (2 : Fin 4) < 3 := by decide
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono h01, e.strictMono h12, e.strictMono h23, ?_⟩
  ext x
  constructor
  · intro hx
    have hxr : x ∈ Set.range e := by
      change x ∈ Set.range (T.orderEmbOfFin hT)
      rw [T.range_orderEmbOfFin hT]
      exact hx
    obtain ⟨i, rfl⟩ := hxr
    fin_cases i <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact T.orderEmbOfFin_mem hT _
private lemma prod_card_four_weights (g : ℕ → ℝ) (a b c d : ℕ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) = g a * g b * g c * g d := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by simp; omega
  have hb : b ∉ ({c, d} : Finset ℕ) := by simp; omega
  have hc : c ∉ ({d} : Finset ℕ) := by simp [hcd.ne]
  rw [Finset.prod_insert ha, Finset.prod_insert hb, Finset.prod_insert hc,
    Finset.prod_singleton]
  ring
private lemma sorted_four_set_inj {a b c d a' b' c' d' : ℕ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d')
    (hset : ({a, b, c, d} : Finset ℕ) = {a', b', c', d'}) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have ha1 : a ∈ ({a', b', c', d'} : Finset ℕ) := by rw [← hset]; simp
  have ha2 : a' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
  have ha : a = a' := by
    omega
  subst a'
  have hb1 : b ∈ ({a, b', c', d'} : Finset ℕ) := by rw [← hset]; simp
  have hb2 : b' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hb1 hb2
  have hb : b = b' := by
    omega
  subst b'
  have hc1 : c ∈ ({a, b, c', d'} : Finset ℕ) := by rw [← hset]; simp
  have hc2 : c' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc1 hc2
  have hc : c = c' := by
    omega
  subst c'
  have hd1 : d ∈ ({a, b, c, d'} : Finset ℕ) := by rw [← hset]; simp
  have hd2 : d' ∈ ({a, b, c, d} : Finset ℕ) := by rw [hset]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd1 hd2
  have hd : d = d' := by
    omega
  subst d'
  exact ⟨rfl, rfl, rfl, rfl⟩
open Classical in
private lemma card_four_chain_sum (D : ℝ) (q : ℕ) (PP : Finset ℕ) (g : ℕ → ℝ)
    (Q : Finset ℕ → Prop) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
        ∏ p ∈ T, g p =
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
          ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0 := by
  classical
  let Qbox := (PP.filter (fun p => q < p)) ×ˢ (PP ×ˢ (PP ×ˢ PP))
  have hbij :
      (∑ x ∈ Qbox.filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
          rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
            (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2}),
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p) =
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
        ∏ p ∈ T, g p := by
    apply Finset.sum_bij
      (fun x _ => ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ))
    · intro x hx
      have hxQ := (Finset.mem_filter.mp hx).1
      have hxR := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_product.mp hxQ with ⟨ha, hrest⟩
      rcases Finset.mem_product.mp hrest with ⟨hb, hrest⟩
      rcases Finset.mem_product.mp hrest with ⟨hc, hd⟩
      rcases hxR with ⟨hab, hbc, hcd, hross, hle, hQ⟩
      have hbS : x.2.1 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hb, lt_trans (Finset.mem_filter.mp ha).2 hab⟩
      have hcS : x.2.2.1 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hc, lt_trans (lt_trans (Finset.mem_filter.mp ha).2 hab) hbc⟩
      have hdS : x.2.2.2 ∈ PP.filter (fun p => q < p) := Finset.mem_filter.mpr
        ⟨hd, lt_trans (lt_trans (lt_trans (Finset.mem_filter.mp ha).2 hab) hbc) hcd⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr ?_, ⟨hross, ?_, hle⟩, ?_, card_four_card _ _ _ _ hab hbc hcd, hQ⟩
      · intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ha
        · exact hbS
        · exact hcS
        · exact hdS
      · rw [card_four_card _ _ _ _ hab hbc hcd]
        decide
      · simp
    · intro x hx y hy heq
      rcases x with ⟨a, b, c, d⟩
      rcases y with ⟨a', b', c', d'⟩
      have hxR := (Finset.mem_filter.mp hx).2
      have hyR := (Finset.mem_filter.mp hy).2
      rcases hxR with ⟨hab, hbc, hcd, _, _, _⟩
      rcases hyR with ⟨hab', hbc', hcd', _, _, _⟩
      have h := sorted_four_set_inj hab hbc hcd hab' hbc' hcd' heq
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hsub, hconds⟩
      have hsub' := Finset.mem_powerset.mp hsub
      have hross := hconds.1.1
      have hle := hconds.1.2.2
      have hQ := hconds.2.2.2
      have hcard4 := hconds.2.2.1
      obtain ⟨a, b, c, d, hab, hbc, hcd, rfl⟩ := card_four_sorted T hcard4
      have ha : a ∈ PP.filter (fun p => q < p) := hsub' (by simp)
      have hb : b ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      have hc : c ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      have hd : d ∈ PP := (Finset.mem_filter.mp (hsub' (by simp))).1
      refine ⟨(a, b, c, d), Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · apply Finset.mem_product.mpr
        refine ⟨ha, Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨hc, hd⟩⟩⟩
      · exact ⟨hab, hbc, hcd, hross, hle, hQ⟩
    · intro x hx
      rfl
  change _ = ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP, _
  calc
    _ = ∑ x ∈ Qbox.filter (fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
        rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
          (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2}),
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p := hbij.symm
    _ = ∑ x ∈ Qbox, if x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
        rosserUpper118TwoI D ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), p : ℕ) : ℝ) *
          (q : ℝ) ^ 3 ∧ Q {x.1, x.2.1, x.2.2.1, x.2.2.2} then
        ∏ p ∈ ({x.1, x.2.1, x.2.2.1, x.2.2.2} : Finset ℕ), g p else 0 := by
      rw [Finset.sum_filter]
    _ = _ := by simp only [Qbox, Finset.sum_product]
open Classical in
private lemma chain_sum_le_normalized (D : ℝ) (PP : Finset ℕ)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (g : ℕ → ℝ) (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (Q : Finset ℕ → Prop) :
    let x : ℕ → ℝ := fun p => g p / (1 - g p)
    let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
    ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
          ∏ p ∈ T, g p ≤
      (∏ p ∈ PP, (1 - g p)) *
        ∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
              x a * x b * x c * x d else 0 := by
  dsimp only
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let V : ℝ := ∏ p ∈ PP, (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  change _ ≤ V * ∑ q ∈ PP, x q * (W q)⁻¹ *
    ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP, _
  have hx : ∀ p ∈ PP, 0 ≤ x p ∧ g p ≤ x p := by
    intro p hp
    have hgp := hg p hp
    have hpos : 0 < 1 - g p := by linarith
    have hx0 : 0 ≤ x p := div_nonneg hgp.1 hpos.le
    have hid : x p = g p + g p * x p := by dsimp [x]; field_simp; ring
    refine ⟨hx0, ?_⟩
    nlinarith [mul_nonneg hgp.1 hx0]
  have hWpos : ∀ q : ℕ, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := (hg p (Finset.mem_filter.mp hp).1).2
      linarith)
  have hsplit : ∀ q : ℕ, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * W q = V := by
    intro q
    have h := Finset.prod_filter_mul_prod_filter_not PP (fun p => p < q) (fun p => 1 - g p)
    simpa only [W, V, not_lt] using h
  have hrewrite :
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Q T),
          ∏ p ∈ T, g p) =
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
              D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
            ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [card_four_chain_sum D q PP g Q]
  rw [hrewrite]
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  let G := ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
    if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
      ∏ p ∈ ({a, b, c, d} : Finset ℕ), g p else 0
  let X := ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
    if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
        D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧ Q {a, b, c, d} then
      x a * x b * x c * x d else 0
  have hsub : ∀ {a b c d : ℕ}, a ∈ PP.filter (fun p => q < p) → b ∈ PP → c ∈ PP → d ∈ PP →
      ({a, b, c, d} : Finset ℕ) ⊆ PP := by
    intro a b c d ha hb hc hd p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (Finset.mem_filter.mp ha).1
    · exact hb
    · exact hc
    · exact hd
  have hterm : ∀ {a b c d : ℕ}, a < b → b < c → c < d →
      a ∈ PP.filter (fun p => q < p) → b ∈ PP → c ∈ PP → d ∈ PP →
      0 ≤ (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) ∧
        (∏ p ∈ ({a, b, c, d} : Finset ℕ), g p) ≤ x a * x b * x c * x d ∧
        0 ≤ x a * x b * x c * x d := by
    intro a b c d hab hbc hcd ha hb hc hd
    have hT := hsub ha hb hc hd
    have hx4 : x a * x b * x c * x d = (∏ p ∈ ({a, b, c, d} : Finset ℕ), x p) :=
      (prod_card_four_weights x a b c d hab hbc hcd).symm
    refine ⟨Finset.prod_nonneg (fun p hp => (hg p (hT hp)).1), ?_, ?_⟩
    · rw [hx4]
      apply Finset.prod_le_prod₀
      · intro p hp
        exact (hg p (hT hp)).1
      · intro p hp
        exact (hx p (hT hp)).2
    · rw [hx4]
      exact Finset.prod_nonneg (fun p hp => (hx p (hT hp)).1)
  have hGX : G ≤ X ∧ 0 ≤ G ∧ 0 ≤ X := by
    have hle : G ≤ X := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      apply Finset.sum_le_sum
      intro c hc
      apply Finset.sum_le_sum
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).2.1
      · exact le_rfl
    have hG : 0 ≤ G := by
      apply Finset.sum_nonneg
      intro a ha
      apply Finset.sum_nonneg
      intro b hb
      apply Finset.sum_nonneg
      intro c hc
      apply Finset.sum_nonneg
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).1
      · exact le_rfl
    have hX : 0 ≤ X := by
      apply Finset.sum_nonneg
      intro a ha
      apply Finset.sum_nonneg
      intro b hb
      apply Finset.sum_nonneg
      intro c hc
      apply Finset.sum_nonneg
      intro d hd
      split_ifs with h
      · exact (hterm h.1 h.2.1 h.2.2.1 ha hb hc hd).2.2
      · exact le_rfl
    exact ⟨hle, hG, hX⟩
  have hVq0 : 0 ≤ ∏ p ∈ PP.filter (fun p => p < q), (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := (hg p (Finset.mem_filter.mp hp).1).2; linarith)
  calc
    _ ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q * G := by
      have h1 : (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q ≤
          (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q :=
        mul_le_mul_of_nonneg_left (hx q hq).2 hVq0
      exact mul_le_mul h1 le_rfl hGX.2.1 (mul_nonneg hVq0 (hx q hq).1)
    _ ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * x q * X :=
      mul_le_mul_of_nonneg_left hGX.1 (mul_nonneg hVq0 (hx q hq).1)
    _ = V * (x q * (W q)⁻¹ * X) := by
      rw [← hsplit q]
      field_simp [(hWpos q).ne']
private lemma inv_window_log_div_le {K D : ℝ} (hK : 0 < K) (hD : 1 < D)
    {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {q : ℕ} (hq : q ∈ PP) :
    (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p))⁻¹ ≤
      (1 / (2 * (Real.log q / Real.log D))) *
        (1 + K / ((Real.log q / Real.log D) * Real.log D)) := by
  have hpq := hPP q hq
  have hq2 : 2 ≤ q := hpq.1.two_le
  have hq0 : (0 : ℝ) < q := by positivity
  have hD0 : (0 : ℝ) < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set t : ℝ := Real.log q / Real.log D with htdef
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hDt : D ^ t = (q : ℝ) := by
    rw [htdef, Real.rpow_def_of_pos hD0]
    have hc : Real.log D * (Real.log q / Real.log D) = Real.log q := by field_simp
    rw [hc, Real.exp_log hq0]
  have ht2 : 2 ≤ D ^ t := by
    rw [hDt]
    exact_mod_cast hq2
  have ht : t < 1 / 2 := by
    have hlt : Real.log q < Real.log (Real.sqrt D) := Real.log_lt_log hq0 hpq.2
    rw [Real.log_sqrt hD0.le] at hlt
    have hdiv := (div_lt_div_of_pos_right hlt hlogD)
    calc t = Real.log q / Real.log D := htdef
      _ < (Real.log D / 2) / Real.log D := hdiv
      _ = 1 / 2 := by field_simp
  have h := inv_V_rpow_window_le hK hD hg hA ht0 ht2 ht
  have hfilter : PP.filter (fun p : ℕ => D ^ t ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) =
      PP.filter (fun p => q ≤ p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      refine ⟨hp, ?_⟩
      rw [hDt] at hlo
      exact_mod_cast hlo
    · rintro ⟨hp, hqp⟩
      refine ⟨hp, ?_, (hPP p hp).2⟩
      rw [hDt]
      exact_mod_cast hqp
  rw [hfilter] at h
  exact h
section ApproxBin
private lemma two_mul_rpow_third_le_sqrt {D : ℝ} (hD : 64 ≤ D) :
    2 * D ^ (1 / 3 : ℝ) ≤ Real.sqrt D := by
  have hD0 : 0 < D := by linarith
  have h4 : (4 : ℝ) ≤ D ^ (1 / 3 : ℝ) := by
    have h64 : ((64 : ℝ)) ^ (1 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hD (by norm_num)
    have heq : ((64 : ℝ)) ^ (1 / 3 : ℝ) = 4 := by
      have h1 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hpow : (D ^ (1 / 3 : ℝ)) ^ 2 = D ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h16 : (16 : ℝ) ≤ (D ^ (1 / 3 : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 2
    norm_num at this ⊢
    linarith
  have hcube : (D ^ (1 / 3 : ℝ)) ^ 3 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hsq : (2 * D ^ (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD0.le, mul_pow]
    have hx0 : 0 ≤ D ^ (1 / 3 : ℝ) := Real.rpow_nonneg hD0.le _
    have hx2 : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := by
      nlinarith [h4, sq_nonneg (D ^ (1 / 3 : ℝ))]
    have : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ D := by
      calc 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := hx2
        _ = (D ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = D := hcube
    norm_num
    linarith
  nlinarith [hsq, hD0, Real.sqrt_nonneg D, Real.rpow_nonneg hD0.le (1/3:ℝ)]
private lemma bin_mass_le {K D ρ ηb : ℝ} (hK : 0 < K) (hD : (2:ℝ) ^ 45 ≤ D) (hρ : 1 < ρ)
    (hηb : 0 < ηb) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (k : ℕ) (hb : (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ 1 / 3)
    (hsmall : (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ) :
    ∑ p ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / Real.log D ∧
        Real.log p / Real.log D < (1 / 45 : ℝ) * ρ ^ (k + 1)),
      g p / (1 - g p) ≤ (1 + ηb) * Real.log ρ := by
  have hD0 : 0 < D := by positivity
  have hD1 : 1 < D := by
    have : (2:ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hD64 : (64:ℝ) ≤ D := by
    have : (2:ℝ)^45 ≥ 64 := by norm_num
    linarith
  have hL : 0 < Real.log D := Real.log_pos hD1
  set a : ℝ := (1 / 45) * ρ ^ k with hadef
  set b : ℝ := (1 / 45) * ρ ^ (k + 1) with hbdef
  have hρpos : 0 < ρ := by linarith
  have hρk : 0 < ρ ^ k := pow_pos hρpos k
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hab : a < b := by
    rw [hadef, hbdef, pow_succ]
    have h1 : (1/45:ℝ) * ρ ^ k > 0 := by positivity
    nlinarith [hρk, hρpos]
  have ha_ge : (1 : ℝ) / 45 ≤ a := by
    rw [hadef]
    have h1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρ.le
    nlinarith [h1]
  set w : ℝ := D ^ a with hwdef
  set z' : ℝ := D ^ b with hzdef
  have hwpos : 0 < w := Real.rpow_pos_of_pos hD0 a
  have hzpos : 0 < z' := Real.rpow_pos_of_pos hD0 b
  have hlogw : Real.log w = a * Real.log D := Real.log_rpow hD0 a
  have hlogz : Real.log z' = b * Real.log D := Real.log_rpow hD0 b
  have hw2 : 2 ≤ w := by
    rw [hwdef]
    have h1 : D ^ ((1 : ℝ) / 45) ≤ D ^ a :=
      Real.rpow_le_rpow_of_exponent_le hD1.le ha_ge
    have h2 : (2 : ℝ) ≤ D ^ ((1 : ℝ) / 45) := by
      have hbase : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) ≤ D ^ ((1:ℝ)/45) :=
        Real.rpow_le_rpow (by positivity) hD (by norm_num)
      have heq : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) = 2 := by
        rw [← Real.rpow_natCast (2:ℝ) 45, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      linarith
    linarith
  have hwlt : w < z' := by
    rw [hwdef, hzdef]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1 hab
  have hzle : 2 * z' ≤ Real.sqrt D := by
    have hb13 : b ≤ 1 / 3 := by rw [hbdef]; exact hb
    have h1 : z' ≤ D ^ (1 / 3 : ℝ) := by
      rw [hzdef]
      exact Real.rpow_le_rpow_of_exponent_le hD1.le hb13
    have h2 := two_mul_rpow_third_le_sqrt hD64
    linarith
  have hfilter : PP.filter (fun p : ℕ => a ≤ Real.log p / Real.log D ∧
      Real.log p / Real.log D < b) =
      PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw]
        have := (le_div_iff₀ hL).mp hlo
        linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz]
        have := (div_lt_iff₀ hL).mp hhi
        linarith
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw] at hlo
        rw [le_div_iff₀ hL]; linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz] at hhi
        rw [div_lt_iff₀ hL]; linarith
  rw [hfilter]
  have hratio : Real.log z' / Real.log w = ρ := by
    rw [hlogw, hlogz]
    have h1 : a = (1 / 45) * ρ ^ k := hadef
    have h2 : b = (1 / 45) * ρ ^ (k + 1) := hbdef
    rw [h1, h2]
    field_simp [hL.ne', hρk.ne']
    ring
  have h := x_window_sum_le hK hg hA hw2 hwlt hzle
  have hlogratio : Real.log (Real.log z' / Real.log w) = Real.log ρ := by rw [hratio]
  rw [hlogratio] at h
  have hlogw_ge : Real.log D / 45 ≤ Real.log w := by
    rw [hlogw]
    have : (1 / 45 : ℝ) ≤ a := ha_ge
    nlinarith
  have hBw : (Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2 ≤
      (Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 := by
    have h1 : (Real.log 2 + K) / Real.log w ≤ (Real.log 2 + K) / (Real.log D / 45) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogw_ge
    have hsq : (Real.log D / 45) ^ 2 ≤ (Real.log w) ^ 2 := by nlinarith
    have h2 : (Real.log 2 * K) / (Real.log w) ^ 2 ≤
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    linarith
  have hE : Real.log (1 + K / Real.log w) ≤ Real.log (1 + K / (Real.log D / 45)) := by
    apply Real.log_le_log
    · have : 0 < K / Real.log w := by
        have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
        positivity
      linarith
    · have h := div_le_div_of_nonneg_left hK.le (by positivity : 0 < Real.log D / 45) hlogw_ge
      linarith
  have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
  have hBw0 : 0 ≤ 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) := by
    positivity
  have hsum : (Real.log ρ + Real.log (1 + K / Real.log w)) *
      (1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2)) ≤
      (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) := by
    have hlogρ0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ.le
    have hlogE0 : 0 ≤ Real.log (1 + K / Real.log w) := by
      apply Real.log_nonneg
      have : 0 < K / Real.log w := by positivity
      linarith
    have hsum1 : Real.log ρ + Real.log (1 + K / Real.log w) ≤
        Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by linarith
    have hsum1_0 : 0 ≤ Real.log ρ + Real.log (1 + K / Real.log w) := by linarith
    have hB2 : 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) ≤
        1 + ((Real.log 2 + K) / (Real.log D / 45) +
          (Real.log 2 * K) / (Real.log D / 45) ^ 2) := by linarith
    have hsum2_0 : 0 ≤ Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by
      have h2 : 0 ≤ Real.log (1 + K / (Real.log D / 45)) := by
        apply Real.log_nonneg
        have : 0 < K / (Real.log D / 45) := by positivity
        linarith
      linarith
    exact mul_le_mul hsum1 hB2 hBw0 hsum2_0
  have hsmall' : (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) ≤ (1 + ηb) * Real.log ρ := by
    simpa [mul_comm] using hsmall
  exact h.trans (hsum.trans hsmall')
end ApproxBin
private lemma bin_mass_eventually {K ρ ηb : ℝ} (hK : 0 < K) (hρ : 1 < ρ) (hηb : 0 < ηb) :
    ∃ D0 : ℝ, (2 : ℝ) ^ 45 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      (1 + ((Real.log 2 + K) / (Real.log D / 45) + (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  set η : ℝ := min ηb 1 with hηdef
  have hη0 : 0 < η := lt_min hηb one_pos
  have hηb_le : η ≤ ηb := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  set s0 : ℝ := 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
    180 * K / (η * Real.log ρ) + 1 with hs0def
  have hs0pos : 0 < s0 := by rw [hs0def]; positivity
  refine ⟨max ((2 : ℝ) ^ 45) (Real.exp s0), le_max_left _ _, ?_⟩
  intro D hD
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_left _ _) hD
  have hD1 : 1 < D := by
    have h2 : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDs : s0 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos s0) (le_trans (le_max_right _ _) hD)
    rwa [Real.log_exp] at this
  set s : ℝ := Real.log D with hsdef
  have hDs' : 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
      180 * K / (η * Real.log ρ) + 1 ≤ s := by rwa [hs0def] at hDs
  have hp1 : 0 ≤ 180 * (Real.log 2 + K) / η := by positivity
  have hp2 : 0 ≤ 16200 * Real.log 2 * K / η := by positivity
  have hp3 : 0 ≤ 180 * K / (η * Real.log ρ) := by positivity
  have hs1 : 1 ≤ s := by linarith [hDs', hp1, hp2, hp3]
  have hs0 : 0 < s := by linarith [hDs', hp1, hp2, hp3]
  have hspos : 0 < s / 45 := by positivity
  have hB1 : (Real.log 2 + K) / (s / 45) ≤ η / 4 := by
    rw [div_le_iff₀ hspos]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp2, hp3] : 180 * (Real.log 2 + K) / η ≤ s)
    nlinarith [h]
  have hB2 : (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < (s / 45) ^ 2)]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp1, hp3] : 16200 * Real.log 2 * K / η ≤ s)
    have hsq : (s / 45) ^ 2 = s * s / 2025 := by ring
    rw [hsq]
    have hss : s ≤ s * s := by nlinarith [hs1]
    have hmul : η * s ≤ η * (s * s) := mul_le_mul_of_nonneg_left hss hη0.le
    nlinarith [h, hmul]
  have hBle : (Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 2 := by
    linarith
  have hE : Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
    have hle1 : Real.log (1 + K / (s / 45)) ≤ K / (s / 45) := by
      have hpos : 0 < 1 + K / (s / 45) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hk : K / (s / 45) ≤ η * Real.log ρ / 4 := by
      rw [div_le_iff₀ hspos]
      have h := (div_le_iff₀ (by positivity : 0 < η * Real.log ρ)).mp
        (by linarith [hDs', hp1, hp2] : 180 * K / (η * Real.log ρ) ≤ s)
      nlinarith [h, hη0, hlogρ]
    linarith
  have hE0 : 0 ≤ Real.log (1 + K / (s / 45)) := by
    apply Real.log_nonneg
    have : 0 < K / (s / 45) := by positivity
    linarith
  have hprod : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
      (Real.log ρ + Real.log (1 + K / (s / 45))) ≤ (1 + ηb) * Real.log ρ := by
    have hBe : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
        Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
      have h1 := mul_le_mul hBle hE hE0 (by positivity : 0 ≤ η / 2)
      nlinarith [h1, hη0, hη1, hlogρ]
    have hBρ : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        ≤ η * Real.log ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hBle hlogρ.le; linarith
    have hstep : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (s / 45))) =
        Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
          + Real.log (1 + K / (s / 45))
          + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
              Real.log (1 + K / (s / 45)) := by ring
    rw [hstep]
    have hsum : Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        + Real.log (1 + K / (s / 45))
        + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log (1 + K / (s / 45))
        ≤ (1 + η) * Real.log ρ := by linarith
    have hle : (1 + η) * Real.log ρ ≤ (1 + ηb) * Real.log ρ := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 1 + ηb) hlogρ.le
      linarith
    linarith
  simpa [hsdef] using hprod

end ApproxPrelude




private lemma grid_scale_le {η0 ηb δ K L : ℝ}
    (hη0pos : 0 < η0) (hη0le : η0 ≤ 1 / 2) (hηbpos : 0 < ηb)
    (hηb2 : ηb ≤ η0 / 100) (hδ3 : δ ≤ η0 / 40) (hδ0 : 0 ≤ δ)
    (hKpos : 0 < K) (hLpos : 0 < L) (h45 : 45 * K / L ≤ ηb) :
    (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ) ≤ 1 + η0 := by
  have hb0 : 0 ≤ ηb := le_of_lt hηbpos
  have hb1 : ηb ≤ 1 := by linarith
  have h2 : ηb ^ 2 ≤ ηb := by nlinarith
  have h3 : ηb ^ 3 ≤ ηb := by
    calc ηb ^ 3 = ηb ^ 2 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h2 hb1 hb0 hb0
      _ = ηb := by ring
  have h4 : ηb ^ 4 ≤ ηb := by
    calc ηb ^ 4 = ηb ^ 3 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h3 hb1 hb0 hb0
      _ = ηb := by ring
  have h5 : ηb ^ 5 ≤ ηb := by
    calc ηb ^ 5 = ηb ^ 4 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h4 hb1 hb0 hb0
      _ = ηb := by ring
  have hpow5 : (1 + ηb) ^ 5 ≤ 1 + 31 * ηb := by
    have e : (1 + ηb) ^ 5 = 1 + 5 * ηb + 10 * ηb ^ 2 + 10 * ηb ^ 3 +
        5 * ηb ^ 4 + ηb ^ 5 := by ring
    nlinarith [e, h2, h3, h4, h5, hb0]
  have hx_le : 45 * K / L ≤ η0 / 100 := by linarith
  have hprod_le : (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) ≤
      (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := by
    gcongr <;> linarith
  have hfinal : (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) ≤ 1 + η0 := by
    nlinarith [hη0pos, hη0le, sq_nonneg η0, pow_nonneg (le_of_lt hη0pos) 3]
  calc (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ)
      ≤ (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) := by gcongr
    _ ≤ (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := hprod_le
    _ ≤ 1 + η0 := hfinal

private lemma valid118_t_bounds (D : ℝ) (hD : 1 < D) {PP : Finset ℕ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    {q a b c d : ℕ} (hq : q ∈ PP) (ha : a ∈ PP) (hb : b ∈ PP)
    (hc : c ∈ PP) (hd : d ∈ PP)
    (hqa : q < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hross : rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ))
    (hle : D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3) :
    let L := Real.log D;
    (1 / 45 : ℝ) ≤ Real.log q / L ∧ Real.log q / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log a / L ∧ Real.log a / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log b / L ∧ Real.log b / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log c / L ∧ Real.log c / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log d / L ∧ Real.log d / L < 1 / 3 := by
  intro L
  have hL : 0 < L := Real.log_pos hD
  have hq0N : 0 < q := by
    have := (hPP q hq).1.two_le; omega
  have ha0N : 0 < a := by have := (hPP a ha).1.two_le; omega
  have hb0N : 0 < b := by have := (hPP b hb).1.two_le; omega
  have hc0N : 0 < c := by have := (hPP c hc).1.two_le; omega
  have hd0N : 0 < d := by have := (hPP d hd).1.two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0N
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha0N
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb0N
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc0N
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0N
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP q hq).1.two_le
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP a ha).1.two_le
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP b hb).1.two_le
  have hc1 : 1 < c := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP c hc).1.two_le
  have hd1 : 1 < d := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP d hd).1.two_le
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq1)
  have hloga : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha1)
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb1)
  have hlogc : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc1)
  have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd1)
  have hlt_qa : Real.log q < Real.log a := Real.log_lt_log hq0 (by exact_mod_cast hqa)
  have hlt_ab : Real.log a < Real.log b := Real.log_lt_log ha0 (by exact_mod_cast hab)
  have hlt_bc : Real.log b < Real.log c := Real.log_lt_log hb0 (by exact_mod_cast hbc)
  have hlt_cd : Real.log c < Real.log d := Real.log_lt_log hc0 (by exact_mod_cast hcd)
  have hR := (rosserUpper118TwoI_card_four D a b c d hab hbc hcd).mp hross
  have hd3 : (d : ℝ) ^ 3 < D := hR.1
  have hb3 : (b : ℝ) ^ 3 * (c : ℝ) * (d : ℝ) < D := hR.2
  have hlogd3 : 3 * Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (d : ℝ)^3) hd3
    rw [Real.log_pow] at h
    simpa [L, Nat.cast_ofNat] using h
  have hlogb3 : 3 * Real.log b + Real.log c + Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (b : ℝ)^3 * (c : ℝ) * (d : ℝ)) hb3
    have e : Real.log ((b : ℝ)^3 * (c : ℝ) * (d : ℝ)) =
        3 * Real.log b + Real.log c + Real.log d := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  rw [prod_card_four_cast a b c d hab hbc hcd] at hle
  have hlogs : L ≤ Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < D) hle
    have e : Real.log ((a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (q : ℝ)^3) =
        Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  set t1 : ℝ := Real.log d / L with ht1
  set t2 : ℝ := Real.log c / L with ht2
  set t3 : ℝ := Real.log b / L with ht3
  set t4 : ℝ := Real.log a / L with ht4
  set t5 : ℝ := Real.log q / L with ht5
  have ht5pos : 0 < t5 := by rw [ht5]; positivity
  have ht54 : t5 < t4 := by
    rw [ht5, ht4]; exact div_lt_div_of_pos_right hlt_qa hL
  have ht43 : t4 < t3 := by
    rw [ht4, ht3]; exact div_lt_div_of_pos_right hlt_ab hL
  have ht32 : t3 < t2 := by
    rw [ht3, ht2]; exact div_lt_div_of_pos_right hlt_bc hL
  have ht21 : t2 < t1 := by
    rw [ht2, ht1]; exact div_lt_div_of_pos_right hlt_cd hL
  have ht13 : 3 * t1 < 1 := by
    rw [ht1, mul_div_assoc', div_lt_one hL]; exact hlogd3
  have ht12 : t1 < 1 / 2 := by linarith
  have ht123 : t1 + t2 + 3 * t3 < 1 := by
    rw [ht1, ht2, ht3]
    have e : Real.log d / L + Real.log c / L + 3 * (Real.log b / L) =
        (3 * Real.log b + Real.log c + Real.log d) / L := by ring
    rw [e, div_lt_one hL]; exact hlogb3
  have htlower : 1 ≤ t1 + t2 + t3 + t4 + 3 * t5 := by
    rw [ht1, ht2, ht3, ht4, ht5]
    have e : Real.log d / L + Real.log c / L + Real.log b / L + Real.log a / L +
        3 * (Real.log q / L) =
        (Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q) / L := by ring
    rw [e, le_div_iff₀ hL]; simpa using hlogs
  have hcube := leaf118_region_mem_cube_weak
    ⟨ht5pos, ht54, ht43, ht32, ht21, ht12, ht13, ht123, htlower⟩
  rcases hcube with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h5a
  · exact h5b
  · exact h4a
  · exact h4b
  · exact h3a
  · exact h3b
  · exact h2a
  · exact h2b
  · exact h1a
  · exact h1b




set_option maxHeartbeats 2000000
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
  dsimp only
  set FA : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          t1 + t2 + t3 + t4 < 2 / 3 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFAdef
  let Cgrid : ℝ := 40000 * (Real.log 15) ^ 3 + 1
  have hCgrid_pos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  let η0 : ℝ := min (1 / 2) (ε / (256 * (|FA| + 1)))
  have hη0pos : 0 < η0 := by
    apply lt_min; norm_num; positivity
  have hη0le : η0 ≤ 1 / 2 := min_le_left _ _
  have hη0eq : η0 ≤ ε / (256 * (|FA| + 1)) := min_le_right _ _
  have hη0FA : η0 * |FA| ≤ ε / 256 := by
    have hden : 0 < |FA| + 1 := by positivity
    have h1 : η0 * |FA| ≤ (ε / (256 * (|FA| + 1))) * |FA| :=
      mul_le_mul_of_nonneg_right hη0eq (abs_nonneg FA)
    have h2 : (ε / (256 * (|FA| + 1))) * |FA| ≤ ε / 256 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg FA, hε]
    linarith
  let δ : ℝ := min (1 / 2) (min (1 / 90) (min (η0 / 40) (ε / (256 * (Cgrid + 1)))))
  have hδpos : 0 < δ := by
    apply lt_min; norm_num
    apply lt_min; norm_num
    apply lt_min <;> positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ90 : δ ≤ 1 / 90 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδη : δ ≤ η0 / 40 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδε : δ ≤ ε / (256 * (Cgrid + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 / 2 := hδhalf
  have hCgridδ : Cgrid * δ ≤ ε / 256 := by
    have h1 : Cgrid * δ ≤ Cgrid * (ε / (256 * (Cgrid + 1))) :=
      mul_le_mul_of_nonneg_left hδε hCgrid_pos.le
    have h2 : Cgrid * (ε / (256 * (Cgrid + 1))) ≤ ε / 256 := by
      have hdiv : Cgrid / (Cgrid + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have heq : Cgrid * (ε / (256 * (Cgrid + 1))) =
          (Cgrid / (Cgrid + 1)) * (ε / 256) := by field_simp
      rw [heq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ ε / 256)
    linarith
  obtain ⟨N, ρ, hN1, hρgt, hρle, hρN, hlogρ, hNge, hNub⟩ :=
    exists_geometric_grid δ hδpos hδhalf
  have hρpos : 0 < ρ := by linarith
  have hδρlt : ρ - 1 < 1 / 45 := by linarith
  let ηb : ℝ := min (1 / 2) (η0 / 100)
  have hηbpos : 0 < ηb := by apply lt_min; norm_num; positivity
  have hηble1 : ηb ≤ 1 / 2 := min_le_left _ _
  have hηb2 : ηb ≤ η0 / 100 := min_le_right _ _
  obtain ⟨Dbin, hDbin45, hDbin⟩ := bin_mass_eventually (K := K) (ρ := ρ) (ηb := ηb) hK hρgt hηbpos
  let D0 : ℝ := max (max Dbin ((2 : ℝ) ^ 45))
    (Real.exp (max 1 (45 * K / ηb + 1)))
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hDbin_le : Dbin ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have hDexp : Real.exp (max 1 (45 * K / ηb + 1)) ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  let L : ℝ := Real.log D
  have hLpos : 0 < L := Real.log_pos hD1
  have hLge : max 1 (45 * K / ηb + 1) ≤ L := by
    dsimp [L]
    have hmaxeq : max 1 (45 * K / ηb + 1) =
        Real.log (Real.exp (max 1 (45 * K / ηb + 1))) := by rw [Real.log_exp]
    rw [hmaxeq]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
  have h45K : 45 * K / L ≤ ηb := by
    have hle : 45 * K / ηb ≤ L := by
      have h := le_max_right (1 : ℝ) (45 * K / ηb + 1)
      linarith only [hLge, h]
    have hmul := (div_le_iff₀ hηbpos).mp hle
    rw [div_le_iff₀ hLpos]
    nlinarith only [hmul]
  have hsmall := hDbin D hDbin_le
  have hδ0 : 0 ≤ δ := le_of_lt hδpos
  have hscale : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := by
    have hK'pos : 0 < ηb * L / 45 := by positivity
    have h45' : 45 * (ηb * L / 45) / L ≤ ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]; ring_nf; linarith
    have hEq : 45 * (ηb * L / 45) / L = ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]
    simpa only [hEq] using grid_scale_le hη0pos hη0le hηbpos hηb2 hδη hδ0 hK'pos hLpos h45'
  -- define FA as region integral
  set Rlow : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) := {z |
    0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
    z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧ 3 * z.1 < 1 ∧
    z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
    1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2 ∧
    z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3} with hRlow
  have hRmeas : MeasurableSet Rlow := by
    rw [hRlow]
    simp only [Set.setOf_and]
    repeat' apply MeasurableSet.inter
    all_goals first
      | exact measurableSet_lt (by fun_prop) (by fun_prop)
      | exact measurableSet_le (by fun_prop) (by fun_prop)
  have hcubeR : ∀ z ∈ Rlow, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro z hz
    rw [hRlow] at hz
    simp only [Set.mem_setOf_eq] at hz
    rcases hz with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    exact leaf118_region_mem_cube ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let raw : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹
  let lam : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    @ite ℝ (z ∈ Rlow) (Classical.propDecidable _) (raw z) 0
  have hintR : MeasureTheory.Integrable lam MeasureTheory.volume :=
    integrable_cube_piece Rlow hRmeas hcubeR
  have hFAeq : FA = ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      @ite ℝ (z ∈ Rlow) (Classical.propDecidable _)
        ((1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹) 0
      ∂MeasureTheory.volume := by
    change FA = ∫ z, lam z
    rw [hFAdef]
    have hFub := integrate_prod5 lam hintR
    rw [hFub]
    simp_rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t2
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t3
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t4
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t5
    simp only [lam, raw, hRlow, Set.mem_setOf_eq, Prod.fst, Prod.snd]
    split_ifs <;> ring

  let a : ℕ → ℝ := fun k => (1 / 45 : ℝ) * ρ ^ k
  have ha_pos : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha_succ : ∀ k, a (k + 1) = ρ * a k := by
    intro k; dsimp [a]; rw [pow_succ]; ring
  have ha_mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij
    dsimp [a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le hij) (by norm_num)
  have ha_lt : ∀ i j, i < j → a i < a j := by
    intro i j hij
    dsimp [a]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρgt hij) (by norm_num)
  have haN : a N = 1 / 3 := by
    dsimp [a]; rw [hρN]; norm_num
  have ha_le3 : ∀ k < N, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [← haN]
    exact ha_mono (k + 1) N (Nat.succ_le_of_lt hk)
  let Tlo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
    a k1 + a k2 + 3 * a k3 < 1 ∧
    1 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) + 3 * a (k5 + 1) ∧
    a k1 + a k2 + a k3 + a k4 < 2 / 3
  let GoodLo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5 ∧
    a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1 ∧
    1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5 ∧
    a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) ≤ 2 / 3
  have hbs1 : ∀ k1 k2 k3, a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) =
      ρ * (a k1 + a k2 + 3 * a k3) := by
    intro k1 k2 k3; rw [ha_succ k1, ha_succ k2, ha_succ k3]; ring
  have hbs2 : ∀ k1 k2 k3 k4 k5, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) +
      3 * a (k5 + 1) = ρ * (a k1 + a k2 + a k3 + a k4 + 3 * a k5) := by
    intro k1 k2 k3 k4 k5
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4, ha_succ k5]; ring
  have hbs3 : ∀ k1 k2 k3 k4, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) =
      ρ * (a k1 + a k2 + a k3 + a k4) := by
    intro k1 k2 k3 k4
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4]; ring
  have hTg : ∀ k1 k2 k3 k4 k5, GoodLo k1 k2 k3 k4 k5 → Tlo k1 k2 k3 k4 k5 := by
    intro k1 k2 k3 k4 k5 h
    dsimp [GoodLo] at h
    rcases h with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    refine ⟨le_of_lt h12, le_of_lt h23, le_of_lt h34, le_of_lt h45, ?_, ?_, ?_⟩
    · have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
      rw [hbs1 k1 k2 k3] at hup
      nlinarith only [hup, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
        have := ha_pos k4; have := ha_pos k5; positivity
      rw [hbs2 k1 k2 k3 k4 k5]
      nlinarith only [hlo, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
        positivity
      rw [hbs3 k1 k2 k3 k4] at htop
      nlinarith only [htop, hρgt, hpos]
  have hbox : ∀ k1 k2 k3 k4 k5, k1 < N → k2 < N → k3 < N → k4 < N → k5 < N →
      GoodLo k1 k2 k3 k4 k5 →
      ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) → z ∈ Rlow := by
    intro k1 k2 k3 k4 k5 hk1 hk2 hk3 hk4 hk5 hG z hz
    dsimp [GoodLo] at hG
    rcases hG with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    dsimp [a] at hup hlo htop
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    rw [hRlow]
    simp only [Set.mem_setOf_eq]
    have h12le : k2 + 1 ≤ k1 := Nat.succ_le_of_lt h12
    have h23le : k3 + 1 ≤ k2 := Nat.succ_le_of_lt h23
    have h34le : k4 + 1 ≤ k3 := Nat.succ_le_of_lt h34
    have h45le : k5 + 1 ≤ k4 := Nat.succ_le_of_lt h45
    have hpow1 : ρ ^ (k2 + 1) ≤ ρ ^ k1 := pow_le_pow_right₀ hρgt.le h12le
    have hpow2 : ρ ^ (k3 + 1) ≤ ρ ^ k2 := pow_le_pow_right₀ hρgt.le h23le
    have hpow3 : ρ ^ (k4 + 1) ≤ ρ ^ k3 := pow_le_pow_right₀ hρgt.le h34le
    have hpow4 : ρ ^ (k5 + 1) ≤ ρ ^ k4 := pow_le_pow_right₀ hρgt.le h45le
    have hc1 : (1/45:ℝ)*ρ^(k2+1) ≤ (1/45)*ρ^k1 := by gcongr
    have hc2 : (1/45:ℝ)*ρ^(k3+1) ≤ (1/45)*ρ^k2 := by gcongr
    have hc3 : (1/45:ℝ)*ρ^(k4+1) ≤ (1/45)*ρ^k3 := by gcongr
    have hc4 : (1/45:ℝ)*ρ^(k5+1) ≤ (1/45)*ρ^k4 := by gcongr
    have hk1le : (1/45:ℝ)*ρ^(k1+1) ≤ 1 / 3 := by
      simpa [a] using ha_le3 k1 hk1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ha5 : 0 < (1/45:ℝ)*ρ^k5 := by positivity
      linarith only [ha5, h5a]
    · linarith only [h5b, hc4, h4a]
    · linarith only [h4b, hc3, h3a]
    · linarith only [h3b, hc2, h2a]
    · linarith only [h2b, hc1, h1a]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, h2b, h3b, hup]
    · linarith only [h1a, h2a, h3a, h4a, h5a, hlo]
    · linarith only [h1b, h2b, h3b, h4b, htop]
  -- derive bad implication
  have hbad : ∀ k1 k2 k3 k4 k5, Tlo k1 k2 k3 k4 k5 → ¬GoodLo k1 k2 k3 k4 k5 →
      ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
       (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
         a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
       (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
         a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
       (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
         ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) := by
    intro k1 k2 k3 k4 k5 hT hNG
    dsimp [Tlo] at hT
    rcases hT with ⟨hk12,hk23,hk34,hk45,hupT,hloT,htopT⟩
    by_cases hstrict : k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5
    · rcases hstrict with ⟨hs12,hs23,hs34,hs45⟩
      by_cases hup : a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1
      · by_cases hlow : 1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5
        · by_cases htop : a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) ≤ 2 / 3
          · exfalso; apply hNG; dsimp [GoodLo]
            exact ⟨hs12,hs23,hs34,hs45,hup,hlow,htop⟩
          · right; right; left
            have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
              have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
              positivity
            rw [hbs3 k1 k2 k3 k4] at htop
            have htop' : (2 / 3 : ℝ) < ρ * (a k1 + a k2 + a k3 + a k4) := lt_of_not_ge htop
            constructor
            · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ρ)]; nlinarith only [htop']
            · simpa only [add_assoc] using le_of_lt htopT
        · right; left
          have hlt : a k1 + a k2 + a k3 + a k4 + 3 * a k5 < 1 := lt_of_not_ge hlow
          have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
            have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
            have := ha_pos k4; have := ha_pos k5; positivity
          rw [hbs2 k1 k2 k3 k4 k5] at hloT
          constructor
          · rw [div_lt_iff₀ hρpos]; nlinarith only [hloT]
          · simpa only [add_assoc] using le_of_lt hlt
      · left
        have hgt : 1 < a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) := lt_of_not_ge hup
        have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
          have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
        rw [hbs1 k1 k2 k3] at hgt
        constructor
        · rw [div_lt_iff₀ hρpos]; nlinarith only [hgt]
        · simpa only [add_assoc] using le_of_lt hupT
    · right; right; right
      exact ⟨hk12,hk23,hk34,hk45,hstrict⟩
  have hbin_sum_le : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      ≤ FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    have h := bin_sum_le_region N ρ hρgt hδρlt hρN Rlow hRmeas FA hFAeq hcubeR
      Tlo GoodLo hTg hbox hbad
    simpa only [a, ite_to_propDec] using h

  -- normalized sum bound
  let Qlo : Finset ℕ → Prop := fun T =>
    ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  have hchain_raw := chain_sum_le_normalized D PP hPP g hg Qlo
  have hchain : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Qlo T),
        ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) *
        (∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
                Qlo {a, b, c, d} then
              x a * x b * x c * x d else 0) := by
    simpa only [Qlo, x, W, ite_to_propDec] using hchain_raw
  let PPgood : Finset ℕ := PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
    Real.log p / L < 1 / 3)
  let binOf : ℕ → ℕ := fun p : ℕ =>
    if h : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 then
      Classical.choose (exists_binIndex N ρ hρgt hρN h.1 h.2)
    else 0
  have hbin_prop : ∀ p ∈ PPgood, binOf p < N ∧ a (binOf p) ≤ Real.log p / L ∧
      Real.log p / L < a (binOf p + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hd : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 := hp'.2
    have hspec := Classical.choose_spec (exists_binIndex N ρ hρgt hρN hd.1 hd.2)
    simpa only [binOf, a, dif_pos hd] using hspec
  have hbin_mem : ∀ p ∈ PPgood, binOf p ∈ Finset.range N := fun p hp =>
    Finset.mem_range.mpr (hbin_prop p hp).1
  have hx_nonneg : ∀ p ∈ PP, 0 ≤ x p := by
    intro p hp
    have := hg p hp
    have hpos : 0 ≤ 1 - g p := by linarith only [this.2]
    exact div_nonneg this.1 (by linarith only [this.2])
  have hW_pos : ∀ q, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := hg p (Finset.mem_filter.mp hp).1; linarith only [this.2])
  have hWinv_nonneg : ∀ q, 0 ≤ (W q)⁻¹ := fun q => inv_nonneg.mpr (hW_pos q).le
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q a b c d =>
    q ∈ PP ∧ a ∈ PP ∧ b ∈ PP ∧ c ∈ PP ∧ d ∈ PP ∧ q < a ∧ a < b ∧ b < c ∧ c < d ∧
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
    D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
    Qlo {a, b, c, d}
  have hP_good : ∀ q u v w zz, P q u v w zz →
      q ∈ PPgood ∧ u ∈ PPgood ∧ v ∈ PPgood ∧ w ∈ PPgood ∧ zz ∈ PPgood ∧
      Tlo (binOf zz) (binOf w) (binOf v) (binOf u) (binOf q) := by
    intro q u v w zz hP
    dsimp [P] at hP
    rcases hP with ⟨hq,ha,hb,hc,hd,hqa,hab,hbc,hcd,hross,hle,hQ⟩
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP q hq).1.two_le
    have ha0N : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP u ha).1.two_le
    have hb0N : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP v hb).1.two_le
    have hc0N : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP w hc).1.two_le
    have hd0N : 0 < zz := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP zz hd).1.two_le
    have hq0R : (0:ℝ) < q := by exact_mod_cast hq0
    have ha0R : (0:ℝ) < u := by exact_mod_cast ha0N
    have hb0R : (0:ℝ) < v := by exact_mod_cast hb0N
    have hc0R : (0:ℝ) < w := by exact_mod_cast hc0N
    have hd0R : (0:ℝ) < zz := by exact_mod_cast hd0N
    have htb := valid118_t_bounds D hD1 hPP hq ha hb hc hd hqa hab hbc hcd hross hle
    dsimp only at htb
    rcases htb with ⟨hq1,hq2,ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2⟩
    have hqgood : q ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hq, hq1, hq2⟩
    have hagood : u ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨ha, ha1, ha2⟩
    have hbgood : v ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hb, hb1, hb2⟩
    have hcgood : w ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hc, hc1, hc2⟩
    have hdgood : zz ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hd, hd1, hd2⟩
    have hQlog : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L < 2 / 3 := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hprodpos : (0 : ℝ) < ((∏ p ∈ ({u, v, w, zz} : Finset ℕ), p : ℕ) : ℝ) := by
        rw [prod_card_four_cast u v w zz hab hbc hcd]
        exact mul_pos (mul_pos (mul_pos ha0R hb0R) hc0R) hd0R
      have hQ' := Real.log_lt_log hprodpos hQ
      rw [prod_card_four_cast u v w zz hab hbc hcd] at hQ'
      have hlogprod : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) =
          Real.log u + Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (mul_ne_zero hu0 hv0) hw0) hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0]
      rw [hlogprod, Real.log_rpow hDpos] at hQ'
      have hlt : Real.log u + Real.log v + Real.log w + Real.log zz <
          ((2 : ℝ) / 3) * Real.log D := hQ'
      have hlt2 : (Real.log u + Real.log v + Real.log w + Real.log zz) / L < 2 / 3 := by
        rw [div_lt_iff₀ hLpos]; linarith only [hlt, hLpos]
      have heq : (Real.log u + Real.log v + Real.log w + Real.log zz) / L =
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by ring
      linarith only [hlt2, heq]
    have hbd := hbin_prop zz hdgood
    have hbc := hbin_prop w hcgood
    have hbb := hbin_prop v hbgood
    have hba := hbin_prop u hagood
    have hbq := hbin_prop q hqgood
    obtain ⟨hbdN, hbda, hbdb⟩ := hbd
    obtain ⟨hbcN, hbca, hbcb⟩ := hbc
    obtain ⟨hbbN, hbba, hbbb⟩ := hbb
    obtain ⟨hbaN, hbaa, hbab⟩ := hba
    obtain ⟨hbqN, hbqa, hbqb⟩ := hbq
    have hord1 : binOf zz ≥ binOf w := by
      by_contra hlt
      have hlt' : binOf zz < binOf w := Nat.lt_of_not_le hlt
      have h2 : Real.log w / L < a (binOf w + 1) := hbcb
      have h3 : a (binOf w) ≤ Real.log w / L := hbca
      have h4 : a (binOf zz + 1) ≤ a (binOf w) := ha_mono _ _ (Nat.succ_le_of_lt hlt')
      have h5 : Real.log zz / L < a (binOf zz + 1) := hbdb
      have h6 : Real.log w / L < Real.log zz / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hc0R (by exact_mod_cast hcd)
      linarith only [h3, h4, h5, h6]
    have hord2 : binOf w ≥ binOf v := by
      by_contra hlt
      have hle : binOf w < binOf v := Nat.lt_of_not_le hlt
      have h2 : Real.log v / L < a (binOf v + 1) := hbbb
      have h3 : Real.log w / L < a (binOf w + 1) := hbcb
      have h4 : a (binOf w + 1) ≤ a (binOf v) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf v) ≤ Real.log v / L := hbba
      have h6 : Real.log v / L < Real.log w / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hb0R (by exact_mod_cast hbc)
      linarith only [h3, h4, h5, h6]
    have hord3 : binOf v ≥ binOf u := by
      by_contra hlt
      have hle : binOf v < binOf u := Nat.lt_of_not_le hlt
      have h2 : Real.log u / L < a (binOf u + 1) := hbab
      have h3 : Real.log v / L < a (binOf v + 1) := hbbb
      have h4 : a (binOf v + 1) ≤ a (binOf u) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf u) ≤ Real.log u / L := hbaa
      have h6 : Real.log u / L < Real.log v / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log ha0R (by exact_mod_cast hab)
      linarith only [h3, h4, h5, h6]
    have hord4 : binOf u ≥ binOf q := by
      by_contra hlt
      have hle : binOf u < binOf q := Nat.lt_of_not_le hlt
      have h2 : Real.log q / L < a (binOf q + 1) := hbqb
      have h3 : Real.log u / L < a (binOf u + 1) := hbab
      have h4 : a (binOf u + 1) ≤ a (binOf q) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf q) ≤ Real.log q / L := hbqa
      have h6 : Real.log q / L < Real.log u / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hq0R (by exact_mod_cast hqa)
      linarith only [h3, h4, h5, h6]
    have hR := (rosserUpper118TwoI_card_four D u v w zz hab hbc hcd).mp hross
    have hlogd3 : 3 * (Real.log zz / L) < 1 := by
      have h := Real.log_lt_log (pow_pos hd0R 3) hR.1
      rw [Real.log_pow] at h
      have h' : (3 : ℝ) * Real.log zz < L := by simpa using h
      rw [mul_div_assoc', div_lt_one hLpos]; exact h'
    have hlogb3 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) < 1 := by
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hpos : (0 : ℝ) < (v : ℝ)^3 * (w : ℝ) * (zz : ℝ) :=
        mul_pos (mul_pos (pow_pos hb0R 3) hc0R) hd0R
      have h := Real.log_lt_log hpos hR.2
      have e : Real.log ((v : ℝ)^3 * (w : ℝ) * (zz : ℝ)) =
          3 * Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 hv0) hw0) hz0,
          Real.log_mul (pow_ne_zero 3 hv0) hw0, Real.log_pow]
        try ring
      rw [e] at h
      have h' : 3 * Real.log v + Real.log w + Real.log zz < L := h
      have e2 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) =
          (3 * Real.log v + Real.log w + Real.log zz) / L := by ring
      rw [e2, div_lt_one hLpos]; simpa only [one_mul] using h'
    have hloglow : 1 ≤ Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L +
        3 * (Real.log q / L) := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0R
      rw [prod_card_four_cast u v w zz hab hbc hcd] at hle
      have h := Real.log_le_log hDpos hle
      have huvw : ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hu0 hv0) hw0
      have huvwz : ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) ≠ 0 :=
        mul_ne_zero huvw hz0
      have hq3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hq0'
      have e : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ) * (q : ℝ)^3) =
          Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := by
        rw [Real.log_mul huvwz hq3, Real.log_mul huvw hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0,
          Real.log_pow]
        try ring
      rw [e] at h
      have h' : L ≤ Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := h
      have e2 : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) =
          (Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q) / L := by ring
      rw [e2, le_div_iff₀ hLpos]; simpa only [one_mul] using h'
    have hda := hbda; have hca := hbca; have hbaa' := hbba; have haa := hbaa; have hqa := hbqa
    refine ⟨hqgood, hagood, hbgood, hcgood, hdgood, ?_⟩
    dsimp [Tlo]
    refine ⟨hord1, hord2, hord3, hord4, ?_, ?_, ?_⟩
    · have hsum1 : a (binOf zz) + a (binOf w) + 3 * a (binOf v) ≤
          Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) := by
        linarith only [hbda, hbca, hbba]
      linarith only [hsum1, hlogb3]
    · have hsum2 : 1 < a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
        have hdb := hbdb; have hcb := hbcb; have hbb' := hbbb; have hab' := hbab; have hqb := hbqb
        have hle1 : a (binOf w + 1) ≤ a (binOf zz + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord1)
        have hle2 : a (binOf v + 1) ≤ a (binOf w + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord2)
        have hle3 : a (binOf u + 1) ≤ a (binOf v + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord3)
        have hle4 : a (binOf q + 1) ≤ a (binOf u + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord4)
        -- use t lower bound and t_i < a(bin+1)
        have ht : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) <
            a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
          nlinarith only [hbdb, hbcb, hbbb, hbab, hbqb]
        linarith only [ht, hloglow]
      exact hsum2
    · have hsum3 : a (binOf zz) + a (binOf w) + a (binOf v) + a (binOf u) ≤
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by
        linarith only [hbda, hbca, hbba, hbaa]
      linarith only [hsum3, hQlog]

  -- restrict normalized sum to PPgood and apply five_sum_le_bin_sum
  let NS : ℝ := ∑ q ∈ PP, x q * (W q)⁻¹ *
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
            Qlo {a, b, c, d} then
          x a * x b * x c * x d else 0
  have hsum_restrict : ∀ (F : ℕ → ℝ), (∀ p ∈ PP, p ∉ PPgood → F p = 0) →
      ∑ p ∈ PP, F p = ∑ p ∈ PPgood, F p := by
    intro F hF
    have hfilter : PP.filter (fun p => p ∈ PPgood) = PPgood := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hp⟩; exact hp
      · intro hp
        have hp' := hp
        simp only [PPgood, Finset.mem_filter] at hp'
        exact ⟨hp'.1, hp⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p hp
    by_cases h : p ∈ PPgood
    · simp [h]
    · simp [h, hF p hp h]
  have hPzero : ∀ q a b c d, P q a b c d → q ∈ PPgood ∧ a ∈ PPgood ∧ b ∈ PPgood ∧ c ∈ PPgood ∧ d ∈ PPgood := by
    intro q a b c d hP
    exact ⟨(hP_good q a b c d hP).1, (hP_good q a b c d hP).2.1, (hP_good q a b c d hP).2.2.1,
      (hP_good q a b c d hP).2.2.2.1, (hP_good q a b c d hP).2.2.2.2.1⟩
  have hNSrew : NS = ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
      if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    dsimp only [NS]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a ha
    by_cases hqa : q < a
    · simp only [hqa, if_true]
      apply Finset.sum_congr rfl; intro b hb
      apply Finset.sum_congr rfl; intro c hc
      apply Finset.sum_congr rfl; intro d hd
      by_cases hcond : a < b ∧ b < c ∧ c < d ∧
          rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
          Qlo {a, b, c, d}
      · rw [if_pos hcond]
        have hP : P q a b c d := by
          simp only [P]
          exact ⟨hq, ha, hb, hc, hd, hqa, hcond.1, hcond.2.1, hcond.2.2.1,
            hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        rw [if_pos hP]
      · rw [if_neg hcond]
        have hP : ¬ P q a b c d := by
          intro hP
          apply hcond
          simp only [P] at hP
          exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
            hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2⟩
        rw [if_neg hP]
    · simp only [hqa, if_false]
      symm
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      rw [if_neg]
      intro hP
      exact hqa hP.2.2.2.2.2.1
  have hNS_le_good : NS ≤ ∑ q ∈ PPgood, ∑ a ∈ PPgood, ∑ b ∈ PPgood,
      ∑ c ∈ PPgood, ∑ d ∈ PPgood,
        if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    rw [hNSrew]
    have h1 : ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ q ∈ PPgood, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro q hq hqnot
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hqnot (hPzero q a b c d hP).1
      simp [this]
    rw [h1]
    apply Finset.sum_le_sum; intro q hq
    have h2 : ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ a ∈ PPgood, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro a ha hanot
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hanot (hPzero q a b c d hP).2.1
      simp [this]
    rw [h2]
    apply Finset.sum_le_sum; intro a ha
    have h3 : ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ b ∈ PPgood, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro b hb hbnot
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hbnot (hPzero q a b c d hP).2.2.1
      simp [this]
    rw [h3]
    apply Finset.sum_le_sum; intro b hb
    have h4 : ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ c ∈ PPgood, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro c hc hcnot
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hcnot (hPzero q a b c d hP).2.2.2.1
      simp [this]
    rw [h4]
    apply Finset.sum_le_sum; intro c hc
    have h5 : ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ d ∈ PPgood,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro d hd hdnot
      have : ¬ P q a b c d := fun hP => hdnot (hPzero q a b c d hP).2.2.2.2
      simp [this]
    rw [h5]
  have hfive := five_sum_le_bin_sum N PPgood binOf hbin_mem
    (fun p => x p) (fun p => x p) (fun p => x p) (fun p => x p)
    (fun q => x q * (W q)⁻¹)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp hq).1) (hWinv_nonneg q))
    P Tlo (fun q a b c d hP => (hP_good q a b c d hP).2.2.2.2.2)
  have hprodcomm : ∀ q a b c d : ℕ,
      (x q * (W q)⁻¹) * (x a * x b * x c * x d) =
        (x q * (W q)⁻¹) * x a * x b * x c * x d := by
      intro q a b c d
      simp only [mul_assoc]
  simp_rw [hprodcomm] at hNS_le_good
  have hNS_bin : NS ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
          (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
          (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
          (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
          (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0 := by
    refine hNS_le_good.trans ?_
    -- hfive has weight order W5 q * W4 a * W3 b * W2 c * W1 d = (x q/Wq)*x a*x b*x c*x d
    simpa only [P, mul_assoc, ite_to_propDec] using hfive
  -- bound bin masses
  let U : ℕ → ℝ := fun k => (1 + ηb) * Real.log ρ
  let U5 : ℕ → ℝ := fun k => ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k
  have hU_nonneg : ∀ k, 0 ≤ U k := by
    intro k; dsimp [U]
    exact mul_nonneg (by linarith only [hηbpos]) (Real.log_nonneg hρgt.le)
  have hU5_nonneg : ∀ k, 0 ≤ U5 k := by
    intro k; dsimp [U5]
    have hA : 0 ≤ 1 / (2 * a k) :=
      div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
    have hB : 0 ≤ 1 + K / (a k * L) :=
      add_nonneg (by norm_num) (div_nonneg hK.le (le_of_lt (mul_pos (ha_pos k) hLpos)))
    exact mul_nonneg (mul_nonneg hA hB) (hU_nonneg k)
  have hfilt_bin : ∀ k < N,
      PPgood.filter (fun p => binOf p = k) =
        PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)) := by
    intro k hk
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpG, hbk⟩
      have hpG' := hpG
      rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
        Real.log p / L < 1 / 3) from rfl, Finset.mem_filter] at hpG'
      have hbp := hbin_prop p hpG
      refine ⟨hpG'.1, ?_, ?_⟩
      · rw [← hbk]; exact hbp.2.1
      · rw [← hbk]; exact hbp.2.2
    · rintro ⟨hpPP, hp1, hp2⟩
      have hpow1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρgt.le
      have hbase : (1 / 45 : ℝ) ≤ (1 / 45) * ρ ^ k := by nlinarith only [hpow1]
      have hp1' : (1 / 45 : ℝ) ≤ Real.log p / L := le_trans hbase hp1
      have hp2' : Real.log p / L < 1 / 3 := by
        have hlt : Real.log p / L < a (k + 1) := by simpa [a] using hp2
        exact lt_of_lt_of_le hlt (ha_le3 k hk)
      have hpG : p ∈ PPgood := by
        rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
          Real.log p / L < 1 / 3) from rfl, Finset.mem_filter]
        exact ⟨hpPP, hp1', hp2'⟩
      have hbp := hbin_prop p hpG
      refine ⟨hpG, ?_⟩
      apply binIndex_unique ρ hρgt
      · exact ⟨by simpa [a] using hbp.2.1, by simpa [a] using hbp.2.2⟩
      · exact ⟨hp1, hp2⟩
  have hM_le : ∀ k < N,
      (∑ p ∈ PPgood.filter (fun p => binOf p = k), x p) ≤ U k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hb := bin_mass_le hK (le_trans (by norm_num : (2:ℝ)^45 ≤ (2:ℝ)^45) hD45) hρgt hηbpos
      hPP hg hA k (le_trans (by simpa [a] using ha_le3 k hk) (by norm_num : (1/3:ℝ) ≤ 1/3)) hsmall
    simpa [U, x] using hb
  have hMq_le : ∀ k < N,
      (∑ q ∈ PPgood.filter (fun p => binOf p = k), x q * (W q)⁻¹) ≤ U5 k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hsumM := hM_le k hk
    rw [hfilt] at hsumM
    have hterm : ∀ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
        x q * (W q)⁻¹ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := by
      intro q hq
      have hqPP := (Finset.mem_filter.mp hq).1
      have hqbin := (Finset.mem_filter.mp hq).2
      have hxq := hx_nonneg q hqPP
      have hinv := inv_window_log_div_le hK hD1 hPP hg hA hqPP
      have htq : (1 / 45 : ℝ) * ρ ^ k ≤ Real.log q / L := by simpa [a] using hqbin.1
      have htqpos : 0 < Real.log q / L := by
        have hpa : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
        linarith only [htq, hpa]
      have h1 : (1 / (2 * (Real.log q / L))) ≤ (1 / (2 * a k)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [one_mul, a, mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 2))
      have h2 : 1 + K / ((Real.log q / L) * L) ≤ 1 + K / (a k * L) := by
        have hden1 : 0 < (Real.log q / L) * L := by positivity
        have hden2 : 0 < a k * L := by have := ha_pos k; positivity
        have hle : a k ≤ Real.log q / L := by simpa [a] using htq
        have hdiv : K / ((Real.log q / L) * L) ≤ K / (a k * L) :=
          div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hle, hLpos])
        linarith only [hdiv]
      have hprodnonneg : 0 ≤ (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) := by positivity
      have hadd : (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) ≤
          (1 / (2 * a k)) * (1 + K / (a k * L)) := by
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc x q * (W q)⁻¹ ≤ x q * ((1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L))) := by
            exact mul_le_mul_of_nonneg_left hinv hxq
        _ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) :=
            mul_le_mul_of_nonneg_left hadd hxq
    calc (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q * (W q)⁻¹)
        ≤ ∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
            x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := Finset.sum_le_sum hterm
      _ = ((1 / (2 * a k)) * (1 + K / (a k * L))) *
            (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
              Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        exact mul_comm (x q) ((1 / (2 * a k)) * (1 + K / (a k * L)))
      _ ≤ ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k := by
            apply mul_le_mul_of_nonneg_left hsumM
            have := ha_pos k; positivity
      _ = U5 k := rfl

  have hbin_sum_le2 : NS ≤ (1 + η0) *
      (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
    let BI : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
    have hBI_nonneg : ∀ k, 0 ≤ BI k := by
      intro k
      have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
      have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
        have hApos : 0 < (1 / 45 : ℝ) * ρ ^ k := by
          exact mul_pos (by norm_num) (pow_pos hρpos k)
        have hAB : (1 / 45 : ℝ) * ρ ^ k ≤ (1 / 45 : ℝ) * ρ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le (Nat.le_succ k)) (by norm_num)
        exact inv_anti₀ hApos hAB
      dsimp [BI]
      exact mul_nonneg (mul_nonneg (by norm_num) hlog4) (sub_nonneg.mpr hle)
    have hscalepoint : ∀ k < N,
        U k * U k * U k * U k * U5 k ≤ (1 + η0) * BI k := by
      intro k hk
      have hak : 0 < a k := ha_pos k
      have hratio : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρpos
      have hC5 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := by
        have h1ρ : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
        rw [h1ρ, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < ρ - 1)]
        nlinarith only [hρle, hratio, hρgt]
      have hKrel : K / (a k * L) ≤ 45 * K / L := by
        have hage : (1 / 45 : ℝ) ≤ a k := by dsimp [a]; exact ha_mono 0 k (Nat.zero_le k) |> fun h => by simpa [a] using h
        have hden1 : 0 < a k * L := by have := ha_pos k; positivity
        have hden2 : 0 < (1/45 : ℝ) * L := by positivity
        calc K / (a k * L) ≤ K / ((1 / 45 : ℝ) * L) :=
              div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hage, hLpos])
          _ = 45 * K / L := by field_simp
      have hfac : U k * U k * U k * U k * U5 k =
          (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) := by
        dsimp [U, U5]; field_simp [hak.ne']
      rw [hfac]
      have hBIeq : BI k = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) := by
        dsimp [BI, a]
        have hk2 : (1 / 45 : ℝ) * ρ ^ (k + 1) = ρ * ((1 / 45 : ℝ) * ρ ^ k) := by rw [pow_succ]; ring
        rw [hk2]
        have hne : ((1 / 45 : ℝ) * ρ ^ k) ≠ 0 := by positivity
        field_simp [hne]
      rw [hBIeq]
      have hlogpos : 0 < Real.log ρ := Real.log_pos hρgt
      have hprod_nonneg : 0 ≤ (1 + η0) := by linarith only [hη0pos]
      have hBInn := hBI_nonneg k
      have hstep : (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) ≤
          ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
            ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
        have h1 : 1 + K / (a k * L) ≤ 1 + ηb := by linarith only [hKrel, h45K]
        have h2 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := hC5
        have hkpos : 0 < a k := hak
        have hdenpos : 0 < a k * (1 - 1 / ρ) := by
          have : 0 < 1 - 1 / ρ := by
            rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
          positivity
        calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
            = ((1 + ηb) ^ 5 * (1 + K / (a k * L))) *
                ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by ring
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by
                have hLL : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) := by positivity
                have hRL : 0 ≤ Real.log ρ := hlogpos.le
                gcongr
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) *
                ((1 - 1 / ρ) * (1 + δ)) := by
                have hposden : 0 < 1 - 1 / ρ := by
                  rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
                have hA' : Real.log ρ ≤ (1 - 1 / ρ) * (1 + δ) := by
                  calc Real.log ρ = (1 - 1 / ρ) * (Real.log ρ / (1 - 1 / ρ)) :=
                        (mul_div_cancel₀ (Real.log ρ) hposden.ne').symm
                    _ ≤ (1 - 1 / ρ) * (1 + δ) := mul_le_mul_of_nonneg_left h2 hposden.le
                have hB : 0 ≤ (1 + ηb) ^ 5 * (1 + ηb) * ((Real.log ρ) ^ 4 / (2 * a k)) := by
                  have h1 : 0 ≤ (1 + ηb) ^ 5 := pow_nonneg (by linarith only [hηbpos]) 5
                  have h2 : 0 ≤ (1 + ηb) := by linarith only [hηbpos]
                  have h3 : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) :=
                    div_nonneg (pow_nonneg hlogpos.le 4)
                      (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
                  exact mul_nonneg (mul_nonneg h1 h2) h3
                exact mul_le_mul_of_nonneg_left hA' hB
          _ = ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
                ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by ring
      calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
          ≤ ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
              ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := hstep
        _ ≤ (1 + η0) * ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
            have hle : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := hscale
            have hR1 : 0 ≤ (1 / a k) := by
              exact div_nonneg (by norm_num) (ha_pos k).le
            have hR2 : 0 ≤ 1 - 1 / ρ := by
              rw [sub_nonneg]; exact (div_le_one hρpos).mpr hρgt.le
            have hR : 0 ≤ (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) :=
              mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlogpos.le 4))
                (mul_nonneg hR1 hR2)
            exact mul_le_mul_of_nonneg_right hle hR
    have hstep_sum : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then
            (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0)
        ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then (1 + η0) * BI k5 else 0 := by
      apply Finset.sum_le_sum; intro k1 hk1
      apply Finset.sum_le_sum; intro k2 hk2
      apply Finset.sum_le_sum; intro k3 hk3
      apply Finset.sum_le_sum; intro k4 hk4
      apply Finset.sum_le_sum; intro k5 hk5
      rw [Finset.mem_range] at hk1 hk2 hk3 hk4 hk5
      by_cases hT : Tlo k1 k2 k3 k4 k5
      · rw [if_pos hT, if_pos hT]
        have hm1 := hM_le k1 hk1; have hm2 := hM_le k2 hk2
        have hm3 := hM_le k3 hk3; have hm4 := hM_le k4 hk4
        have hm5 := hMq_le k5 hk5
        have hp1 : 0 ≤ U k1 := hU_nonneg k1
        have hp2 : 0 ≤ U k2 := hU_nonneg k2
        have hp3 : 0 ≤ U k3 := hU_nonneg k3
        have hp4 : 0 ≤ U k4 := hU_nonneg k4
        have hp5 : 0 ≤ U5 k5 := hU5_nonneg k5
        have s1 : 0 ≤ (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s2 : 0 ≤ (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s3 : 0 ≤ (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s4 : 0 ≤ (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s5 : 0 ≤ (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) := Finset.sum_nonneg (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (hWinv_nonneg q))
        have hprodlev : (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹)
            ≤ U k1 * U k2 * U k3 * U k4 * U5 k5 := by
          have h12 := mul_le_mul hm1 hm2 s2 (le_trans s1 hm1)
          have h123 := mul_le_mul h12 hm3 s3 (mul_nonneg hp1 hp2)
          have h1234 := mul_le_mul h123 hm4 s4 (mul_nonneg (mul_nonneg hp1 hp2) hp3)
          have h12345 := mul_le_mul h1234 hm5 s5
            (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4)
          simpa only [mul_assoc] using h12345
        have hsc := hscalepoint k5 hk5
        exact hprodlev.trans hsc
      · rw [if_neg hT, if_neg hT]
    calc NS ≤ _ := hNS_bin
      _ ≤ _ := hstep_sum
      _ = (1 + η0) * ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if Tlo k1 k2 k3 k4 k5 then BI k5 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k1 hk1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k2 hk2
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k3 hk3
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k4 hk4
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k5 hk5
          by_cases hT : Tlo k1 k2 k3 k4 k5
          · rw [if_pos hT, if_pos hT]
          · rw [if_neg hT, if_neg hT]; ring
      _ ≤ (1 + η0) * (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by linarith only [hη0pos])
          simpa only [BI] using hbin_sum_le
  have hgrid_le : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
    have hlog15pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    have hlogρpos : 0 < Real.log ρ := Real.log_pos hρgt
    have hpow : (Real.log ρ) ^ 4 = (Real.log 15) ^ 4 / (N : ℝ) ^ 4 := by
      rw [hlogρ, div_pow]
    have hNge' : 2 * Real.log 15 / δ ≤ (N : ℝ) := hNge
    have h1 : (N : ℝ) ^ 3 * (Real.log ρ) ^ 4 ≤ (Real.log 15) ^ 3 * δ / 2 := by
      rw [hpow]
      field_simp [hNpos.ne']
      have hposδ : 0 < δ := hδpos
      have hmul := (div_le_iff₀ hposδ).mp hNge'
      nlinarith only [hmul, hlog15pos, hNpos, hδpos]
    have h2 : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
        148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
      calc 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)
          = 148 * 21 * ((N : ℝ) ^ 3 * (Real.log ρ) ^ 4) := by ring
        _ ≤ 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) ≤ Cgrid * δ := by
      dsimp [Cgrid]
      have hlog15nn : 0 ≤ Real.log 15 := (Real.log_pos (by norm_num : (1:ℝ) < 15)).le
      have hlog153 : 0 ≤ (Real.log 15) ^ 3 := by positivity
      have hδnn : 0 ≤ δ := le_of_lt hδpos
      nlinarith only [hlog153, hδnn]
    linarith only [h2, h3, hCgridδ]
  have hNS_final : NS ≤ FA + ε / 4 := by
    have h := hbin_sum_le2
    have hgrid : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
      have h148 : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
          148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have hnonneg : 0 ≤ (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        nlinarith only [hnonneg]
      linarith only [hgrid_le, h148]
    have heq : (1 + η0) * (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ FA + ε / 4 := by
      have h1 : η0 * FA ≤ ε / 256 := le_trans (mul_le_mul_of_nonneg_left (le_abs_self FA) (le_of_lt hη0pos)) hη0FA
      have h2 : η0 * (142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ ε / 256 := by
        have hnonneg : 0 ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        have hle : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := hgrid
        nlinarith only [hη0le, hnonneg, hε, hle, hη0pos]
      linarith only [h1, h2, hgrid, hη0pos, hε]
    exact h.trans heq
  have hV_nonneg : 0 ≤ ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := hg p hp; linarith only [this.2])
  calc (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * NS := by
        simpa only [NS, Qlo] using hchain
    _ ≤ (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) :=
        mul_le_mul_of_nonneg_left hNS_final hV_nonneg


set_option maxHeartbeats 2000000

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
  dsimp only
  set FB : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFBdef
  let Cgrid : ℝ := 40000 * (Real.log 15) ^ 3 + 1
  have hCgrid_pos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  let η0 : ℝ := min (1 / 2) (ε / (256 * (|FB| + 1)))
  have hη0pos : 0 < η0 := by
    apply lt_min; norm_num; positivity
  have hη0le : η0 ≤ 1 / 2 := min_le_left _ _
  have hη0eq : η0 ≤ ε / (256 * (|FB| + 1)) := min_le_right _ _
  have hη0FA : η0 * |FB| ≤ ε / 256 := by
    have hden : 0 < |FB| + 1 := by positivity
    have h1 : η0 * |FB| ≤ (ε / (256 * (|FB| + 1))) * |FB| :=
      mul_le_mul_of_nonneg_right hη0eq (abs_nonneg FB)
    have h2 : (ε / (256 * (|FB| + 1))) * |FB| ≤ ε / 256 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg FB, hε]
    linarith
  let δ : ℝ := min (1 / 2) (min (1 / 90) (min (η0 / 40) (ε / (256 * (Cgrid + 1)))))
  have hδpos : 0 < δ := by
    apply lt_min; norm_num
    apply lt_min; norm_num
    apply lt_min <;> positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ90 : δ ≤ 1 / 90 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδη : δ ≤ η0 / 40 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδε : δ ≤ ε / (256 * (Cgrid + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 / 2 := hδhalf
  have hCgridδ : Cgrid * δ ≤ ε / 256 := by
    have h1 : Cgrid * δ ≤ Cgrid * (ε / (256 * (Cgrid + 1))) :=
      mul_le_mul_of_nonneg_left hδε hCgrid_pos.le
    have h2 : Cgrid * (ε / (256 * (Cgrid + 1))) ≤ ε / 256 := by
      have hdiv : Cgrid / (Cgrid + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have heq : Cgrid * (ε / (256 * (Cgrid + 1))) =
          (Cgrid / (Cgrid + 1)) * (ε / 256) := by field_simp
      rw [heq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ ε / 256)
    linarith
  obtain ⟨N, ρ, hN1, hρgt, hρle, hρN, hlogρ, hNge, hNub⟩ :=
    exists_geometric_grid δ hδpos hδhalf
  have hρpos : 0 < ρ := by linarith
  have hδρlt : ρ - 1 < 1 / 45 := by linarith
  let ηb : ℝ := min (1 / 2) (η0 / 100)
  have hηbpos : 0 < ηb := by apply lt_min; norm_num; positivity
  have hηble1 : ηb ≤ 1 / 2 := min_le_left _ _
  have hηb2 : ηb ≤ η0 / 100 := min_le_right _ _
  obtain ⟨Dbin, hDbin45, hDbin⟩ := bin_mass_eventually (K := K) (ρ := ρ) (ηb := ηb) hK hρgt hηbpos
  let D0 : ℝ := max (max Dbin ((2 : ℝ) ^ 45))
    (Real.exp (max 1 (45 * K / ηb + 1)))
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hDbin_le : Dbin ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have hDexp : Real.exp (max 1 (45 * K / ηb + 1)) ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  let L : ℝ := Real.log D
  have hLpos : 0 < L := Real.log_pos hD1
  have hLge : max 1 (45 * K / ηb + 1) ≤ L := by
    dsimp [L]
    have hmaxeq : max 1 (45 * K / ηb + 1) =
        Real.log (Real.exp (max 1 (45 * K / ηb + 1))) := by rw [Real.log_exp]
    rw [hmaxeq]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
  have h45K : 45 * K / L ≤ ηb := by
    have hle : 45 * K / ηb ≤ L := by
      have h := le_max_right (1 : ℝ) (45 * K / ηb + 1)
      linarith only [hLge, h]
    have hmul := (div_le_iff₀ hηbpos).mp hle
    rw [div_le_iff₀ hLpos]
    nlinarith only [hmul]
  have hsmall := hDbin D hDbin_le
  have hδ0 : 0 ≤ δ := le_of_lt hδpos
  have hscale : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := by
    have hK'pos : 0 < ηb * L / 45 := by positivity
    have h45' : 45 * (ηb * L / 45) / L ≤ ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]; ring_nf; linarith
    have hEq : 45 * (ηb * L / 45) / L = ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]
    simpa only [hEq] using grid_scale_le hη0pos hη0le hηbpos hηb2 hδη hδ0 hK'pos hLpos h45'
  -- define FB as region integral
  set Rhigh : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) := {z |
    0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
    z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧ 3 * z.1 < 1 ∧
    z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
    1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2 ∧
    ¬ (z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3)} with hRhigh
  have hRmeas : MeasurableSet Rhigh := by
    rw [hRhigh]
    simp only [Set.setOf_and]
    repeat' apply MeasurableSet.inter
    all_goals first
      | exact measurableSet_lt (by fun_prop) (by fun_prop)
      | exact measurableSet_le (by fun_prop) (by fun_prop)
      | have hlt : MeasurableSet {z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) |
            z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3} :=
          measurableSet_lt (by fun_prop) (by fun_prop)
        exact hlt.compl
  have hcubeR : ∀ z ∈ Rhigh, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro z hz
    rw [hRhigh] at hz
    simp only [Set.mem_setOf_eq] at hz
    rcases hz with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    exact leaf118_region_mem_cube ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let raw : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹
  let lam : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    @ite ℝ (z ∈ Rhigh) (Classical.propDecidable _) (raw z) 0
  have hintR : MeasureTheory.Integrable lam MeasureTheory.volume :=
    integrable_cube_piece Rhigh hRmeas hcubeR
  have hFBeq : FB = ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      @ite ℝ (z ∈ Rhigh) (Classical.propDecidable _)
        ((1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹) 0
      ∂MeasureTheory.volume := by
    change FB = ∫ z, lam z
    rw [hFBdef]
    have hFub := integrate_prod5 lam hintR
    rw [hFub]
    simp_rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t2
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t3
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t4
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t5
    simp only [lam, raw, hRhigh, Set.mem_setOf_eq, Prod.fst, Prod.snd]
    split_ifs <;> ring

  let a : ℕ → ℝ := fun k => (1 / 45 : ℝ) * ρ ^ k
  have ha_pos : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha_succ : ∀ k, a (k + 1) = ρ * a k := by
    intro k; dsimp [a]; rw [pow_succ]; ring
  have ha_mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij
    dsimp [a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le hij) (by norm_num)
  have ha_lt : ∀ i j, i < j → a i < a j := by
    intro i j hij
    dsimp [a]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρgt hij) (by norm_num)
  have haN : a N = 1 / 3 := by
    dsimp [a]; rw [hρN]; norm_num
  have ha_le3 : ∀ k < N, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [← haN]
    exact ha_mono (k + 1) N (Nat.succ_le_of_lt hk)
  let Thi : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
    a k1 + a k2 + 3 * a k3 < 1 ∧
    1 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) + 3 * a (k5 + 1) ∧
    2 / 3 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1)
  let GoodHi : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5 ∧
    a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1 ∧
    1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5 ∧
    2 / 3 ≤ a k1 + a k2 + a k3 + a k4
  have hbs1 : ∀ k1 k2 k3, a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) =
      ρ * (a k1 + a k2 + 3 * a k3) := by
    intro k1 k2 k3; rw [ha_succ k1, ha_succ k2, ha_succ k3]; ring
  have hbs2 : ∀ k1 k2 k3 k4 k5, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) +
      3 * a (k5 + 1) = ρ * (a k1 + a k2 + a k3 + a k4 + 3 * a k5) := by
    intro k1 k2 k3 k4 k5
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4, ha_succ k5]; ring
  have hbs3 : ∀ k1 k2 k3 k4, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) =
      ρ * (a k1 + a k2 + a k3 + a k4) := by
    intro k1 k2 k3 k4
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4]; ring
  have hTg : ∀ k1 k2 k3 k4 k5, GoodHi k1 k2 k3 k4 k5 → Thi k1 k2 k3 k4 k5 := by
    intro k1 k2 k3 k4 k5 h
    dsimp [GoodHi] at h
    rcases h with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    refine ⟨le_of_lt h12, le_of_lt h23, le_of_lt h34, le_of_lt h45, ?_, ?_, ?_⟩
    · have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
      rw [hbs1 k1 k2 k3] at hup
      nlinarith only [hup, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
        have := ha_pos k4; have := ha_pos k5; positivity
      rw [hbs2 k1 k2 k3 k4 k5]
      nlinarith only [hlo, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
        positivity
      have hS : (2 / 3 : ℝ) ≤ a k1 + a k2 + a k3 + a k4 := htop
      rw [hbs3 k1 k2 k3 k4]
      have h1 : ρ * (2 / 3 : ℝ) ≤ ρ * (a k1 + a k2 + a k3 + a k4) :=
        mul_le_mul_of_nonneg_left hS hρpos.le
      have h2 : (2 / 3 : ℝ) < ρ * (2 / 3 : ℝ) := by nlinarith [hρgt]
      linarith
  have hbox : ∀ k1 k2 k3 k4 k5, k1 < N → k2 < N → k3 < N → k4 < N → k5 < N →
      GoodHi k1 k2 k3 k4 k5 →
      ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) → z ∈ Rhigh := by
    intro k1 k2 k3 k4 k5 hk1 hk2 hk3 hk4 hk5 hG z hz
    dsimp [GoodHi] at hG
    rcases hG with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    dsimp [a] at hup hlo htop
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    rw [hRhigh]
    simp only [Set.mem_setOf_eq]
    have h12le : k2 + 1 ≤ k1 := Nat.succ_le_of_lt h12
    have h23le : k3 + 1 ≤ k2 := Nat.succ_le_of_lt h23
    have h34le : k4 + 1 ≤ k3 := Nat.succ_le_of_lt h34
    have h45le : k5 + 1 ≤ k4 := Nat.succ_le_of_lt h45
    have hpow1 : ρ ^ (k2 + 1) ≤ ρ ^ k1 := pow_le_pow_right₀ hρgt.le h12le
    have hpow2 : ρ ^ (k3 + 1) ≤ ρ ^ k2 := pow_le_pow_right₀ hρgt.le h23le
    have hpow3 : ρ ^ (k4 + 1) ≤ ρ ^ k3 := pow_le_pow_right₀ hρgt.le h34le
    have hpow4 : ρ ^ (k5 + 1) ≤ ρ ^ k4 := pow_le_pow_right₀ hρgt.le h45le
    have hc1 : (1/45:ℝ)*ρ^(k2+1) ≤ (1/45)*ρ^k1 := by gcongr
    have hc2 : (1/45:ℝ)*ρ^(k3+1) ≤ (1/45)*ρ^k2 := by gcongr
    have hc3 : (1/45:ℝ)*ρ^(k4+1) ≤ (1/45)*ρ^k3 := by gcongr
    have hc4 : (1/45:ℝ)*ρ^(k5+1) ≤ (1/45)*ρ^k4 := by gcongr
    have hk1le : (1/45:ℝ)*ρ^(k1+1) ≤ 1 / 3 := by
      simpa [a] using ha_le3 k1 hk1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ha5 : 0 < (1/45:ℝ)*ρ^k5 := by positivity
      linarith only [ha5, h5a]
    · linarith only [h5b, hc4, h4a]
    · linarith only [h4b, hc3, h3a]
    · linarith only [h3b, hc2, h2a]
    · linarith only [h2b, hc1, h1a]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, h2b, h3b, hup]
    · linarith only [h1a, h2a, h3a, h4a, h5a, hlo]
    · exact not_lt.mpr (by linarith only [h1a, h2a, h3a, h4a, htop])
  -- derive bad implication
  have hbad : ∀ k1 k2 k3 k4 k5, Thi k1 k2 k3 k4 k5 → ¬GoodHi k1 k2 k3 k4 k5 →
      ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
       (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
         a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
       (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
         a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
       (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
         ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) := by
    intro k1 k2 k3 k4 k5 hT hNG
    dsimp [Thi] at hT
    rcases hT with ⟨hk12,hk23,hk34,hk45,hupT,hloT,htopT⟩
    by_cases hstrict : k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5
    · rcases hstrict with ⟨hs12,hs23,hs34,hs45⟩
      by_cases hup : a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1
      · by_cases hlow : 1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5
        · by_cases htop : 2 / 3 ≤ a k1 + a k2 + a k3 + a k4
          · exfalso; apply hNG; dsimp [GoodHi]
            exact ⟨hs12,hs23,hs34,hs45,hup,hlow,htop⟩
          · right; right; left
            rw [hbs3 k1 k2 k3 k4] at htopT
            have htop' : (2 / 3 : ℝ) < ρ * (a k1 + a k2 + a k3 + a k4) := htopT
            have hS : a k1 + (a k2 + a k3 + a k4) < 2 / 3 := by linarith
            refine ⟨?_, le_of_lt hS⟩
            rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ρ)]
            nlinarith only [htop']
        · right; left
          have hlt : a k1 + a k2 + a k3 + a k4 + 3 * a k5 < 1 := lt_of_not_ge hlow
          have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
            have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
            have := ha_pos k4; have := ha_pos k5; positivity
          rw [hbs2 k1 k2 k3 k4 k5] at hloT
          constructor
          · rw [div_lt_iff₀ hρpos]; nlinarith only [hloT]
          · simpa only [add_assoc] using le_of_lt hlt
      · left
        have hgt : 1 < a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) := lt_of_not_ge hup
        have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
          have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
        rw [hbs1 k1 k2 k3] at hgt
        constructor
        · rw [div_lt_iff₀ hρpos]; nlinarith only [hgt]
        · simpa only [add_assoc] using le_of_lt hupT
    · right; right; right
      exact ⟨hk12,hk23,hk34,hk45,hstrict⟩
  have hbin_sum_le : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Thi k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      ≤ FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    have h := bin_sum_le_region N ρ hρgt hδρlt hρN Rhigh hRmeas FB hFBeq hcubeR
      Thi GoodHi hTg hbox hbad
    simpa only [a, ite_to_propDec] using h

  -- normalized sum bound
  let Qhi : Finset ℕ → Prop := fun T =>
    ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  have hchain_raw := chain_sum_le_normalized D PP hPP g hg Qhi
  have hchain : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Qhi T),
        ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) *
        (∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
                Qhi {a, b, c, d} then
              x a * x b * x c * x d else 0) := by
    simpa only [Qhi, x, W, ite_to_propDec] using hchain_raw
  let PPgood : Finset ℕ := PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
    Real.log p / L < 1 / 3)
  let binOf : ℕ → ℕ := fun p : ℕ =>
    if h : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 then
      Classical.choose (exists_binIndex N ρ hρgt hρN h.1 h.2)
    else 0
  have hbin_prop : ∀ p ∈ PPgood, binOf p < N ∧ a (binOf p) ≤ Real.log p / L ∧
      Real.log p / L < a (binOf p + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hd : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 := hp'.2
    have hspec := Classical.choose_spec (exists_binIndex N ρ hρgt hρN hd.1 hd.2)
    simpa only [binOf, a, dif_pos hd] using hspec
  have hbin_mem : ∀ p ∈ PPgood, binOf p ∈ Finset.range N := fun p hp =>
    Finset.mem_range.mpr (hbin_prop p hp).1
  have hx_nonneg : ∀ p ∈ PP, 0 ≤ x p := by
    intro p hp
    have := hg p hp
    have hpos : 0 ≤ 1 - g p := by linarith only [this.2]
    exact div_nonneg this.1 (by linarith only [this.2])
  have hW_pos : ∀ q, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := hg p (Finset.mem_filter.mp hp).1; linarith only [this.2])
  have hWinv_nonneg : ∀ q, 0 ≤ (W q)⁻¹ := fun q => inv_nonneg.mpr (hW_pos q).le
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q a b c d =>
    q ∈ PP ∧ a ∈ PP ∧ b ∈ PP ∧ c ∈ PP ∧ d ∈ PP ∧ q < a ∧ a < b ∧ b < c ∧ c < d ∧
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
    D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
    Qhi {a, b, c, d}
  have hP_good : ∀ q u v w zz, P q u v w zz →
      q ∈ PPgood ∧ u ∈ PPgood ∧ v ∈ PPgood ∧ w ∈ PPgood ∧ zz ∈ PPgood ∧
      Thi (binOf zz) (binOf w) (binOf v) (binOf u) (binOf q) := by
    intro q u v w zz hP
    dsimp [P] at hP
    rcases hP with ⟨hq,ha,hb,hc,hd,hqa,hab,hbc,hcd,hross,hle,hQ⟩
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP q hq).1.two_le
    have ha0N : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP u ha).1.two_le
    have hb0N : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP v hb).1.two_le
    have hc0N : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP w hc).1.two_le
    have hd0N : 0 < zz := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP zz hd).1.two_le
    have hq0R : (0:ℝ) < q := by exact_mod_cast hq0
    have ha0R : (0:ℝ) < u := by exact_mod_cast ha0N
    have hb0R : (0:ℝ) < v := by exact_mod_cast hb0N
    have hc0R : (0:ℝ) < w := by exact_mod_cast hc0N
    have hd0R : (0:ℝ) < zz := by exact_mod_cast hd0N
    have htb := valid118_t_bounds D hD1 hPP hq ha hb hc hd hqa hab hbc hcd hross hle
    dsimp only at htb
    rcases htb with ⟨hq1,hq2,ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2⟩
    have hqgood : q ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hq, hq1, hq2⟩
    have hagood : u ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨ha, ha1, ha2⟩
    have hbgood : v ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hb, hb1, hb2⟩
    have hcgood : w ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hc, hc1, hc2⟩
    have hdgood : zz ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hd, hd1, hd2⟩
    have hQlog : 2 / 3 ≤ Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hQ'' : D ^ ((2 : ℝ) / 3) ≤ ((∏ p ∈ ({u, v, w, zz} : Finset ℕ), p : ℕ) : ℝ) :=
        not_lt.mp hQ
      rw [prod_card_four_cast u v w zz hab hbc hcd] at hQ''
      have hlogle : Real.log (D ^ ((2 : ℝ) / 3)) ≤
          Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) :=
        Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hQ''
      have hlogprod : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) =
          Real.log u + Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (mul_ne_zero hu0 hv0) hw0) hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0]
      rw [hlogprod, Real.log_rpow hDpos] at hlogle
      have hge : 2 / 3 ≤ (Real.log u + Real.log v + Real.log w + Real.log zz) / L := by
        rw [le_div_iff₀ hLpos]; linarith only [hlogle, hLpos]
      have heq : (Real.log u + Real.log v + Real.log w + Real.log zz) / L =
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by ring
      linarith only [hge, heq]
    have hbd := hbin_prop zz hdgood
    have hbc := hbin_prop w hcgood
    have hbb := hbin_prop v hbgood
    have hba := hbin_prop u hagood
    have hbq := hbin_prop q hqgood
    obtain ⟨hbdN, hbda, hbdb⟩ := hbd
    obtain ⟨hbcN, hbca, hbcb⟩ := hbc
    obtain ⟨hbbN, hbba, hbbb⟩ := hbb
    obtain ⟨hbaN, hbaa, hbab⟩ := hba
    obtain ⟨hbqN, hbqa, hbqb⟩ := hbq
    have hord1 : binOf zz ≥ binOf w := by
      by_contra hlt
      have hlt' : binOf zz < binOf w := Nat.lt_of_not_le hlt
      have h2 : Real.log w / L < a (binOf w + 1) := hbcb
      have h3 : a (binOf w) ≤ Real.log w / L := hbca
      have h4 : a (binOf zz + 1) ≤ a (binOf w) := ha_mono _ _ (Nat.succ_le_of_lt hlt')
      have h5 : Real.log zz / L < a (binOf zz + 1) := hbdb
      have h6 : Real.log w / L < Real.log zz / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hc0R (by exact_mod_cast hcd)
      linarith only [h3, h4, h5, h6]
    have hord2 : binOf w ≥ binOf v := by
      by_contra hlt
      have hle : binOf w < binOf v := Nat.lt_of_not_le hlt
      have h2 : Real.log v / L < a (binOf v + 1) := hbbb
      have h3 : Real.log w / L < a (binOf w + 1) := hbcb
      have h4 : a (binOf w + 1) ≤ a (binOf v) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf v) ≤ Real.log v / L := hbba
      have h6 : Real.log v / L < Real.log w / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hb0R (by exact_mod_cast hbc)
      linarith only [h3, h4, h5, h6]
    have hord3 : binOf v ≥ binOf u := by
      by_contra hlt
      have hle : binOf v < binOf u := Nat.lt_of_not_le hlt
      have h2 : Real.log u / L < a (binOf u + 1) := hbab
      have h3 : Real.log v / L < a (binOf v + 1) := hbbb
      have h4 : a (binOf v + 1) ≤ a (binOf u) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf u) ≤ Real.log u / L := hbaa
      have h6 : Real.log u / L < Real.log v / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log ha0R (by exact_mod_cast hab)
      linarith only [h3, h4, h5, h6]
    have hord4 : binOf u ≥ binOf q := by
      by_contra hlt
      have hle : binOf u < binOf q := Nat.lt_of_not_le hlt
      have h2 : Real.log q / L < a (binOf q + 1) := hbqb
      have h3 : Real.log u / L < a (binOf u + 1) := hbab
      have h4 : a (binOf u + 1) ≤ a (binOf q) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf q) ≤ Real.log q / L := hbqa
      have h6 : Real.log q / L < Real.log u / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hq0R (by exact_mod_cast hqa)
      linarith only [h3, h4, h5, h6]
    have hR := (rosserUpper118TwoI_card_four D u v w zz hab hbc hcd).mp hross
    have hlogd3 : 3 * (Real.log zz / L) < 1 := by
      have h := Real.log_lt_log (pow_pos hd0R 3) hR.1
      rw [Real.log_pow] at h
      have h' : (3 : ℝ) * Real.log zz < L := by simpa using h
      rw [mul_div_assoc', div_lt_one hLpos]; exact h'
    have hlogb3 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) < 1 := by
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hpos : (0 : ℝ) < (v : ℝ)^3 * (w : ℝ) * (zz : ℝ) :=
        mul_pos (mul_pos (pow_pos hb0R 3) hc0R) hd0R
      have h := Real.log_lt_log hpos hR.2
      have e : Real.log ((v : ℝ)^3 * (w : ℝ) * (zz : ℝ)) =
          3 * Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 hv0) hw0) hz0,
          Real.log_mul (pow_ne_zero 3 hv0) hw0, Real.log_pow]
        try ring
      rw [e] at h
      have h' : 3 * Real.log v + Real.log w + Real.log zz < L := h
      have e2 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) =
          (3 * Real.log v + Real.log w + Real.log zz) / L := by ring
      rw [e2, div_lt_one hLpos]; simpa only [one_mul] using h'
    have hloglow : 1 ≤ Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L +
        3 * (Real.log q / L) := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0R
      rw [prod_card_four_cast u v w zz hab hbc hcd] at hle
      have h := Real.log_le_log hDpos hle
      have huvw : ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hu0 hv0) hw0
      have huvwz : ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) ≠ 0 :=
        mul_ne_zero huvw hz0
      have hq3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hq0'
      have e : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ) * (q : ℝ)^3) =
          Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := by
        rw [Real.log_mul huvwz hq3, Real.log_mul huvw hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0,
          Real.log_pow]
        try ring
      rw [e] at h
      have h' : L ≤ Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := h
      have e2 : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) =
          (Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q) / L := by ring
      rw [e2, le_div_iff₀ hLpos]; simpa only [one_mul] using h'
    have hda := hbda; have hca := hbca; have hbaa' := hbba; have haa := hbaa; have hqa := hbqa
    refine ⟨hqgood, hagood, hbgood, hcgood, hdgood, ?_⟩
    dsimp [Thi]
    refine ⟨hord1, hord2, hord3, hord4, ?_, ?_, ?_⟩
    · have hsum1 : a (binOf zz) + a (binOf w) + 3 * a (binOf v) ≤
          Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) := by
        linarith only [hbda, hbca, hbba]
      linarith only [hsum1, hlogb3]
    · have hsum2 : 1 < a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
        have hdb := hbdb; have hcb := hbcb; have hbb' := hbbb; have hab' := hbab; have hqb := hbqb
        have hle1 : a (binOf w + 1) ≤ a (binOf zz + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord1)
        have hle2 : a (binOf v + 1) ≤ a (binOf w + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord2)
        have hle3 : a (binOf u + 1) ≤ a (binOf v + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord3)
        have hle4 : a (binOf q + 1) ≤ a (binOf u + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord4)
        -- use t lower bound and t_i < a(bin+1)
        have ht : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) <
            a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
          nlinarith only [hbdb, hbcb, hbbb, hbab, hbqb]
        linarith only [ht, hloglow]
      exact hsum2
    · have hsum3 : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L <
          a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) := by
        nlinarith only [hbdb, hbcb, hbbb, hbab]
      linarith only [hsum3, hQlog]

  -- restrict normalized sum to PPgood and apply five_sum_le_bin_sum
  let NS : ℝ := ∑ q ∈ PP, x q * (W q)⁻¹ *
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
            Qhi {a, b, c, d} then
          x a * x b * x c * x d else 0
  have hsum_restrict : ∀ (F : ℕ → ℝ), (∀ p ∈ PP, p ∉ PPgood → F p = 0) →
      ∑ p ∈ PP, F p = ∑ p ∈ PPgood, F p := by
    intro F hF
    have hfilter : PP.filter (fun p => p ∈ PPgood) = PPgood := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hp⟩; exact hp
      · intro hp
        have hp' := hp
        simp only [PPgood, Finset.mem_filter] at hp'
        exact ⟨hp'.1, hp⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p hp
    by_cases h : p ∈ PPgood
    · simp [h]
    · simp [h, hF p hp h]
  have hPzero : ∀ q a b c d, P q a b c d → q ∈ PPgood ∧ a ∈ PPgood ∧ b ∈ PPgood ∧ c ∈ PPgood ∧ d ∈ PPgood := by
    intro q a b c d hP
    exact ⟨(hP_good q a b c d hP).1, (hP_good q a b c d hP).2.1, (hP_good q a b c d hP).2.2.1,
      (hP_good q a b c d hP).2.2.2.1, (hP_good q a b c d hP).2.2.2.2.1⟩
  have hNSrew : NS = ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
      if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    dsimp only [NS]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a ha
    by_cases hqa : q < a
    · simp only [hqa, if_true]
      apply Finset.sum_congr rfl; intro b hb
      apply Finset.sum_congr rfl; intro c hc
      apply Finset.sum_congr rfl; intro d hd
      by_cases hcond : a < b ∧ b < c ∧ c < d ∧
          rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
          Qhi {a, b, c, d}
      · rw [if_pos hcond]
        have hP : P q a b c d := by
          simp only [P]
          exact ⟨hq, ha, hb, hc, hd, hqa, hcond.1, hcond.2.1, hcond.2.2.1,
            hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        rw [if_pos hP]
      · rw [if_neg hcond]
        have hP : ¬ P q a b c d := by
          intro hP
          apply hcond
          simp only [P] at hP
          exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
            hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2⟩
        rw [if_neg hP]
    · simp only [hqa, if_false]
      symm
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      rw [if_neg]
      intro hP
      exact hqa hP.2.2.2.2.2.1
  have hNS_le_good : NS ≤ ∑ q ∈ PPgood, ∑ a ∈ PPgood, ∑ b ∈ PPgood,
      ∑ c ∈ PPgood, ∑ d ∈ PPgood,
        if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    rw [hNSrew]
    have h1 : ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ q ∈ PPgood, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro q hq hqnot
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hqnot (hPzero q a b c d hP).1
      simp [this]
    rw [h1]
    apply Finset.sum_le_sum; intro q hq
    have h2 : ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ a ∈ PPgood, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro a ha hanot
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hanot (hPzero q a b c d hP).2.1
      simp [this]
    rw [h2]
    apply Finset.sum_le_sum; intro a ha
    have h3 : ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ b ∈ PPgood, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro b hb hbnot
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hbnot (hPzero q a b c d hP).2.2.1
      simp [this]
    rw [h3]
    apply Finset.sum_le_sum; intro b hb
    have h4 : ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ c ∈ PPgood, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro c hc hcnot
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hcnot (hPzero q a b c d hP).2.2.2.1
      simp [this]
    rw [h4]
    apply Finset.sum_le_sum; intro c hc
    have h5 : ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ d ∈ PPgood,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro d hd hdnot
      have : ¬ P q a b c d := fun hP => hdnot (hPzero q a b c d hP).2.2.2.2
      simp [this]
    rw [h5]
  have hfive := five_sum_le_bin_sum N PPgood binOf hbin_mem
    (fun p => x p) (fun p => x p) (fun p => x p) (fun p => x p)
    (fun q => x q * (W q)⁻¹)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp hq).1) (hWinv_nonneg q))
    P Thi (fun q a b c d hP => (hP_good q a b c d hP).2.2.2.2.2)
  have hprodcomm : ∀ q a b c d : ℕ,
      (x q * (W q)⁻¹) * (x a * x b * x c * x d) =
        (x q * (W q)⁻¹) * x a * x b * x c * x d := by
      intro q a b c d
      simp only [mul_assoc]
  simp_rw [hprodcomm] at hNS_le_good
  have hNS_bin : NS ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Thi k1 k2 k3 k4 k5 then
          (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
          (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
          (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
          (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
          (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0 := by
    refine hNS_le_good.trans ?_
    -- hfive has weight order W5 q * W4 a * W3 b * W2 c * W1 d = (x q/Wq)*x a*x b*x c*x d
    simpa only [P, mul_assoc, ite_to_propDec] using hfive
  -- bound bin masses
  let U : ℕ → ℝ := fun k => (1 + ηb) * Real.log ρ
  let U5 : ℕ → ℝ := fun k => ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k
  have hU_nonneg : ∀ k, 0 ≤ U k := by
    intro k; dsimp [U]
    exact mul_nonneg (by linarith only [hηbpos]) (Real.log_nonneg hρgt.le)
  have hU5_nonneg : ∀ k, 0 ≤ U5 k := by
    intro k; dsimp [U5]
    have hA : 0 ≤ 1 / (2 * a k) :=
      div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
    have hB : 0 ≤ 1 + K / (a k * L) :=
      add_nonneg (by norm_num) (div_nonneg hK.le (le_of_lt (mul_pos (ha_pos k) hLpos)))
    exact mul_nonneg (mul_nonneg hA hB) (hU_nonneg k)
  have hfilt_bin : ∀ k < N,
      PPgood.filter (fun p => binOf p = k) =
        PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)) := by
    intro k hk
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpG, hbk⟩
      have hpG' := hpG
      rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
        Real.log p / L < 1 / 3) from rfl, Finset.mem_filter] at hpG'
      have hbp := hbin_prop p hpG
      refine ⟨hpG'.1, ?_, ?_⟩
      · rw [← hbk]; exact hbp.2.1
      · rw [← hbk]; exact hbp.2.2
    · rintro ⟨hpPP, hp1, hp2⟩
      have hpow1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρgt.le
      have hbase : (1 / 45 : ℝ) ≤ (1 / 45) * ρ ^ k := by nlinarith only [hpow1]
      have hp1' : (1 / 45 : ℝ) ≤ Real.log p / L := le_trans hbase hp1
      have hp2' : Real.log p / L < 1 / 3 := by
        have hlt : Real.log p / L < a (k + 1) := by simpa [a] using hp2
        exact lt_of_lt_of_le hlt (ha_le3 k hk)
      have hpG : p ∈ PPgood := by
        rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
          Real.log p / L < 1 / 3) from rfl, Finset.mem_filter]
        exact ⟨hpPP, hp1', hp2'⟩
      have hbp := hbin_prop p hpG
      refine ⟨hpG, ?_⟩
      apply binIndex_unique ρ hρgt
      · exact ⟨by simpa [a] using hbp.2.1, by simpa [a] using hbp.2.2⟩
      · exact ⟨hp1, hp2⟩
  have hM_le : ∀ k < N,
      (∑ p ∈ PPgood.filter (fun p => binOf p = k), x p) ≤ U k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hb := bin_mass_le hK (le_trans (by norm_num : (2:ℝ)^45 ≤ (2:ℝ)^45) hD45) hρgt hηbpos
      hPP hg hA k (le_trans (by simpa [a] using ha_le3 k hk) (by norm_num : (1/3:ℝ) ≤ 1/3)) hsmall
    simpa [U, x] using hb
  have hMq_le : ∀ k < N,
      (∑ q ∈ PPgood.filter (fun p => binOf p = k), x q * (W q)⁻¹) ≤ U5 k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hsumM := hM_le k hk
    rw [hfilt] at hsumM
    have hterm : ∀ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
        x q * (W q)⁻¹ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := by
      intro q hq
      have hqPP := (Finset.mem_filter.mp hq).1
      have hqbin := (Finset.mem_filter.mp hq).2
      have hxq := hx_nonneg q hqPP
      have hinv := inv_window_log_div_le hK hD1 hPP hg hA hqPP
      have htq : (1 / 45 : ℝ) * ρ ^ k ≤ Real.log q / L := by simpa [a] using hqbin.1
      have htqpos : 0 < Real.log q / L := by
        have hpa : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
        linarith only [htq, hpa]
      have h1 : (1 / (2 * (Real.log q / L))) ≤ (1 / (2 * a k)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [one_mul, a, mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 2))
      have h2 : 1 + K / ((Real.log q / L) * L) ≤ 1 + K / (a k * L) := by
        have hden1 : 0 < (Real.log q / L) * L := by positivity
        have hden2 : 0 < a k * L := by have := ha_pos k; positivity
        have hle : a k ≤ Real.log q / L := by simpa [a] using htq
        have hdiv : K / ((Real.log q / L) * L) ≤ K / (a k * L) :=
          div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hle, hLpos])
        linarith only [hdiv]
      have hprodnonneg : 0 ≤ (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) := by positivity
      have hadd : (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) ≤
          (1 / (2 * a k)) * (1 + K / (a k * L)) := by
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc x q * (W q)⁻¹ ≤ x q * ((1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L))) := by
            exact mul_le_mul_of_nonneg_left hinv hxq
        _ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) :=
            mul_le_mul_of_nonneg_left hadd hxq
    calc (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q * (W q)⁻¹)
        ≤ ∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
            x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := Finset.sum_le_sum hterm
      _ = ((1 / (2 * a k)) * (1 + K / (a k * L))) *
            (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
              Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        exact mul_comm (x q) ((1 / (2 * a k)) * (1 + K / (a k * L)))
      _ ≤ ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k := by
            apply mul_le_mul_of_nonneg_left hsumM
            have := ha_pos k; positivity
      _ = U5 k := rfl

  have hbin_sum_le2 : NS ≤ (1 + η0) *
      (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
    let BI : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
    have hBI_nonneg : ∀ k, 0 ≤ BI k := by
      intro k
      have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
      have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
        have hApos : 0 < (1 / 45 : ℝ) * ρ ^ k := by
          exact mul_pos (by norm_num) (pow_pos hρpos k)
        have hAB : (1 / 45 : ℝ) * ρ ^ k ≤ (1 / 45 : ℝ) * ρ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le (Nat.le_succ k)) (by norm_num)
        exact inv_anti₀ hApos hAB
      dsimp [BI]
      exact mul_nonneg (mul_nonneg (by norm_num) hlog4) (sub_nonneg.mpr hle)
    have hscalepoint : ∀ k < N,
        U k * U k * U k * U k * U5 k ≤ (1 + η0) * BI k := by
      intro k hk
      have hak : 0 < a k := ha_pos k
      have hratio : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρpos
      have hC5 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := by
        have h1ρ : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
        rw [h1ρ, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < ρ - 1)]
        nlinarith only [hρle, hratio, hρgt]
      have hKrel : K / (a k * L) ≤ 45 * K / L := by
        have hage : (1 / 45 : ℝ) ≤ a k := by dsimp [a]; exact ha_mono 0 k (Nat.zero_le k) |> fun h => by simpa [a] using h
        have hden1 : 0 < a k * L := by have := ha_pos k; positivity
        have hden2 : 0 < (1/45 : ℝ) * L := by positivity
        calc K / (a k * L) ≤ K / ((1 / 45 : ℝ) * L) :=
              div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hage, hLpos])
          _ = 45 * K / L := by field_simp
      have hfac : U k * U k * U k * U k * U5 k =
          (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) := by
        dsimp [U, U5]; field_simp [hak.ne']
      rw [hfac]
      have hBIeq : BI k = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) := by
        dsimp [BI, a]
        have hk2 : (1 / 45 : ℝ) * ρ ^ (k + 1) = ρ * ((1 / 45 : ℝ) * ρ ^ k) := by rw [pow_succ]; ring
        rw [hk2]
        have hne : ((1 / 45 : ℝ) * ρ ^ k) ≠ 0 := by positivity
        field_simp [hne]
      rw [hBIeq]
      have hlogpos : 0 < Real.log ρ := Real.log_pos hρgt
      have hprod_nonneg : 0 ≤ (1 + η0) := by linarith only [hη0pos]
      have hBInn := hBI_nonneg k
      have hstep : (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) ≤
          ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
            ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
        have h1 : 1 + K / (a k * L) ≤ 1 + ηb := by linarith only [hKrel, h45K]
        have h2 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := hC5
        have hkpos : 0 < a k := hak
        have hdenpos : 0 < a k * (1 - 1 / ρ) := by
          have : 0 < 1 - 1 / ρ := by
            rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
          positivity
        calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
            = ((1 + ηb) ^ 5 * (1 + K / (a k * L))) *
                ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by ring
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by
                have hLL : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) := by positivity
                have hRL : 0 ≤ Real.log ρ := hlogpos.le
                gcongr
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) *
                ((1 - 1 / ρ) * (1 + δ)) := by
                have hposden : 0 < 1 - 1 / ρ := by
                  rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
                have hA' : Real.log ρ ≤ (1 - 1 / ρ) * (1 + δ) := by
                  calc Real.log ρ = (1 - 1 / ρ) * (Real.log ρ / (1 - 1 / ρ)) :=
                        (mul_div_cancel₀ (Real.log ρ) hposden.ne').symm
                    _ ≤ (1 - 1 / ρ) * (1 + δ) := mul_le_mul_of_nonneg_left h2 hposden.le
                have hB : 0 ≤ (1 + ηb) ^ 5 * (1 + ηb) * ((Real.log ρ) ^ 4 / (2 * a k)) := by
                  have h1 : 0 ≤ (1 + ηb) ^ 5 := pow_nonneg (by linarith only [hηbpos]) 5
                  have h2 : 0 ≤ (1 + ηb) := by linarith only [hηbpos]
                  have h3 : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) :=
                    div_nonneg (pow_nonneg hlogpos.le 4)
                      (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
                  exact mul_nonneg (mul_nonneg h1 h2) h3
                exact mul_le_mul_of_nonneg_left hA' hB
          _ = ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
                ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by ring
      calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
          ≤ ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
              ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := hstep
        _ ≤ (1 + η0) * ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
            have hle : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := hscale
            have hR1 : 0 ≤ (1 / a k) := by
              exact div_nonneg (by norm_num) (ha_pos k).le
            have hR2 : 0 ≤ 1 - 1 / ρ := by
              rw [sub_nonneg]; exact (div_le_one hρpos).mpr hρgt.le
            have hR : 0 ≤ (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) :=
              mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlogpos.le 4))
                (mul_nonneg hR1 hR2)
            exact mul_le_mul_of_nonneg_right hle hR
    have hstep_sum : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Thi k1 k2 k3 k4 k5 then
            (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0)
        ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Thi k1 k2 k3 k4 k5 then (1 + η0) * BI k5 else 0 := by
      apply Finset.sum_le_sum; intro k1 hk1
      apply Finset.sum_le_sum; intro k2 hk2
      apply Finset.sum_le_sum; intro k3 hk3
      apply Finset.sum_le_sum; intro k4 hk4
      apply Finset.sum_le_sum; intro k5 hk5
      rw [Finset.mem_range] at hk1 hk2 hk3 hk4 hk5
      by_cases hT : Thi k1 k2 k3 k4 k5
      · rw [if_pos hT, if_pos hT]
        have hm1 := hM_le k1 hk1; have hm2 := hM_le k2 hk2
        have hm3 := hM_le k3 hk3; have hm4 := hM_le k4 hk4
        have hm5 := hMq_le k5 hk5
        have hp1 : 0 ≤ U k1 := hU_nonneg k1
        have hp2 : 0 ≤ U k2 := hU_nonneg k2
        have hp3 : 0 ≤ U k3 := hU_nonneg k3
        have hp4 : 0 ≤ U k4 := hU_nonneg k4
        have hp5 : 0 ≤ U5 k5 := hU5_nonneg k5
        have s1 : 0 ≤ (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s2 : 0 ≤ (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s3 : 0 ≤ (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s4 : 0 ≤ (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s5 : 0 ≤ (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) := Finset.sum_nonneg (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (hWinv_nonneg q))
        have hprodlev : (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹)
            ≤ U k1 * U k2 * U k3 * U k4 * U5 k5 := by
          have h12 := mul_le_mul hm1 hm2 s2 (le_trans s1 hm1)
          have h123 := mul_le_mul h12 hm3 s3 (mul_nonneg hp1 hp2)
          have h1234 := mul_le_mul h123 hm4 s4 (mul_nonneg (mul_nonneg hp1 hp2) hp3)
          have h12345 := mul_le_mul h1234 hm5 s5
            (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4)
          simpa only [mul_assoc] using h12345
        have hsc := hscalepoint k5 hk5
        exact hprodlev.trans hsc
      · rw [if_neg hT, if_neg hT]
    calc NS ≤ _ := hNS_bin
      _ ≤ _ := hstep_sum
      _ = (1 + η0) * ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if Thi k1 k2 k3 k4 k5 then BI k5 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k1 hk1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k2 hk2
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k3 hk3
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k4 hk4
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k5 hk5
          by_cases hT : Thi k1 k2 k3 k4 k5
          · rw [if_pos hT, if_pos hT]
          · rw [if_neg hT, if_neg hT]; ring
      _ ≤ (1 + η0) * (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by linarith only [hη0pos])
          simpa only [BI] using hbin_sum_le
  have hgrid_le : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
    have hlog15pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    have hlogρpos : 0 < Real.log ρ := Real.log_pos hρgt
    have hpow : (Real.log ρ) ^ 4 = (Real.log 15) ^ 4 / (N : ℝ) ^ 4 := by
      rw [hlogρ, div_pow]
    have hNge' : 2 * Real.log 15 / δ ≤ (N : ℝ) := hNge
    have h1 : (N : ℝ) ^ 3 * (Real.log ρ) ^ 4 ≤ (Real.log 15) ^ 3 * δ / 2 := by
      rw [hpow]
      field_simp [hNpos.ne']
      have hposδ : 0 < δ := hδpos
      have hmul := (div_le_iff₀ hposδ).mp hNge'
      nlinarith only [hmul, hlog15pos, hNpos, hδpos]
    have h2 : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
        148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
      calc 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)
          = 148 * 21 * ((N : ℝ) ^ 3 * (Real.log ρ) ^ 4) := by ring
        _ ≤ 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) ≤ Cgrid * δ := by
      dsimp [Cgrid]
      have hlog15nn : 0 ≤ Real.log 15 := (Real.log_pos (by norm_num : (1:ℝ) < 15)).le
      have hlog153 : 0 ≤ (Real.log 15) ^ 3 := by positivity
      have hδnn : 0 ≤ δ := le_of_lt hδpos
      nlinarith only [hlog153, hδnn]
    linarith only [h2, h3, hCgridδ]
  have hNS_final : NS ≤ FB + ε / 4 := by
    have h := hbin_sum_le2
    have hgrid : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
      have h148 : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
          148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have hnonneg : 0 ≤ (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        nlinarith only [hnonneg]
      linarith only [hgrid_le, h148]
    have heq : (1 + η0) * (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ FB + ε / 4 := by
      have h1 : η0 * FB ≤ ε / 256 := le_trans (mul_le_mul_of_nonneg_left (le_abs_self FB) (le_of_lt hη0pos)) hη0FA
      have h2 : η0 * (142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ ε / 256 := by
        have hnonneg : 0 ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        have hle : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := hgrid
        nlinarith only [hη0le, hnonneg, hε, hle, hη0pos]
      linarith only [h1, h2, hgrid, hη0pos, hε]
    exact h.trans heq
  have hV_nonneg : 0 ≤ ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := hg p hp; linarith only [this.2])
  calc (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * NS := by
        simpa only [NS, Qhi] using hchain
    _ ≤ (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) :=
        mul_le_mul_of_nonneg_left hNS_final hV_nonneg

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
