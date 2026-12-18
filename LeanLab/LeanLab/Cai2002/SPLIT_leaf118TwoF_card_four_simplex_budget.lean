import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_four_half
import LeanLab.ChenExplicit.GammaBounds

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: the lower outer-variable piece, for `1/7 < t1 ≤ 1/5`, of the fivefold simplex integral is at most `1/100`. -/
theorem leaf118TwoF_card_four_simplex_piece_one :
    (∫ t1 in Set.Ioc (1 / 7) (1 / 5),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 1 / 100 := by
  sorry

open Classical in
/-- LEAF: the middle outer-variable piece, for `1/5 < t1 ≤ 1/4`, of the fivefold simplex integral is at most `3/100`. -/
theorem leaf118TwoF_card_four_simplex_piece_two :
    (∫ t1 in Set.Ioc (1 / 5) (1 / 4),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 3 / 100 := by
  sorry

open Classical in
/-- LEAF: the upper outer-variable piece, for `1/4 < t1 ≤ 1/3`, of the fivefold simplex integral is at most `11/100`. -/
theorem leaf118TwoF_card_four_simplex_piece_three :
    (∫ t1 in Set.Ioc (1 / 4) (1 / 3),
        ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
          if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) ≤ 11 / 100 := by
  sorry

open Classical in
/-- LEAF: the numerical estimate `exp(gamma) - 3/2 - 1/8 ≥ 3/20`, written as `3/40 ≤ (exp(gamma) - 3/2 - 1/8)/2`. -/
theorem leaf118TwoF_card_four_simplex_exp_gamma :
    3 / 40 ≤ (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 := by
  have hglo := LeanLab.ChenExplicit.Gamma.gamma_gt
  have hlo := Real.sum_le_exp_of_nonneg (x := (0.5772 : ℝ)) (by norm_num) 8
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hlo
  norm_num at hlo
  have hlow : Real.exp (0.5772 : ℝ) < Real.exp Real.eulerMascheroniConstant :=
    Real.exp_lt_exp.mpr (by linarith)
  norm_num at hlow ⊢
  linarith

private lemma integral_Ioc_le_sum_three (G : ℝ → ℝ) (hG : ∀ t1, 0 ≤ G t1)
    {a0 a1 a2 a3 : ℝ} (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) :
    (∫ t1 in Set.Ioc a0 a3, G t1) ≤
      (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
        (∫ t1 in Set.Ioc a2 a3, G t1) := by
  have h13 : a1 ≤ a3 := le_trans h12 h23
  by_cases h : MeasureTheory.IntegrableOn G (Set.Ioc a0 a3) MeasureTheory.volume
  · have h01s : Set.Ioc a0 a1 ⊆ Set.Ioc a0 a3 := fun x hx => ⟨hx.1, le_trans hx.2 h13⟩
    have h13s : Set.Ioc a1 a3 ⊆ Set.Ioc a0 a3 := fun x hx => ⟨lt_of_le_of_lt h01 hx.1, hx.2⟩
    have h12s : Set.Ioc a1 a2 ⊆ Set.Ioc a0 a3 :=
      fun x hx => ⟨lt_of_le_of_lt h01 hx.1, le_trans hx.2 h23⟩
    have h23s : Set.Ioc a2 a3 ⊆ Set.Ioc a0 a3 :=
      fun x hx => ⟨lt_of_le_of_lt (le_trans h01 h12) hx.1, hx.2⟩
    have hi01 : MeasureTheory.IntegrableOn G (Set.Ioc a0 a1) MeasureTheory.volume := h.mono_set h01s
    have hi13 : MeasureTheory.IntegrableOn G (Set.Ioc a1 a3) MeasureTheory.volume := h.mono_set h13s
    have hi12 : MeasureTheory.IntegrableOn G (Set.Ioc a1 a2) MeasureTheory.volume := h.mono_set h12s
    have hi23 : MeasureTheory.IntegrableOn G (Set.Ioc a2 a3) MeasureTheory.volume := h.mono_set h23s
    have hd1 : Disjoint (Set.Ioc a0 a1) (Set.Ioc a1 a3) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge hx.2) hx'.1
    have hd2 : Disjoint (Set.Ioc a1 a2) (Set.Ioc a2 a3) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      exact (not_lt_of_ge hx.2) hx'.1
    have heq : (∫ t1 in Set.Ioc a0 a3, G t1) =
        (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
          (∫ t1 in Set.Ioc a2 a3, G t1) := by
      calc (∫ t1 in Set.Ioc a0 a3, G t1)
          = ∫ t1 in Set.Ioc a0 a1 ∪ Set.Ioc a1 a3, G t1 := by
              rw [Set.Ioc_union_Ioc_eq_Ioc h01 h13]
        _ = (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a3, G t1) :=
              MeasureTheory.setIntegral_union hd1 measurableSet_Ioc hi01 hi13
        _ = (∫ t1 in Set.Ioc a0 a1, G t1) + (∫ t1 in Set.Ioc a1 a2, G t1) +
              (∫ t1 in Set.Ioc a2 a3, G t1) := by
              rw [← Set.Ioc_union_Ioc_eq_Ioc h12 h23,
                MeasureTheory.setIntegral_union hd2 measurableSet_Ioc hi12 hi23]
              ring
    exact le_of_eq heq
  · rw [MeasureTheory.integral_undef h]
    exact add_nonneg (add_nonneg (MeasureTheory.integral_nonneg (fun t1 => hG t1))
      (MeasureTheory.integral_nonneg (fun t1 => hG t1)))
      (MeasureTheory.integral_nonneg (fun t1 => hG t1))

open Classical in
theorem leaf118TwoF_card_four_simplex_budget_split :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    F ≤ (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 := by
  dsimp only
  let G : ℝ → ℝ := fun t1 =>
    ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0
  change (1 / 2) * (∫ t1 : ℝ, G t1) ≤
    (Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2
  have hG_nonneg : ∀ t1 : ℝ, 0 ≤ G t1 := by
    intro t1
    dsimp only [G]
    refine MeasureTheory.integral_nonneg (fun t2 => ?_)
    refine MeasureTheory.integral_nonneg (fun t3 => ?_)
    refine MeasureTheory.integral_nonneg (fun t4 => ?_)
    refine MeasureTheory.integral_nonneg (fun t5 => ?_)
    split_ifs with ht
    · have ht5 : 0 < t5 := ht.1
      have ht4 : 0 < t4 := by linarith [ht.2.1]
      have ht3 : 0 < t3 := by linarith [ht.2.2.1]
      have ht2 : 0 < t2 := by linarith [ht.2.2.2.1]
      have ht1 : 0 < t1 := by linarith [ht.2.2.2.2.1]
      exact inv_nonneg.mpr (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg ht1.le ht2.le) ht3.le) ht4.le)
        (sq_nonneg t5))
    · exact le_rfl
  have hG_zero : ∀ t1 : ℝ, t1 ∉ Set.Ioc (1 / 7) (1 / 3) → G t1 = 0 := by
    intro t1 ht
    have hP : ∀ t2 t3 t4 t5 : ℝ,
        ¬ (0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5) := by
      intro t2 t3 t4 t5 h
      simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with hle | hgt
      · have h21 : t2 < t1 := h.2.2.2.2.1
        have h31 : t3 < t1 := lt_trans h.2.2.2.1 h21
        have h41 : t4 < t1 := lt_trans h.2.2.1 h31
        have h51 : t5 < t1 := lt_trans h.2.1 h41
        linarith [h.2.2.2.2.2.2.2.2]
      · have h31 : 3 * t1 < 1 := h.2.2.2.2.2.2.1
        linarith
    dsimp only [G]
    have h5 : ∀ t2 t3 t4 : ℝ,
        (∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2 t3 t4
      rw [show (fun t5 : ℝ => if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else (0 : ℝ)) = fun _ => (0 : ℝ) from
        funext (fun t5 => by rw [ite_eq_right (hP t2 t3 t4 t5)])]
      simp
    have h4 : ∀ t2 t3 : ℝ,
        (∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2 t3
      rw [show (fun t4 : ℝ => ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = fun _ => (0 : ℝ) from funext (fun t4 => h5 t2 t3 t4)]
      simp
    have h3 : ∀ t2 : ℝ,
        (∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = 0 := by
      intro t2
      rw [show (fun t3 : ℝ => ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
            (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
          else 0) = fun _ => (0 : ℝ) from funext (fun t3 => h4 t2 t3)]
      simp
    rw [show (fun t2 : ℝ => ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
              3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
              1 < t1 + t2 + t3 + t4 + 3 * t5 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0) = fun _ => (0 : ℝ) from funext (fun t2 => h3 t2)]
    simp
  have hsupp : (∫ t1 : ℝ, G t1) = ∫ t1 in Set.Ioc (1 / 7) (1 / 3), G t1 := by
    have hind : ∀ x : ℝ, G x = Set.indicator (Set.Ioc (1 / 7) (1 / 3)) G x := by
      intro x
      by_cases hx : x ∈ Set.Ioc (1 / 7) (1 / 3)
      · rw [Set.indicator_of_mem hx G]
      · rw [Set.indicator_of_notMem hx G, hG_zero x hx]
    calc (∫ t1 : ℝ, G t1)
        = ∫ t1 : ℝ, Set.indicator (Set.Ioc (1 / 7) (1 / 3)) G t1 :=
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => hind x))
      _ = ∫ t1 in Set.Ioc (1 / 7) (1 / 3), G t1 :=
            MeasureTheory.integral_indicator measurableSet_Ioc
  have h1 : ∫ t1 in Set.Ioc (1 / 7) (1 / 5), G t1 ≤ 1 / 100 :=
    leaf118TwoF_card_four_simplex_piece_one
  have h2 : ∫ t1 in Set.Ioc (1 / 5) (1 / 4), G t1 ≤ 3 / 100 :=
    leaf118TwoF_card_four_simplex_piece_two
  have h3 : ∫ t1 in Set.Ioc (1 / 4) (1 / 3), G t1 ≤ 11 / 100 :=
    leaf118TwoF_card_four_simplex_piece_three
  have hsplit := integral_Ioc_le_sum_three G hG_nonneg
    (show (1 / 7 : ℝ) ≤ 1 / 5 by norm_num)
    (show (1 / 5 : ℝ) ≤ 1 / 4 by norm_num)
    (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num)
  have hsum : ∫ t1 : ℝ, G t1 ≤ 3 / 20 := by
    linarith [hsupp, hsplit, h1, h2, h3]
  have hconst := leaf118TwoF_card_four_simplex_exp_gamma
  linarith [hsum, hconst]

end LeanLab.Cai2002
