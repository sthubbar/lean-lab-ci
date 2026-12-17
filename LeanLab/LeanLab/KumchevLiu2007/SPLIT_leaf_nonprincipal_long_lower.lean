import LeanLab.KumchevLiu2007.SPLIT_semiprime_long_dyadic

namespace LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic

open LeanLab.KumchevLiu2007.BlockSplit628
open Task556a

private lemma intervalIntegrable_ite_one_of_measurable (P : ℝ → Prop) [DecidablePred P]
    (hP : MeasurableSet {t : ℝ | P t}) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if P t then (1 : ℝ) else 0)
      MeasureTheory.volume a b := by
  have hmeas : Measurable (fun t : ℝ => if P t then (1 : ℝ) else 0) :=
    Measurable.ite hP measurable_const measurable_const
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  by_cases h : P t <;> simp [h]

private lemma sum_filter_off_diag_mul_ite {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → Prop) [DecidablePred P] (c : ι → ℂ) :
    (∑ i ∈ s.filter P, ∑ j ∈ (s.filter P).erase i,
      (c i * (starRingEnd ℂ) (c j)).re) =
    ∑ i ∈ s, ∑ j ∈ s.filter (fun j => j ≠ i),
      (c i * (starRingEnd ℂ) (c j)).re *
        ((if P i then (1 : ℝ) else 0) * (if P j then (1 : ℝ) else 0)) := by
  classical
  have herase (i : ι) : (s.filter P).erase i =
      s.filter (fun j => P j ∧ j ≠ i) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_filter]
    tauto
  simp_rw [herase]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hPi : P i
  · simp only [hPi, if_true]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hPj : P j <;> by_cases hji : j ≠ i <;> simp [hPi, hPj, hji]
  · simp [hPi]

/-- LEAF: Expand the squared norm of the character-twisted finite window sum into its
diagonal and strictly off-diagonal contributions. The two window indicators are integrated
over the lower dyadic interval, giving the algebraic first step of the mean-square estimate. -/
theorem leaf_nonprincipal_long_lower_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
    (∫ t in Y / 4..Y / 2, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 4..Y / 2,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 4..Y / 2,
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
  classical
  set S := squareWindow Y with hS
  have hmeas (m : ℕ) : MeasurableSet
      {t : ℝ | t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u} :=
    (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  have hI (m : ℕ) : IntervalIntegrable (fun t : ℝ =>
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)
      MeasureTheory.volume (Y / 4) (Y / 2) :=
    intervalIntegrable_ite_one_of_measurable _ (hmeas m) _ _
  have hpair (m n : ℕ) : IntervalIntegrable (fun t : ℝ =>
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
      MeasureTheory.volume (Y / 4) (Y / 2) := by
    have hfun : (fun t : ℝ =>
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
        (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) =
        (fun t : ℝ => if (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
          (t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u) then (1 : ℝ) else 0) := by
      funext t
      by_cases hm : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;>
        by_cases hn : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u <;> simp [hm, hn]
    rw [hfun]
    exact intervalIntegrable_ite_one_of_measurable
      (fun t : ℝ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
        (t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u))
      ((hmeas m).inter (hmeas n)) _ _
  have hdiag_pointwise (t : ℝ) :
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        ‖c m‖ ^ 2) =
      ∑ m ∈ S, ‖c m‖ ^ 2 *
        (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
  have hoff_sum_integrable (m : ℕ) : IntervalIntegrable (fun t : ℝ =>
      ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re *
          ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
          (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)))
      MeasureTheory.volume (Y / 4) (Y / 2) := by
    convert IntervalIntegrable.sum (S.filter (fun n : ℕ => n ≠ m))
      (fun n hn => (hpair m n).const_mul ((c m * (starRingEnd ℂ) (c n)).re)) using 1
    ext t
    rw [Finset.sum_apply]
  have hdiag_integrable : IntervalIntegrable (fun t : ℝ =>
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        ‖c m‖ ^ 2) MeasureTheory.volume (Y / 4) (Y / 2) := by
    rw [show (fun t : ℝ =>
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ‖c m‖ ^ 2) =
        (fun t : ℝ => ∑ m ∈ S, ‖c m‖ ^ 2 *
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) from
      funext fun t => hdiag_pointwise t]
    convert IntervalIntegrable.sum S (fun m hm => (hI m).const_mul (‖c m‖ ^ 2)) using 1
    ext t
    rw [Finset.sum_apply]
  have hoff_integrable : IntervalIntegrable (fun t : ℝ =>
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        ∑ n ∈ (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).erase m,
          (c m * (starRingEnd ℂ) (c n)).re)
      MeasureTheory.volume (Y / 4) (Y / 2) := by
    rw [show (fun t : ℝ =>
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ∑ n ∈ (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).erase m,
            (c m * (starRingEnd ℂ) (c n)).re) =
        (fun t : ℝ => ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) from
      funext fun t => sum_filter_off_diag_mul_ite S _ c]
    convert IntervalIntegrable.sum S (fun m hm => hoff_sum_integrable m) using 1
    ext t
    rw [Finset.sum_apply]
  have hdiag_eval :
      (∫ t in Y / 4..Y / 2,
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ‖c m‖ ^ 2) =
      ∑ m ∈ S, ‖c m‖ ^ 2 *
        (∫ t in Y / 4..Y / 2,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    calc
      _ = ∫ t in Y / 4..Y / 2, ∑ m ∈ S, ‖c m‖ ^ 2 *
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        intervalIntegral.integral_congr (fun t ht => hdiag_pointwise t)
      _ = ∑ m ∈ S, ∫ t in Y / 4..Y / 2, ‖c m‖ ^ 2 *
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        intervalIntegral.integral_finsetSum (fun m hm => (hI m).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [intervalIntegral.integral_const_mul]
  have hoff_eval :
      (∫ t in Y / 4..Y / 2,
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ∑ n ∈ (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).erase m,
            (c m * (starRingEnd ℂ) (c n)).re) =
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re *
          (∫ t in Y / 4..Y / 2,
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
    calc
      _ = ∫ t in Y / 4..Y / 2, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) :=
        intervalIntegral.integral_congr
          (fun t ht => sum_filter_off_diag_mul_ite S _ c)
      _ = ∑ m ∈ S, ∫ t in Y / 4..Y / 2, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) :=
        intervalIntegral.integral_finsetSum (fun m hm => hoff_sum_integrable m)
      _ = ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          ∫ t in Y / 4..Y / 2, (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro m hm
        exact intervalIntegral.integral_finsetSum (fun n hn => (hpair m n).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        apply Finset.sum_congr rfl
        intro n hn
        rw [intervalIntegral.integral_const_mul]
  rw [← hdiag_eval, ← hoff_eval, ← intervalIntegral.integral_add hdiag_integrable hoff_integrable]
  apply intervalIntegral.integral_congr
  intro t ht
  exact LeanLab.KumchevLiu2007.Task506aTask271b.norm_sum_sq_split
    (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)) c

private lemma log_four_le_windowY_eighth_aux (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      (Real.log X ^ B) ^ (4 : ℕ) ≤ windowY X ε ^ (1 / 8 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 * B) (by norm_num : (0 : ℝ) < 7 / 96)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 1, le_max_right _ _, fun X hX => ?_⟩
  have hX0 : 1 ≤ X := (le_max_right _ _).trans hX
  have hb := hX1 X ((le_max_left _ _).trans hX)
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hb
  have h1 : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    ring_nf
  have h2 : X ^ (7 / 96 : ℝ) ≤ windowY X ε ^ (1 / 8 : ℝ) := by
    unfold windowY
    rw [← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX0 (by nlinarith)
  rw [h1]
  exact hb.trans h2

private lemma lower_window_indicator_integral_le (Y u : ℝ) (hY : 0 < Y) (hu : 0 ≤ u)
    (m : ℕ) :
    (∫ t in Y / 4..Y / 2,
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
  let f : ℝ → ℝ := fun t =>
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0
  change (∫ t in Y / 4..Y / 2, f t) ≤ u
  have hf_eq : f = (Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2)).indicator
      (fun _ => (1 : ℝ)) := by
    funext t
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u
    · have ht : t ∈ Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2) :=
        ⟨by linarith [h.2], h.1⟩
      simp [f, h, ht]
    · have ht : t ∉ Set.Ico ((m : ℝ) ^ 2 - u) ((m : ℝ) ^ 2) := by
        intro ht
        exact h ⟨ht.2, by linarith [ht.1]⟩
      simp [f, h, ht]
  have hf_int : MeasureTheory.Integrable f := by
    rw [hf_eq]
    apply (MeasureTheory.integrable_indicator_iff measurableSet_Ico).mpr
    exact MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top)
  have hf0 (t : ℝ) : 0 ≤ f t := by
    simp only [f]
    split_ifs <;> norm_num
  rw [intervalIntegral.integral_of_le (by linarith : Y / 4 ≤ Y / 2)]
  calc
    _ ≤ ∫ t : ℝ, f t := MeasureTheory.setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall hf0)
    _ = u := by
      rw [hf_eq, MeasureTheory.integral_indicator_const _ measurableSet_Ico,
        Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, mul_one]
      ring

/-- LEAF: Bound the diagonal contribution to the expanded character-twisted second moment.
Each term contains only one coefficient and one integrated window indicator, isolating the
non-cancellation part of the lower dyadic estimate. -/
theorem leaf_nonprincipal_long_lower_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 *
          (∫ t in windowY X ε / 4..windowY X ε / 2,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X1, hX11, h4⟩ := log_four_le_windowY_eighth_aux B ε hB hε
  refine ⟨6, max X1 3, by norm_num, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  set Y := windowY X ε with hYdef
  set L := Real.log X ^ B with hLdef
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXone : 1 ≤ X := by linarith
  have h4' := h4 X hX1
  change L ^ (4 : ℕ) ≤ Y ^ (1 / 8 : ℝ) at h4'
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    exact Real.one_le_rpow hlog1 hB.le
  have hL0 : 0 < L := by linarith
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hXone (by positivity)
  have hY0 : 0 < Y := by linarith
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hY0.le (5 / 8 : ℝ)).trans hW1
  have hu0 : 0 ≤ u :=
    (mul_nonneg hW0 (zpow_nonneg hL0.le (-2 : ℤ))).trans hu1
  have hab : Y / 4 ≤ Y / 2 := by linarith
  have hcard : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by
    have h1 : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
      unfold squareWindow
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have h3 : ((squareWindow Y).card : ℝ) ≤ ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast h1
    have hs1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
    linarith
  have hterm (m : ℕ) (hm : m ∈ squareWindow Y) :
      ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 *
        (∫ t in Y / 4..Y / 2,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
    have hcoef : ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ≤ 1 := by
      rw [norm_mul]
      have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
        unfold blockSquareSemiprimeWeight
        split_ifs <;> simp
      have hχm : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      calc
        _ ≤ 1 * 1 := mul_le_mul hw hχm (norm_nonneg _) zero_le_one
        _ = 1 := by ring
    have hcoefSq : ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (blockSquareSemiprimeWeight X B ε m * χ m)]
    have hJ0 : 0 ≤ ∫ t in Y / 4..Y / 2,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0 := by
      apply intervalIntegral.integral_nonneg hab
      intro t ht
      by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
    calc
      _ ≤ 1 * (∫ t in Y / 4..Y / 2,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_right hcoefSq hJ0
      _ = ∫ t in Y / 4..Y / 2,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0 := one_mul _
      _ ≤ u := lower_window_indicator_integral_le Y u hY0 hu0 m
  have hsqrt : Real.sqrt Y * Y ^ (1 / 8 : ℝ) = Y ^ (5 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
    norm_num
  have hmain : Real.sqrt Y * L ^ (4 : ℕ) ≤ W := by
    calc
      _ ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left h4' (Real.sqrt_nonneg _)
      _ = Y ^ (5 / 8 : ℝ) := hsqrt
      _ ≤ W := hW1
  have hLneg4 : L ^ (-4 : ℤ) = 1 / L ^ (4 : ℕ) := by
    rw [zpow_neg, one_div]
    norm_cast
  have hfinal : 6 * Real.sqrt Y * W ≤ 6 * W ^ 2 * L ^ (-4 : ℤ) := by
    rw [hLneg4, show 6 * W ^ 2 * (1 / L ^ (4 : ℕ)) =
      (6 * W ^ 2) / L ^ (4 : ℕ) by ring]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      6 * Real.sqrt Y * W * L ^ (4 : ℕ) =
          (6 * W) * (Real.sqrt Y * L ^ (4 : ℕ)) := by ring
      _ ≤ (6 * W) * W := mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = 6 * W ^ 2 := by ring
  calc
    _ ≤ ∑ m ∈ squareWindow Y, u := Finset.sum_le_sum hterm
    _ = ((squareWindow Y).card : ℝ) * u := by simp [nsmul_eq_mul]
    _ ≤ (2 * Real.sqrt Y) * u := mul_le_mul_of_nonneg_right hcard hu0
    _ ≤ (2 * Real.sqrt Y) * (3 * W) :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    _ = 6 * Real.sqrt Y * W := by ring
    _ ≤ 6 * W ^ 2 * L ^ (-4 : ℤ) := hfinal

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded character-twisted
second moment. This isolates the cancellation between distinct coefficients after the
elementary diagonal contribution has been removed. -/
theorem leaf_nonprincipal_long_lower_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m * χ m) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n * χ n)).re *
            (∫ t in windowY X ε / 4..windowY X ε / 2,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, hparent⟩ := leaf_nonprincipal_long_lower B ε hB hε hε'
  refine ⟨C, max X0 1, hC, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hparent' := hparent X hX0 W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  rw [leaf_nonprincipal_long_lower_norm_sq_expansion] at hparent'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hab : windowY X ε / 4 ≤ windowY X ε / 2 := by linarith
  have hdiag0 : 0 ≤ ∑ m ∈ squareWindow (windowY X ε),
      ‖blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2 *
        (∫ t in windowY X ε / 4..windowY X ε / 2,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro m hm
    apply mul_nonneg (sq_nonneg _)
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
  linarith

/-- The lower dyadic character-twisted estimate from its diagonal and off-diagonal parts. -/
theorem leaf_nonprincipal_long_lower_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-2 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 4..windowY X ε / 2, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          blockSquareSemiprimeWeight X B ε m * χ m‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_nonprincipal_long_lower_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_nonprincipal_long_lower_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  rw [leaf_nonprincipal_long_lower_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 q hq1 hq2 χ hχ hχ1 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic
