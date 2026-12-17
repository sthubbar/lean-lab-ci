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

/-- LEAF: Expand the squared norm of a finite window sum into its diagonal and its
strictly off-diagonal contributions, with the two window indicators integrated over the
upper dyadic interval. This is the algebraic first step in the mean-square estimate. -/
theorem leaf_principal_long_upper_norm_sq_expansion (Y u : ℝ) (c : ℕ → ℂ) :
    (∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) =
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 2..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) +
    ∑ m ∈ squareWindow Y, ∑ n ∈ (squareWindow Y).filter (fun n : ℕ => n ≠ m),
      (c m * (starRingEnd ℂ) (c n)).re *
        (∫ t in Y / 2..Y,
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
      MeasureTheory.volume (Y / 2) (Y) :=
    intervalIntegrable_ite_one_of_measurable _ (hmeas m) _ _
  have hpair (m n : ℕ) : IntervalIntegrable (fun t : ℝ =>
      (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
      (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))
      MeasureTheory.volume (Y / 2) (Y) := by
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
      MeasureTheory.volume (Y / 2) (Y) := by
    convert IntervalIntegrable.sum (S.filter (fun n : ℕ => n ≠ m))
      (fun n hn => (hpair m n).const_mul ((c m * (starRingEnd ℂ) (c n)).re)) using 1
    ext t
    rw [Finset.sum_apply]
  have hdiag_integrable : IntervalIntegrable (fun t : ℝ =>
      ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        ‖c m‖ ^ 2) MeasureTheory.volume (Y / 2) (Y) := by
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
      MeasureTheory.volume (Y / 2) (Y) := by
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
      (∫ t in Y / 2..Y,
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ‖c m‖ ^ 2) =
      ∑ m ∈ S, ‖c m‖ ^ 2 *
        (∫ t in Y / 2..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    calc
      _ = ∫ t in Y / 2..Y, ∑ m ∈ S, ‖c m‖ ^ 2 *
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        intervalIntegral.integral_congr (fun t ht => hdiag_pointwise t)
      _ = ∑ m ∈ S, ∫ t in Y / 2..Y, ‖c m‖ ^ 2 *
          (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) :=
        intervalIntegral.integral_finsetSum (fun m hm => (hI m).const_mul _)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [intervalIntegral.integral_const_mul]
  have hoff_eval :
      (∫ t in Y / 2..Y,
        ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          ∑ n ∈ (S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)).erase m,
            (c m * (starRingEnd ℂ) (c n)).re) =
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        (c m * (starRingEnd ℂ) (c n)).re *
          (∫ t in Y / 2..Y,
            (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) := by
    calc
      _ = ∫ t in Y / 2..Y, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) :=
        intervalIntegral.integral_congr
          (fun t ht => sum_filter_off_diag_mul_ite S _ c)
      _ = ∑ m ∈ S, ∫ t in Y / 2..Y, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          (c m * (starRingEnd ℂ) (c n)).re *
            ((if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
            (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) :=
        intervalIntegral.integral_finsetSum (fun m hm => hoff_sum_integrable m)
      _ = ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          ∫ t in Y / 2..Y, (c m * (starRingEnd ℂ) (c n)).re *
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

private lemma log_eight_le_windowY_eighth_aux (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      (Real.log X ^ B) ^ (8 : ℕ) ≤ windowY X ε ^ (1 / 8 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (8 * B) (by norm_num : (0 : ℝ) < 7 / 96)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp h
  refine ⟨max X1 1, le_max_right _ _, fun X hX => ?_⟩
  have hX0 : 1 ≤ X := (le_max_right _ _).trans hX
  have hb := hX1 X ((le_max_left _ _).trans hX)
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX0
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hb
  have h1 : (Real.log X ^ B) ^ (8 : ℕ) = Real.log X ^ (8 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL]
    ring_nf
  have h2 : X ^ (7 / 96 : ℝ) ≤ windowY X ε ^ (1 / 8 : ℝ) := by
    unfold windowY
    rw [← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hX0 (by nlinarith)
  rw [h1]
  exact hb.trans h2

private lemma upper_window_indicator_integral_le (Y u : ℝ) (hY : 0 < Y) (hu : 0 ≤ u)
    (m : ℕ) :
    (∫ t in Y / 2..Y,
      if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) ≤ u := by
  let f : ℝ → ℝ := fun t =>
    if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0
  change (∫ t in Y / 2..Y, f t) ≤ u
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
  rw [intervalIntegral.integral_of_le (by linarith : Y / 2 ≤ Y)]
  calc
    _ ≤ ∫ t : ℝ, f t := MeasureTheory.setIntegral_le_integral hf_int
      (Filter.Eventually.of_forall hf0)
    _ = u := by
      rw [hf_eq, MeasureTheory.integral_indicator_const _ measurableSet_Ico,
        Real.volume_real_Ico_of_le (by linarith), smul_eq_mul, mul_one]
      ring

private lemma squareWindow_card_le_aux (Y : ℝ) :
    ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
  have hcardNat : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    unfold squareWindow
    simpa using (Finset.card_filter_le (Finset.range (⌊Real.sqrt Y⌋₊ + 1)) _)
  have hcard : ((squareWindow Y).card : ℝ) ≤ ((⌊Real.sqrt Y⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcardNat
  have hfloor : (⌊Real.sqrt Y⌋₊ : ℝ) ≤ Real.sqrt Y := Nat.floor_le (Real.sqrt_nonneg _)
  push_cast at hcard
  linarith

private lemma principal_diagonal_sum_le_aux (Y u η : ℝ) (hY : 0 < Y) (hu : 0 ≤ u)
    (hη : 0 ≤ η) (c : ℕ → ℂ) (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ η) :
    (∑ m ∈ squareWindow Y, ‖c m‖ ^ 2 *
      (∫ t in Y / 2..Y,
        if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
      η ^ 2 * u * (Real.sqrt Y + 1) := by
  have hcoef (m : ℕ) (hm : m ∈ squareWindow Y) : ‖c m‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hc m hm) 2
  calc
    _ ≤ ∑ m ∈ squareWindow Y, η ^ 2 * u := by
      apply Finset.sum_le_sum
      intro m hm
      have hI0 : 0 ≤ ∫ t in Y / 2..Y,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0 := by
        apply intervalIntegral.integral_nonneg (by linarith)
        intro t ht
        by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
      have hI := upper_window_indicator_integral_le Y u hY hu m
      exact mul_le_mul (hcoef m hm) hI hI0 (sq_nonneg η)
    _ = (squareWindow Y).card * (η ^ 2 * u) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt Y + 1) * (η ^ 2 * u) := by
      apply mul_le_mul_of_nonneg_right (squareWindow_card_le_aux Y)
      positivity
    _ = η ^ 2 * u * (Real.sqrt Y + 1) := by ring

/-- LEAF: Bound the diagonal contribution to the expanded second moment. Each such term
carries only one coefficient, so the finite window cardinality and the coefficient bound
make this part smaller than the required long-window estimate for all large X. -/
theorem leaf_principal_long_upper_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ‖blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ^ 2 *
          (∫ t in windowY X ε / 2..windowY X ε,
            if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X2, hX21, h2⟩ := log_eight_le_windowY_eighth_aux B ε hB hε
  refine ⟨54, max X2 104976, by norm_num, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hx2 : X2 ≤ X := (le_max_left _ _).trans hX
  have hXb : 104976 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  set L := Real.log X ^ B with hLdef
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlog0 : 0 ≤ Real.log X := by linarith
  have hL1 : 1 ≤ L := Real.one_le_rpow hlog1 hB.le
  have hL0 : 0 < L := by linarith
  have hsX : 324 ≤ Real.sqrt X := by
    rw [Real.le_sqrt (by norm_num) hX0]
    linarith
  have hYX : Real.sqrt X ≤ Y := by
    rw [hYdef, Real.sqrt_eq_rpow]
    unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY0
  have hsY1 : 1 ≤ Real.sqrt Y := by
    have h := Real.sqrt_le_sqrt hY1
    simpa using h
  have hW0 : 0 < W := (Real.rpow_pos_of_pos hY0 _).trans_le hW1
  have hu0 : 0 ≤ u :=
    (mul_nonneg hW0.le (zpow_nonneg hL0.le _)).trans hu1
  have h8 : L ^ (8 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := h2 X hx2
  have hsqrt : Real.sqrt Y * L ^ (8 : ℕ) ≤ W := by
    have hs : Real.sqrt Y * Y ^ (1 / 8 : ℝ) = Y ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
      norm_num
    calc Real.sqrt Y * L ^ (8 : ℕ) ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_left h8 hsY.le
      _ = Y ^ (5 / 8 : ℝ) := hs
      _ ≤ W := hW1
  set Q := Y ^ (1 / 4 : ℝ) with hQdef
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hY0 _
  have hz : Task506b.z0 X B ε = Q * L ^ (-2 : ℤ) := rfl
  have hL2 : L ^ (-2 : ℤ) = 1 / L ^ 2 := by rw [zpow_neg, one_div]; norm_cast
  have hz0 : 0 < Task506b.z0 X B ε := by rw [hz]; positivity
  have hQsq : Real.sqrt (Real.sqrt Y) = Q := by
    rw [hQdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]
    norm_num
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by norm_num)
  have hc : ∀ m ∈ squareWindow Y, ‖blockSquareSemiprimeWeight X B ε m -
      ((∑ p ∈ (Finset.range (m + 1)).filter
          (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
          1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ≤ 3 * L ^ 2 := by
    intro m hm
    have hmw := (Finset.mem_filter.mp hm).2
    have hsqY : 18 ≤ Real.sqrt Y := by
      have h18 : 18 ≤ Real.sqrt (Real.sqrt X) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _)]
        linarith
      linarith [Real.sqrt_le_sqrt hYX]
    have hm9 : 9 ≤ m := by
      have : (9 : ℝ) ≤ m := by linarith [hmw.1]
      exact_mod_cast this
    have hD := S7PrincipalLong.density_le (Task506b.z0 X B ε) hz0 m hm9
    have hD0 : 0 ≤ ∑ p ∈ (Finset.range (m + 1)).filter
          (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
          1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) := by
      apply Finset.sum_nonneg
      intro p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hsq := hpp.2.2
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.1.pos
      have hratio : (1 : ℝ) ≤ (m : ℝ) / p := by
        rw [le_div_iff₀ hp0]
        have : ((p * p : ℕ) : ℝ) ≤ m := by exact_mod_cast hsq
        push_cast at this
        nlinarith
      have := Real.log_nonneg hratio
      positivity
    have hsm : Real.sqrt m ≤ Q := by
      rw [← hQsq]
      exact Real.sqrt_le_sqrt hmw.2.le
    have hDle : (Real.sqrt m + 1) / Task506b.z0 X B ε ≤ 2 * L ^ 2 := by
      rw [div_le_iff₀ hz0, hz, hL2]
      have hL2pos : 0 < L ^ 2 := by positivity
      have he : 2 * L ^ 2 * (Q * (1 / L ^ 2)) = 2 * Q := by
        field_simp
      rw [he]
      linarith
    have hw : ‖blockSquareSemiprimeWeight X B ε m‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hD0]
    have hL21 : 1 ≤ L ^ 2 := by nlinarith
    linarith
  have hdiag := principal_diagonal_sum_le_aux Y u (3 * L ^ 2) hY0 hu0 (by positivity) _ hc
  have hroot : Real.sqrt Y + 1 ≤ 2 * Real.sqrt Y := by linarith
  have hstep1 : (3 * L ^ 2) ^ 2 * u * (Real.sqrt Y + 1) ≤
      (3 * L ^ 2) ^ 2 * u * (2 * Real.sqrt Y) :=
    mul_le_mul_of_nonneg_left hroot (mul_nonneg (sq_nonneg _) hu0)
  have hstep2 : (3 * L ^ 2) ^ 2 * u * (2 * Real.sqrt Y) ≤
      54 * (W * Real.sqrt Y * L ^ (4 : ℕ)) := by
    calc
      (3 * L ^ 2) ^ 2 * u * (2 * Real.sqrt Y) =
          18 * L ^ (4 : ℕ) * u * Real.sqrt Y := by ring
      _ ≤ 18 * L ^ (4 : ℕ) * (3 * W) * Real.sqrt Y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu2 (by positivity)) (Real.sqrt_nonneg _)
      _ = 54 * (W * Real.sqrt Y * L ^ (4 : ℕ)) := by ring
  have hL4 : L ^ (-4 : ℤ) = 1 / L ^ (4 : ℕ) := by rw [zpow_neg, one_div]; norm_cast
  have hfac0 : 0 ≤ W * L ^ (-4 : ℤ) := mul_nonneg hW0.le (zpow_nonneg hL0.le _)
  have hnonneg : 0 ≤ W * L ^ (-4 : ℤ) * (W - Real.sqrt Y * L ^ (8 : ℕ)) :=
    mul_nonneg hfac0 (sub_nonneg.mpr hsqrt)
  have hid : W * L ^ (-4 : ℤ) * (W - Real.sqrt Y * L ^ (8 : ℕ)) =
      W ^ 2 * L ^ (-4 : ℤ) - W * Real.sqrt Y * L ^ (4 : ℕ) := by
    rw [hL4]
    field_simp [hL0.ne']
  have hkey : W * Real.sqrt Y * L ^ (4 : ℕ) ≤ W ^ 2 * L ^ (-4 : ℤ) := by
    nlinarith
  calc
    _ ≤ (3 * L ^ 2) ^ 2 * u * (Real.sqrt Y + 1) := hdiag
    _ ≤ (3 * L ^ 2) ^ 2 * u * (2 * Real.sqrt Y) := hstep1
    _ ≤ 54 * (W * Real.sqrt Y * L ^ (4 : ℕ)) := hstep2
    _ ≤ 54 * (W ^ 2 * L ^ (-4 : ℤ)) :=
      mul_le_mul_of_nonneg_left hkey (by norm_num)
    _ = 54 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by rw [hLdef]; ring

/-- LEAF: Bound the strictly off-diagonal correlation sum in the expanded second moment.
This isolates the cancellation between distinct coefficients after the elementary diagonal
part has been removed. -/
theorem leaf_principal_long_upper_off_diagonal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∑ m ∈ squareWindow (windowY X ε),
          ∑ n ∈ (squareWindow (windowY X ε)).filter (fun n : ℕ => n ≠ m),
            ((blockSquareSemiprimeWeight X B ε m -
              ((∑ p ∈ (Finset.range (m + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                  1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)) *
              (starRingEnd ℂ) (blockSquareSemiprimeWeight X B ε n -
              ((∑ p ∈ (Finset.range (n + 1)).filter
                  (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ n),
                  1 / ((p : ℝ) * Real.log ((n : ℝ) / p)) : ℝ) : ℂ))).re *
            (∫ t in windowY X ε / 2..windowY X ε,
              (if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) *
              (if t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C, X0, hC, hparent⟩ := leaf_principal_long_upper B ε hB hε hε'
  refine ⟨C, max X0 1, hC, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hX0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hparent' := hparent X hX0 W hW1 hW2 u hu1 hu2
  rw [leaf_principal_long_upper_norm_sq_expansion] at hparent'
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hab : windowY X ε / 2 ≤ windowY X ε := by linarith
  have hdiag0 : 0 ≤ ∑ m ∈ squareWindow (windowY X ε),
      ‖blockSquareSemiprimeWeight X B ε m -
        ((∑ p ∈ (Finset.range (m + 1)).filter
            (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
            1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ)‖ ^ 2 *
        (∫ t in windowY X ε / 2..windowY X ε,
          if t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u then (1 : ℝ) else 0) := by
    apply Finset.sum_nonneg
    intro m hm
    apply mul_nonneg (sq_nonneg _)
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    by_cases h : t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u <;> simp [h]
  linarith

/-- The upper dyadic long-window estimate from its diagonal and off-diagonal parts. -/
theorem leaf_principal_long_upper_split (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, W * (Real.log X ^ B) ^ (-4 : ℤ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (blockSquareSemiprimeWeight X B ε m -
            ((∑ p ∈ (Finset.range (m + 1)).filter
                (fun p : ℕ => p.Prime ∧ Task506b.z0 X B ε ≤ (p : ℝ) ∧ p * p ≤ m),
                1 / ((p : ℝ) * Real.log ((m : ℝ) / p)) : ℝ) : ℂ))‖ ^ 2) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨Cd, Xd, hCd, hd⟩ := leaf_principal_long_upper_diagonal B ε hB hε hε'
  obtain ⟨Co, Xo, hCo, ho⟩ := leaf_principal_long_upper_off_diagonal B ε hB hε hε'
  refine ⟨Cd + Co, max Xd Xo, by positivity, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  rw [leaf_principal_long_upper_norm_sq_expansion]
  have hdiag := hd X ((le_max_left _ _).trans hX) W hW1 hW2 u hu1 hu2
  have hoff := ho X ((le_max_right _ _).trans hX) W hW1 hW2 u hu1 hu2
  calc
    _ ≤ Cd * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) +
        Co * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := add_le_add hdiag hoff
    _ = (Cd + Co) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

end LeanLab.KumchevLiu2007.BlockSplit628.S7Dyadic
