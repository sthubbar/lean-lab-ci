import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_weight_removal_parts

/-!
Kumchev and Liu 2007, P0088 page 2 display 5, the cap m below sqrt Y of the
square window. On t from Y/2 to Y the square window sum is the full window sum
of Liu and Zhan Lemma 5.1 minus its tail with m at least sqrt Y. Only the tail
is a leaf. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

/-- A fixed finite window sum, filtered by t < m^2 at most t + u and a
condition on m alone, is a bounded measurable function of t. -/
theorem windowFilter_integrable (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p]
    (u a b : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ S.filter
      (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ p m), c m‖ ^ 2) volume a b := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ S.filter
      (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ p m), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))).inter
      (MeasurableSet.const (p m))
  refine (intervalIntegrable_const (c := (∑ m ∈ S, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- P0088 page 2 display 5: for t at least Y/4 the full window sum splits into
the square window sum and the tail with m at least sqrt Y. -/
theorem full_window_sum_split {Y t u : ℝ} (hY : 0 ≤ Y) (ht : Y / 4 ≤ t) (c : ℕ → ℂ) :
    (∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m) =
      (∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m) +
      ∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
        (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ Real.sqrt Y ≤ m), c m := by
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun m : ℕ => Real.sqrt Y ≤ m),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range, not_le]
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hs := Real.sqrt_nonneg Y
  have hss := Real.sq_sqrt hY
  constructor
  · rintro ⟨_, ⟨h1, h2⟩, hlt⟩
    refine ⟨⟨Nat.lt_succ_of_le (Nat.le_floor hlt.le), ?_, hlt⟩, h1, h2⟩
    by_contra h
    push_neg at h
    nlinarith [mul_lt_mul'' h h hm0 hm0]
  · rintro ⟨⟨_, _, hlt⟩, h1, h2⟩
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), ⟨h1, h2⟩, hlt⟩
    have : Real.sqrt Y ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- LEAF: the tail m at least sqrt Y of the full window, P0088 page 2 display 5. Class EASY.
The tail is empty unless t + u is at least Y, so t lies within u of Y; it has
at most u / sqrt Y plus one terms, each at most log (4 Y) plus one in size.
Its energy is at most about u^3 log^2 X / Y plus u log^2 X, below C u^2 times
log X ^ B to the minus 4 times log^2 X, since u is at most 3 Y times that power
and at least Y ^ (3/5). -/
theorem leaf_window_tail_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε,
          ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * windowY X ε)⌋₊ + 1)).filter
            (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
              Real.sqrt (windowY X ε) ≤ m),
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  sorry

/-- The window cap, exact twin of leaf_square_window_cap_energy.
CONDITIONAL ON leaf_window_tail_energy. -/
theorem square_window_cap_energy_of_tail (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        (∫ t in windowY X ε / 2..windowY X ε, ‖∑ m ∈ (squareWindow (windowY X ε)).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) ≤
          2 * (∫ t in windowY X ε / 2..windowY X ε,
            ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * windowY X ε)⌋₊ + 1)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
                squareCharacterCoefficient χ
                  (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2) +
            C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  obtain ⟨C, X0, hC, h⟩ := leaf_window_tail_energy B ε hB hε hε'
  refine ⟨2 * C, max X0 1, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hx1 : 1 ≤ X := (le_max_right _ _).trans hX
  set Y := windowY X ε with hYdef
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  set a := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) with ha
  set R := Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1) with hR
  have e := h X hx0 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hiT := windowFilter_integrable (squareWindow Y) (fun _ => True) u (Y / 2) Y a
  have hiF := windowFilter_integrable R (fun _ => True) u (Y / 2) Y a
  have hiE := windowFilter_integrable R (fun m : ℕ => Real.sqrt Y ≤ m) u (Y / 2) Y a
  simp only [and_true] at hiT hiF
  have hmono : (∫ t in Y / 2..Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m‖ ^ 2) ≤
      ∫ t in Y / 2..Y, (2 * ‖∑ m ∈ R.filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m‖ ^ 2 +
        2 * ‖∑ m ∈ R.filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
          Real.sqrt Y ≤ m), a m‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) hiT
      ((hiF.const_mul 2).add (hiE.const_mul 2)) (fun t ht => ?_)
    have hsplit := full_window_sum_split (t := t) (u := u) hY0 (by linarith [ht.1, hY0]) a
    rw [← hR] at hsplit
    set x := ∑ m ∈ R.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
    set y := ∑ m ∈ R.filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
      Real.sqrt Y ≤ m), a m
    rw [eq_sub_of_add_eq hsplit.symm]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans ?_
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [intervalIntegral.integral_add (hiF.const_mul 2) (hiE.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  calc _ ≤ _ := hmono
    _ ≤ _ := by linarith

end LeanLab.KumchevLiu2007.BlockSplit628
