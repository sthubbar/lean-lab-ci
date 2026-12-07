import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_weight_removal_parts

/-!
Kumchev and Liu 2007, P0088 page 2 display 5, the tail m at least sqrt Y of the
full window sum of Liu and Zhan Lemma 5.1. The tail vanishes unless t is within
u of Y; elsewhere it is bounded termwise. AI wrote the Lean code. Goldbach is open.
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

/-- P0088 page 2 display 5: the tail with m at least sqrt Y is empty when t + u
is below Y. -/
theorem window_tail_eq_zero {Y t u : ℝ} (hY : 0 ≤ Y) (htu : t + u < Y) (c : ℕ → ℂ) :
    (∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
      (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ Real.sqrt Y ≤ m), c m) = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  obtain ⟨_, ⟨_, h2⟩, h3⟩ := Finset.mem_filter.mp hm
  have hs := Real.sqrt_nonneg Y
  have := mul_le_mul h3 h3 hs (hs.trans h3)
  rw [Real.mul_self_sqrt hY] at this
  nlinarith

/-- LEAF: termwise bound of the tail, P0088 page 2 display 5. Class EASY.
The m of the tail lie between sqrt Y and sqrt (t + u) and above sqrt t, so
there are at most u / sqrt Y plus one of them; each von Mangoldt coefficient
has norm at most log m plus one, and m is at most sqrt (4 Y). -/
theorem leaf_window_tail_pointwise {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y t u : ℝ) (hY : 1 ≤ Y) (hu : 0 ≤ u) :
    ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
      (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ Real.sqrt Y ≤ m),
        squareCharacterCoefficient χ
          (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ≤
      (u / Real.sqrt Y + 1) * (Real.log (4 * Y) + 1) := by
  sorry

/-- LEAF: the size comparison for the tail energy, page 15 parameters. Class EASY.
With Y = X ^ (7/12 + eps/2), u from Y ^ (3/5) to 3 W and W at most Y P^(-4):
2 u ((u / sqrt Y + 1)(log (4 Y) + 1))^2 is at most C u^2 P^(-4) log^2 X, since
u / Y is at most 3 P^(-4), 1 / sqrt Y and 1 / u are below P^(-4), and log (4 Y)
plus one is at most 2 log X. -/
theorem leaf_window_tail_size (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        2 * u * ((u / Real.sqrt (windowY X ε) + 1) * (Real.log (4 * windowY X ε) + 1)) ^ 2 ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  obtain ⟨X1, h1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B) (by norm_num : (0 : ℝ) < 7 / 20)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨64, max X1 (Real.exp 3), by norm_num, ?_⟩
  intro X hX W hW1 hW2 u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hxe : Real.exp 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := (Real.exp_pos 3).trans_le hxe
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hxe
  set L := Real.log X with hLdef
  have hL3 : 3 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hX0]; exact hxe
  have hL0 : 0 < L := by linarith
  set Y := windowY X ε with hYdef
  have hYp : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := by
    rw [hYdef, windowY, Real.log_rpow hX0]
  have hlog4 : Real.log (4 * Y) + 1 ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hYp.ne', hlogY]
    have : Real.log 4 < 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      have h2 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [h2]; linarith [Real.log_two_lt_d9]
    nlinarith
  have hlog4' : 0 ≤ Real.log (4 * Y) + 1 := by
    have hY1 : 1 ≤ Y := by
      rw [hYdef, windowY]; exact Real.one_le_rpow hX1 (by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * Y by linarith)
    linarith
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < P := zpow_pos hLB _
  have hPeq : P * L ^ (4 * B) = 1 := by
    rw [hPdef, zpow_neg, zpow_ofNat, mul_comm (4 : ℝ) B, Real.rpow_mul hL0.le,
      Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hLB 4).ne'
  have hu0 : 0 < u := (Real.rpow_pos_of_pos hYp _).trans_le hu1
  -- 1 ≤ u P
  have hlo : L ^ (4 * B) ≤ X ^ (7 / 20 : ℝ) := by
    have := h1 X hx1
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at this
  have hXY : X ^ (7 / 20 : ℝ) ≤ Y ^ (3 / 5 : ℝ) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have huP : 1 ≤ u * P := by
    have h := (hlo.trans hXY).trans hu1
    nlinarith
  -- u / Y ≤ 3 P
  have huY : u ≤ 3 * Y * P := by nlinarith
  have hsq : (u / Real.sqrt Y + 1) ^ 2 ≤ 2 * (u ^ 2 / Y) + 2 := by
    have hs : (u / Real.sqrt Y) ^ 2 = u ^ 2 / Y := by
      rw [div_pow, Real.sq_sqrt hYp.le]
    nlinarith [sq_nonneg (u / Real.sqrt Y - 1)]
  have hA : ((u / Real.sqrt Y + 1) * (Real.log (4 * Y) + 1)) ^ 2 ≤
      (2 * (u ^ 2 / Y) + 2) * (4 * L ^ 2) := by
    rw [mul_pow]
    apply mul_le_mul hsq _ (sq_nonneg _) (by positivity)
    nlinarith
  have hu3 : u * (u ^ 2 / Y) ≤ 3 * u ^ 2 * P := by
    rw [show u * (u ^ 2 / Y) = u ^ 2 * (u / Y) by ring]
    have : u / Y ≤ 3 * P := by rw [div_le_iff₀ hYp]; linarith
    nlinarith [sq_nonneg u]
  calc 2 * u * ((u / Real.sqrt Y + 1) * (Real.log (4 * Y) + 1)) ^ 2
      ≤ 2 * u * ((2 * (u ^ 2 / Y) + 2) * (4 * L ^ 2)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = 16 * L ^ 2 * (u * (u ^ 2 / Y) + u) := by ring
    _ ≤ 16 * L ^ 2 * (3 * u ^ 2 * P + u * (u * P)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = 64 * u ^ 2 * P * L ^ 2 := by ring

/-- The tail energy, exact twin of leaf_window_tail_energy. CONDITIONAL ON
leaf_window_tail_pointwise and leaf_window_tail_size. The tail vanishes on
t from Y/2 to Y - 2u, and is bounded termwise on the last 2u. -/
theorem window_tail_energy_of_parts (B ε : ℝ)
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
  obtain ⟨C, X1, hC, hs⟩ := leaf_window_tail_size B ε hB hε hε'
  obtain ⟨X3, h3⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨C, max (max X1 X3) 1, hC, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hx4 : 1 ≤ X := (le_max_right _ _).trans hX
  have e := hs X hx1 W hW1 hW2 u hu1 hu2
  set Y := windowY X ε with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx4 (by linarith)
  have hY0 : 0 ≤ Y := by linarith
  have hL2 : (2 : ℝ) ≤ Real.log X ^ B := h3 X hx3
  have hP16 : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 / 16 := by
    rw [zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (Real.log X ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) hL2 4
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have huY : u ≤ 3 * Y / 16 := by
    have : W ≤ Y / 16 := hW2.trans (by nlinarith)
    linarith
  set K := (u / Real.sqrt Y + 1) * (Real.log (4 * Y) + 1) with hK
  set T : ℝ → ℝ := fun t => ‖∑ m ∈ (Finset.range (⌊Real.sqrt (4 * Y)⌋₊ + 1)).filter
    (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ Real.sqrt Y ≤ m),
      squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m‖ ^ 2 with hT
  have hTi (a b : ℝ) : IntervalIntegrable T volume a b :=
    windowFilter_integrable _ (fun m : ℕ => Real.sqrt Y ≤ m) u a b _
  have hz : (∫ t in Y / 2..Y - 2 * u, T t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => ?_)]
    · simp
    rw [Set.uIcc_of_le (by linarith)] at ht
    simp only [hT]
    rw [window_tail_eq_zero hY0 (by linarith [ht.2, hu0, (Real.rpow_pos_of_pos
      (by linarith : (0 : ℝ) < Y) (3 / 5 : ℝ)).trans_le hu1]), norm_zero]
    norm_num
  have hb : (∫ t in Y - 2 * u..Y, T t) ≤ ∫ t in Y - 2 * u..Y, K ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) (hTi _ _)
      intervalIntegrable_const (fun t _ => ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (leaf_window_tail_pointwise χ Y t u hY1 hu0) 2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (hTi (Y / 2) (Y - 2 * u))
    (hTi (Y - 2 * u) Y), hz, zero_add]
  calc _ ≤ (Y - (Y - 2 * u)) * K ^ 2 := hb
    _ = 2 * u * K ^ 2 := by ring
    _ ≤ _ := e

end LeanLab.KumchevLiu2007.BlockSplit628
