import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer

/-!
Kumchev and Liu 2007, P0088 page 15, removal of the factor 1 / log m by
freezing it at log sqrt t in each window. The freezing error is a pointwise
leaf; integration and the size comparison are proved.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

/-- LEAF: freezing log m at log sqrt t in one window, P0088 page 15. Class MEDIUM.
For Y at least 16, t at least Y/4 and u from 0 to Y, every m of the window has
sqrt t < m at most sqrt (t + u), so 0 < log m - log sqrt t is at most 2u / Y,
both logarithms are at least log Y / 4, each coefficient has norm at most
3 log Y, and there are at most u / sqrt Y + 1 terms. -/
theorem leaf_log_freeze_pointwise {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y t u : ℝ) (hY : 16 ≤ Y) (ht : Y / 4 ≤ t) (hu : 0 ≤ u) (huY : u ≤ Y) :
    ‖(∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
            ((Real.log (m : ℝ) : ℝ) : ℂ)) -
      (∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m) /
        ((Real.log (Real.sqrt t) : ℝ) : ℂ)‖ ≤
      96 * u * (u / Real.sqrt Y + 1) / (Y * Real.log Y) := by
  classical
  set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) with hS
  set a := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) with ha
  set c := Real.log (Real.sqrt t) with hcdef
  have hYp : 0 < Y := by linarith
  have ht0 : 0 < t := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hlog16 : Real.log 16 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hlog16' : 2 * Real.log 4 = Real.log 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl4 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hlgY : 1 ≤ Real.log Y := by linarith
  have hc : Real.log Y / 4 ≤ c := by
    have e : c = Real.log t / 2 := Real.log_sqrt ht0.le
    have : Real.log (Y / 4) ≤ Real.log t := Real.log_le_log (by linarith) ht
    rw [Real.log_div hYp.ne' (by norm_num)] at this
    rw [e]; linarith
  have hc0 : 0 < c := by linarith
  set B0 := 96 * u / (Y * Real.log Y) with hB0
  have hterm : ∀ m ∈ S, ‖a m / ((Real.log (m : ℝ) : ℝ) : ℂ) - a m / ((c : ℝ) : ℂ)‖ ≤ B0 := by
    intro m hm
    obtain ⟨hmw, h1, h2⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, _, hmY⟩ := (Finset.mem_filter.mp hmw)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hmt : Real.sqrt t < m := by
      rw [Real.sqrt_lt' (by linarith [hst])]; exact h1
    have hmpos : 0 < (m : ℝ) := hst.trans hmt
    have hlm : c < Real.log m := Real.log_lt_log hst hmt
    have hlm0 : 0 < Real.log m := hc0.trans hlm
    -- log m - c ≤ 2u/Y
    have hdiff : Real.log m - c ≤ 2 * u / Y := by
      have e1 : Real.log m - c = Real.log (m / Real.sqrt t) := by
        rw [Real.log_div hmpos.ne' hst.ne']
      have e2 := Real.log_le_sub_one_of_pos (div_pos hmpos hst)
      have hsq := Real.sq_sqrt ht0.le
      have hprod : (m - Real.sqrt t) * (2 * Real.sqrt t) ≤ u := by nlinarith
      have h3 : m / Real.sqrt t - 1 ≤ u / (2 * t) := by
        rw [div_sub_one hst.ne', div_le_div_iff₀ hst (by positivity)]
        nlinarith
      have h4 : u / (2 * t) ≤ 2 * u / Y := by
        rw [div_le_div_iff₀ (by positivity) hYp]; nlinarith
      linarith
    have hinv : |(Real.log m)⁻¹ - c⁻¹| ≤ 32 * u / (Y * Real.log Y ^ 2) := by
      have e : (Real.log m)⁻¹ - c⁻¹ = -((Real.log m - c) / (Real.log m * c)) := by
        field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
      have hden : Real.log Y ^ 2 / 16 ≤ Real.log m * c := by
        have := mul_le_mul (hc.trans hlm.le) hc (by linarith) hlm0.le
        nlinarith
      calc (Real.log m - c) / (Real.log m * c) ≤ (2 * u / Y) / (Real.log Y ^ 2 / 16) :=
            div_le_div₀ (by positivity) hdiff (by positivity) hden
        _ = 32 * u / (Y * Real.log Y ^ 2) := by field_simp; ring
    have ham : ‖a m‖ ≤ 3 * Real.log Y := by
      have hlmY : Real.log m ≤ Real.log Y / 2 := by
        rw [← Real.log_sqrt hYp.le]; exact Real.log_le_log hmpos hmY.le
      unfold a squareCharacterCoefficient
      refine (norm_sub_le _ _).trans ?_
      have k1 : ‖((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤ Real.log m := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc ArithmeticFunction.vonMangoldt m * ‖χ m‖ ≤ ArithmeticFunction.vonMangoldt m * 1 :=
              mul_le_mul_of_nonneg_left (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log m := by rw [mul_one]; exact ArithmeticFunction.vonMangoldt_le_log
      have k2 : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
      linarith
    have hnorm : ‖a m / ((Real.log (m : ℝ) : ℝ) : ℂ) - a m / ((c : ℝ) : ℂ)‖ =
        ‖a m‖ * |(Real.log m)⁻¹ - c⁻¹| := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_sub, norm_mul, ← Complex.ofReal_inv,
        ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm]
    calc ‖a m‖ * |(Real.log m)⁻¹ - c⁻¹| ≤ 3 * Real.log Y * (32 * u / (Y * Real.log Y ^ 2)) :=
          mul_le_mul ham hinv (abs_nonneg _) (by positivity)
      _ = B0 := by rw [hB0]; field_simp; ring
  -- count
  have hcard : (S.card : ℝ) ≤ u / Real.sqrt Y + 1 := by
    rcases S.eq_empty_or_nonempty with he | hne
    · rw [he, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨m0, hm0⟩ := hne
    have hlo : ∀ m ∈ S, Real.sqrt t ≤ m := by
      intro m hm
      obtain ⟨_, h1, _⟩ := Finset.mem_filter.mp hm
      exact (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr h1.le
    have hhi : ∀ m ∈ S, (m : ℝ) ≤ Real.sqrt (t + u) := by
      intro m hm
      obtain ⟨_, _, hb⟩ := Finset.mem_filter.mp hm
      exact Real.le_sqrt_of_sq_le hb
    have hsub : S ⊆ Finset.Icc ⌈Real.sqrt t⌉₊ ⌊Real.sqrt (t + u)⌋₊ := by
      intro m hm
      rw [Finset.mem_Icc]
      exact ⟨Nat.ceil_le.mpr (hlo m hm), Nat.le_floor (hhi m hm)⟩
    have hc' := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc'
    have hab : ⌈Real.sqrt t⌉₊ ≤ ⌊Real.sqrt (t + u)⌋₊ + 1 :=
      (Nat.ceil_le.mpr (hlo m0 hm0)).trans ((Nat.le_floor (hhi m0 hm0)).trans (Nat.le_succ _))
    have hc'' : (S.card : ℝ) ≤ (⌊Real.sqrt (t + u)⌋₊ : ℝ) + 1 - ⌈Real.sqrt t⌉₊ := by
      have : ((⌊Real.sqrt (t + u)⌋₊ + 1 - ⌈Real.sqrt t⌉₊ : ℕ) : ℝ) =
          (⌊Real.sqrt (t + u)⌋₊ : ℝ) + 1 - ⌈Real.sqrt t⌉₊ := by
        rw [Nat.cast_sub hab]; push_cast; ring
      rw [← this]; exact_mod_cast hc'
    have hfl : (⌊Real.sqrt (t + u)⌋₊ : ℝ) ≤ Real.sqrt (t + u) := Nat.floor_le (Real.sqrt_nonneg _)
    have hce : Real.sqrt t ≤ (⌈Real.sqrt t⌉₊ : ℝ) := Nat.le_ceil _
    have hdiff : Real.sqrt (t + u) - Real.sqrt t ≤ u / Real.sqrt Y := by
      have e1 := Real.sq_sqrt (show 0 ≤ t + u by linarith)
      have e2 := Real.sq_sqrt ht0.le
      have hge : Real.sqrt t ≤ Real.sqrt (t + u) := Real.sqrt_le_sqrt (by linarith)
      have key : (Real.sqrt (t + u) - Real.sqrt t) * (2 * Real.sqrt t) ≤ u := by nlinarith
      have hYt : Real.sqrt Y ≤ 2 * Real.sqrt t := by
        rw [show 2 * Real.sqrt t = Real.sqrt (4 * t) by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYp
      rw [le_div_iff₀ hsY]
      calc (Real.sqrt (t + u) - Real.sqrt t) * Real.sqrt Y
          ≤ (Real.sqrt (t + u) - Real.sqrt t) * (2 * Real.sqrt t) :=
            mul_le_mul_of_nonneg_left hYt (by linarith)
        _ ≤ u := key
    linarith
  have hsum : (∑ m ∈ S, a m / ((Real.log (m : ℝ) : ℝ) : ℂ)) - (∑ m ∈ S, a m) / ((c : ℝ) : ℂ) =
      ∑ m ∈ S, (a m / ((Real.log (m : ℝ) : ℝ) : ℂ) - a m / ((c : ℝ) : ℂ)) := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hB00 : 0 ≤ B0 := by rw [hB0]; positivity
  calc _ ≤ ∑ m ∈ S, ‖a m / ((Real.log (m : ℝ) : ℝ) : ℂ) - a m / ((c : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ S, B0 := Finset.sum_le_sum hterm
    _ = S.card * B0 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (u / Real.sqrt Y + 1) * B0 := mul_le_mul_of_nonneg_right hcard hB00
    _ = 96 * u * (u / Real.sqrt Y + 1) / (Y * Real.log Y) := by rw [hB0]; ring

/-- Removal of the factor 1 / log m, exact twin of leaf_vonMangoldt_div_log_energy.
CONDITIONAL ON leaf_log_freeze_pointwise. Pointwise the frozen sum has
1 / log sqrt t at most 7 / (log X), squared at most 48 / log^2 X; the freezing
error integrates to (3Y/2) R^2, at most 497664 W^2 P^(-4). -/
theorem vonMangoldt_div_log_energy_of_freeze (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
            ((Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨X1, h1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B) (by norm_num : (0 : ℝ) < 7 / 12)).bound
      (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨X3, h3⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨497664, max (max X1 X3) 4096, by norm_num, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX4 : 4096 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set L := Real.log X with hLdef
  have hL0 : 0 < L := Real.log_pos (by linarith)
  set Y := windowY X ε with hYdef
  have hYp : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY16 : 16 ≤ Y := by
    have h1' : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have h2 : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX4 (by norm_num)
    have h3' : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < P := zpow_pos hLB _
  have hPeq : P * L ^ (4 * B) = 1 := by
    rw [hPdef, zpow_neg, zpow_ofNat, mul_comm (4 : ℝ) B, Real.rpow_mul hL0.le,
      Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hLB 4).ne'
  have hP16 : P ≤ 1 / 16 := by
    rw [hPdef, zpow_neg, zpow_ofNat, one_div]
    apply inv_anti₀ (by norm_num)
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (L ^ B) ^ 4 := pow_le_pow_left₀ (by norm_num) (h3 X hx3) 4
  have hYP : 1 ≤ Y * P := by
    have hlo : L ^ (4 * B) ≤ X ^ (7 / 12 : ℝ) := by
      have := h1 X hx1
      rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at this
    have hXY : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have := mul_le_mul_of_nonneg_left (hlo.trans hXY) hP0.le
    linarith
  have hlogY : (7 / 12) * L ≤ Real.log Y := by
    rw [hYdef, windowY, Real.log_rpow hX0]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ ε / 2) hL0.le
    linarith only [this]
  have hlog16 : Real.log 16 ≤ Real.log Y := Real.log_le_log (by norm_num) hY16
  have hlog16' : 2 * Real.log 4 = Real.log 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlgY1 : 1 ≤ Real.log Y := by
    have : (1 : ℝ) < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    linarith
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hYp.le _).trans hu1
  have hW0 : 0 ≤ W := by linarith
  have huYP : u ≤ 3 * (Y * P) := by linarith
  have huY : u ≤ Y := by
    have := mul_le_mul_of_nonneg_left hP16 hYp.le; linarith
  set a := squareCharacterCoefficient χ
    (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) with ha
  set R := 96 * u * (u / Real.sqrt Y + 1) / (Y * Real.log Y) with hR
  have hI : ∀ c : ℕ → ℂ, IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) volume (Y / 4) Y := by
    intro c
    have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
      simp_rw [Finset.sum_filter]
      refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
  -- pointwise
  have hpt : ∀ t ∈ Set.Icc (Y / 4) Y,
      ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        a m / ((Real.log (m : ℝ) : ℝ) : ℂ)‖ ^ 2 ≤
      96 / L ^ 2 * ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m‖ ^ 2 + 2 * R ^ 2 := by
    intro t ht
    set D := ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
      a m / ((Real.log (m : ℝ) : ℝ) : ℂ)
    set A := ∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
    set c := Real.log (Real.sqrt t)
    have ht0 : 0 < t := by linarith [ht.1]
    have hc : Real.log Y / 4 ≤ c := by
      have e : c = Real.log t / 2 := Real.log_sqrt ht0.le
      have : Real.log (Y / 4) ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      rw [Real.log_div hYp.ne' (by norm_num)] at this
      rw [e]; linarith
    have hc0 : 0 < c := by linarith
    have hcL : 7 / 48 * L ≤ c := by linarith
    have hfr := leaf_log_freeze_pointwise χ Y t u hY16 ht.1 hu0 huY
    have hAc : ‖A / ((c : ℝ) : ℂ)‖ = ‖A‖ / c := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc0.le]
    have hsplit : ‖D‖ ≤ ‖A‖ / c + R := by
      have := norm_le_insert' D (A / ((c : ℝ) : ℂ))
      rw [hAc] at this
      linarith
    have hAcL : (‖A‖ / c) ^ 2 ≤ 48 / L ^ 2 * ‖A‖ ^ 2 := by
      have hc2 : (7 / 48 * L) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hcL 2
      calc (‖A‖ / c) ^ 2 = ‖A‖ ^ 2 / c ^ 2 := div_pow _ _ _
        _ ≤ ‖A‖ ^ 2 / (7 / 48 * L) ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hc2
        _ = 2304 / 49 * (‖A‖ ^ 2 / L ^ 2) := by field_simp; ring
        _ ≤ 48 * (‖A‖ ^ 2 / L ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 48 / L ^ 2 * ‖A‖ ^ 2 := by ring
    have hR0 : 0 ≤ R := by
      rw [hR]; apply div_nonneg (by positivity) (by positivity)
    calc ‖D‖ ^ 2 ≤ (‖A‖ / c + R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsplit 2
      _ ≤ 2 * (‖A‖ / c) ^ 2 + 2 * R ^ 2 := by
          have h2 := two_mul_le_add_sq (‖A‖ / c) R
          have e : (‖A‖ / c + R) ^ 2 = (‖A‖ / c) ^ 2 + R ^ 2 + 2 * (‖A‖ / c) * R := by ring
          rw [e]; linarith only [h2]
      _ ≤ 2 * (48 / L ^ 2 * ‖A‖ ^ 2) + 2 * R ^ 2 := by linarith
      _ = 96 / L ^ 2 * ‖A‖ ^ 2 + 2 * R ^ 2 := by ring
  have hE := intervalIntegral.integral_mono_on (by linarith) (hI _)
    (((hI a).const_mul (96 / L ^ 2)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add ((hI a).const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hE
  -- size of the freezing error
  set v := u / Y with hv
  have hYv : Y * v = u := by rw [hv]; field_simp
  set s := u / Real.sqrt Y with hs
  have hs2 : s ^ 2 = u * v := by
    rw [hs, hv, div_pow, Real.sq_sqrt hYp.le]; ring
  have hRle : R ≤ 96 * (s + 1) * v := by
    rw [hR, show 96 * (s + 1) * v = 96 * u * (s + 1) / (Y * 1) by rw [hv]; ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left hlgY1 hYp.le
  have hR0 : 0 ≤ R := by rw [hR]; apply div_nonneg (by positivity) (by positivity)
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  have hv3 : v ≤ 3 * P := by rw [hv, div_le_iff₀ hYp]; linarith
  have hvv : v ^ 2 ≤ P := by
    have h9 : v ^ 2 ≤ (3 * P) ^ 2 := pow_le_pow_left₀ hv0 hv3 2
    have hP9 : 9 * P ^ 2 ≤ P := by nlinarith only [hP16, hP0]
    linarith only [h9, hP9]
  have hvP : v ≤ u * P := by
    rw [hv, div_le_iff₀ hYp]
    have := mul_le_mul_of_nonneg_left hYP hu0
    linarith only [this]
  have hsize : (Y - Y / 4) * (2 * R ^ 2) ≤ 497664 * (W ^ 2 * P) := by
    have hR2 : R ^ 2 ≤ (96 * (s + 1) * v) ^ 2 := pow_le_pow_left₀ hR0 hRle 2
    have hsq : (s + 1) ^ 2 ≤ 2 * (u * v + 1) := by
      have h := two_mul_le_add_sq s 1
      have e : (s + 1) ^ 2 = s ^ 2 + 1 + 2 * s * 1 := by ring
      rw [e, hs2]; linarith only [h, hs2]
    have step1 : (Y - Y / 4) * (2 * R ^ 2) ≤ 3 / 2 * 9216 * (s + 1) ^ 2 * v * u := by
      have : (Y - Y / 4) * (2 * (96 * (s + 1) * v) ^ 2) =
          3 / 2 * 9216 * (s + 1) ^ 2 * v * (Y * v) := by ring
      rw [hYv] at this
      rw [← this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have step2 : 3 / 2 * 9216 * (s + 1) ^ 2 * v * u ≤ 3 / 2 * 9216 * (2 * (u * v + 1)) * v * u := by
      have : 0 ≤ v * u := mul_nonneg hv0 hu0
      have := mul_le_mul_of_nonneg_right hsq this
      linarith only [this]
    have step3 : 3 / 2 * 9216 * (2 * (u * v + 1)) * v * u = 27648 * (u ^ 2 * v ^ 2 + u * v) := by
      ring
    have hu2W : u ^ 2 ≤ 9 * W ^ 2 := by
      have := pow_le_pow_left₀ hu0 hu2 2; linarith only [this]
    have t1 : u ^ 2 * v ^ 2 ≤ u ^ 2 * P := mul_le_mul_of_nonneg_left hvv (sq_nonneg u)
    have t2 : u * v ≤ u ^ 2 * P := by
      have := mul_le_mul_of_nonneg_left hvP hu0
      linarith only [this]
    have t3 : u ^ 2 * P ≤ 9 * W ^ 2 * P := mul_le_mul_of_nonneg_right hu2W hP0.le
    linarith
  have hEA : 0 ≤ additiveSquareEnergy Y u a :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hEA' : 96 / L ^ 2 * additiveSquareEnergy Y u a ≤
      497664 * (additiveSquareEnergy Y u a / L ^ 2) := by
    rw [show 96 / L ^ 2 * additiveSquareEnergy Y u a = 96 * (additiveSquareEnergy Y u a / L ^ 2)
      by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hEA (sq_nonneg _))
  calc additiveSquareEnergy Y u (fun m => a m / ((Real.log (m : ℝ) : ℝ) : ℂ))
      ≤ 96 / L ^ 2 * additiveSquareEnergy Y u a + (Y - Y / 4) * (2 * R ^ 2) := hE
    _ ≤ 497664 * (additiveSquareEnergy Y u a / L ^ 2) + 497664 * (W ^ 2 * P) := by linarith
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
