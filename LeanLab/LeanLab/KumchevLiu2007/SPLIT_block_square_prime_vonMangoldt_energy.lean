import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer
import LeanLab.KumchevLiu2007.VonMangoldtWindow870
import LeanLab.KumchevLiu2007.VonMangoldtWide870

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15, the prime part
of the rough weight. The fixed window prime energy splits into the von Mangoldt
form of Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, and the removal of the
von Mangoldt weight. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

-- ============================================================================
-- Private helpers transplanted from the branch
-- omos/fix-claude-KumchevLiu2007-S1-01-p10 modules SPLIT_block_square_log_freeze,
-- SPLIT_block_square_prime_power_parts and SPLIT_block_square_prime_weight_removal_parts.
-- Those modules are not on main, so their content is restated here as private
-- helpers above their user; the statements and proofs are theirs, except
-- leaf_prime_power_pointwise, which is proved here.
-- ============================================================================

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

/-- For `n` at least one and `0 ≤ a ≤ b`, the gap `b ^ n - a ^ n` is at least
`n * a ^ (n - 1) * (b - a)`. -/
private lemma pow_sub_pow_ge_mul (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (n : ℝ) * a ^ (n - 1) * (b - a) ≤ b ^ n - a ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ j =>
      have hb0 : (0 : ℝ) ≤ b := ha.trans hab
      have hP : (0 : ℝ) ≤ b - a := by linarith
      have hle : a ^ (j + 1) ≤ b * a ^ j := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hab (pow_nonneg ha j)
      have ih' : ((j : ℝ) + 1) * a ^ j * (b - a) ≤ b ^ (j + 1) - a ^ (j + 1) := by
        simpa using ih
      have hs1 : b * (((j : ℝ) + 1) * a ^ j * (b - a)) ≤
          b * (b ^ (j + 1) - a ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left ih' hb0
      have h3 : ((j : ℝ) + 1) * a ^ (j + 2 - 1) * (b - a) ≤
          ((j : ℝ) + 1) * (b * a ^ j) * (b - a) := by
        have e : j + 2 - 1 = j + 1 := by omega
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by positivity)) hP
      have h3' : ((j : ℝ) + 1) * a ^ (j + 1) * (b - a) ≤
          ((j : ℝ) + 1) * (b * a ^ j) * (b - a) := by
        have e : j + 2 - 1 = j + 1 := by omega
        rw [← e]
        exact h3
      calc ((j + 2 : ℕ) : ℝ) * a ^ (j + 2 - 1) * (b - a)
          = ((j : ℝ) + 1) * a ^ (j + 1) * (b - a) + a ^ (j + 1) * (b - a) := by
            have e : j + 2 - 1 = j + 1 := by omega
            rw [e]; push_cast; ring
        _ ≤ ((j : ℝ) + 1) * (b * a ^ j) * (b - a) + a ^ (j + 1) * (b - a) := by linarith
        _ = b * (((j : ℝ) + 1) * a ^ j * (b - a)) + a ^ (j + 1) * (b - a) := by ring
        _ ≤ b * (b ^ (j + 1) - a ^ (j + 1)) + a ^ (j + 1) * (b - a) := by linarith
        _ = b ^ (j + 2) - a ^ (j + 2) := by ring

/-- A natural interval `(a, b]` has at most `b - a` elements. -/
private lemma card_Ioc_le (a b : ℕ) : (Finset.Ioc a b).card ≤ b - a := by
  have hsub : Finset.Ioc a b ⊆ (Finset.range (b - a)).image (fun i => a + 1 + i) := by
    intro x hx
    rw [Finset.mem_Ioc] at hx
    exact Finset.mem_image.mpr ⟨x - (a + 1), by rw [Finset.mem_range]; omega, by omega⟩
  calc (Finset.Ioc a b).card ≤ ((Finset.range (b - a)).image (fun i => a + 1 + i)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (b - a)).card := Finset.card_image_le
    _ = b - a := Finset.card_range _

/-- A natural interval `[a, b]` has at most `b + 1 - a` elements. -/
private lemma card_Icc_le (a b : ℕ) : (Finset.Icc a b).card ≤ b + 1 - a := by
  have hsub : Finset.Icc a b ⊆ (Finset.range (b + 1 - a)).image (fun i => a + i) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact Finset.mem_image.mpr ⟨x - a, by rw [Finset.mem_range]; omega, by omega⟩
  calc (Finset.Icc a b).card ≤ ((Finset.range (b + 1 - a)).image (fun i => a + i)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (b + 1 - a)).card := Finset.card_image_le
    _ = b + 1 - a := Finset.card_range _

/-- LEAF: count of prime powers in one window, P0088 page 15. Class MEDIUM.
For t at least Y/4 the m of the window lie in an interval of length at most
u / sqrt Y above sqrt Y / 2. For each exponent k from 2 to log_2 sqrt Y the
k-th powers there number at most that length over k (sqrt Y / 2) ^ (1 - 1/k)
plus one, and each prime power has weight Lambda(m) / log m = 1/k at most 1/2. -/
theorem leaf_prime_power_pointwise {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y t u : ℝ) (hY : 16 ≤ Y) (ht : Y / 4 ≤ t) (hu : 0 ≤ u) :
    ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        (if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ≤
      (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y := by
  classical
  set S := (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) with hS
  set N := S.filter (fun m : ℕ => IsPrimePow m ∧ ¬ m.Prime) with hN
  have hYp : 0 < Y := by linarith
  have hY0 : 0 ≤ Y := le_of_lt hYp
  have ht0 : 0 < t := by linarith
  have hY4 : (0 : ℝ) ≤ Y / 4 := by linarith
  have hY4' : (0 : ℝ) < Y / 4 := by linarith
  have htu : t ≤ t + u := by linarith
  have hex : ∀ m ∈ N, ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ p ^ k = m := by
    intro m hm
    obtain ⟨hmS, hpp, hnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, k, hp, hk0, hpk⟩ := (isPrimePow_nat_iff m).mp hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact absurd (hpk ▸ hp) hnp
      · exact h
    exact ⟨p, k, hp, hk2, hpk⟩
  have hterm : ∀ m ∈ N, ‖(if IsPrimePow m ∧ ¬ m.Prime then
      ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ≤ 1 / 2 := by
    intro m hm
    obtain ⟨hmS, hpp, hnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨p, k, hp, hk2, hpk⟩ := hex m hm
    have hk0 : k ≠ 0 := by omega
    have hp2 : (2 : ℕ) ≤ p := hp.two_le
    have hΛ : ArithmeticFunction.vonMangoldt m = Real.log (p : ℝ) := by
      rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow hk0,
        ArithmeticFunction.vonMangoldt_apply_prime hp]
    have hlogm : Real.log (m : ℝ) = (k : ℝ) * Real.log (p : ℝ) := by
      rw [← hpk]
      push_cast
      rw [Real.log_pow]
    have hreal : ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) = (k : ℝ)⁻¹ := by
      rw [hΛ, hlogm]
      have hlogp : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      have hkR' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
      field_simp
    have hval : ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) =
        (((k : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [hreal]
    have hχ : ‖χ m‖ ≤ 1 := χ.norm_le_one _
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hinv : (k : ℝ)⁻¹ ≤ 1 / 2 := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h3 := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2
      simpa using h3
    rw [if_pos ⟨hpp, hnp⟩, hval, norm_mul]
    have hn1 : ‖(((k : ℝ)⁻¹ : ℝ) : ℂ)‖ = (k : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hn1]
    exact (mul_le_mul hinv hχ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hk_le : ∀ m ∈ N, ∀ p k : ℕ, p.Prime → p ^ k = m → k ≤ ⌊Real.log Y⌋₊ := by
    intro m hm p k hp hpk
    obtain ⟨hmS, hpp, hnp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmW, h1, h2⟩ := Finset.mem_filter.mp hmS
    obtain ⟨-, hge, hlt⟩ := Finset.mem_filter.mp hmW
    have hsqrt : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYp
    have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le (by linarith : (0 : ℝ) < Real.sqrt Y / 2) hge
    have hp2 : (2 : ℕ) ≤ p := hp.two_le
    have h1' : Real.log ((2 : ℝ) ^ k) ≤ Real.log (m : ℝ) := by
      refine Real.log_le_log (by positivity) ?_
      rw [← hpk]
      push_cast
      exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp2) k
    have h2' : Real.log (m : ℝ) < Real.log (Real.sqrt Y) := Real.log_lt_log hm0 hlt
    rw [Real.log_pow] at h1'
    rw [Real.log_sqrt hY0] at h2'
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hkR : (k : ℝ) ≤ Real.log Y := by nlinarith
    exact Nat.le_floor hkR
  set K : ℕ := ⌊Real.log Y⌋₊ + 1 with hKdef
  have hlogY1 : (1 : ℝ) ≤ Real.log Y := by
    have h16 : Real.log 16 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
    have h16' : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    nlinarith [Real.log_two_gt_d9]
  have hK1 : ((K - 1 : ℕ) : ℝ) ≤ Real.log Y := by
    have h1 : ((⌊Real.log Y⌋₊ : ℕ) : ℝ) ≤ Real.log Y := Nat.floor_le (by linarith)
    have h2 : K - 1 = ⌊Real.log Y⌋₊ := by simp [hKdef]
    rw [h2]; exact h1
  have hfib : ∀ k ∈ Finset.Icc 2 K,
      ((N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card : ℝ) ≤
        u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1 := by
    intro k hk
    obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
    have hk0 : k ≠ 0 := by omega
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    set nr : ℝ := 2 * (k : ℝ) with hnrdef
    have hnr0 : 0 < nr := by rw [hnrdef]; positivity
    set A : ℝ := t ^ (1 / nr) with hAdef
    set B : ℝ := (t + u) ^ (1 / nr) with hBdef
    have hA0 : 0 ≤ A := Real.rpow_nonneg ht0.le _
    have hB0 : 0 ≤ B := Real.rpow_nonneg (by linarith) _
    have hAn : A ^ nr = t := by
      rw [hAdef, ← Real.rpow_mul ht0.le, one_div, inv_mul_cancel₀ hnr0.ne', Real.rpow_one]
    have hBn : B ^ nr = t + u := by
      rw [hBdef, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ t + u), one_div,
        inv_mul_cancel₀ hnr0.ne', Real.rpow_one]
    have hAB : A ≤ B := by
      rw [hAdef, hBdef]
      exact Real.rpow_le_rpow ht0.le htu (by positivity)
    have hnat : ((2 * k : ℕ) : ℝ) = nr := by rw [hnrdef]; push_cast; ring
    have hsub : N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m) ⊆
        (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).image (fun p => p ^ k) := by
      intro m hm
      obtain ⟨hmN, p, hp, hpk⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmS, hpp, hnp⟩ := Finset.mem_filter.mp hmN
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hmS
      have hpnn : (0 : ℝ) ≤ (p : ℝ) := by positivity
      have hpn : ((p : ℝ)) ^ nr = (m : ℝ) ^ 2 := by
        rw [hnrdef]
        rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        have hm_cast : ((p : ℝ)) ^ k = (m : ℝ) := by rw [← hpk]; push_cast; ring
        rw [show 2 * k = k + k by ring, pow_add, hm_cast, sq]
      refine Finset.mem_image.mpr ⟨p, ?_, hpk⟩
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · rw [Nat.floor_lt hA0]
        by_contra h
        push_neg at h
        have hle : ((p : ℝ)) ^ nr ≤ A ^ nr := Real.rpow_le_rpow hpnn h hnr0.le
        rw [hAn, hpn] at hle
        linarith
      · refine Nat.le_floor ?_
        by_contra h
        push_neg at h
        have hlt2 : B ^ nr < ((p : ℝ)) ^ nr := Real.rpow_lt_rpow hB0 h hnr0
        rw [hBn, hpn] at hlt2
        linarith
    have hcard : ((N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card : ℝ) ≤
        ((⌊B⌋₊ - ⌊A⌋₊ : ℕ) : ℝ) := by
      have h1 : (N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card ≤
          (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have h2 : (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).card ≤ ⌊B⌋₊ - ⌊A⌋₊ := card_Ioc_le _ _
      exact_mod_cast h1.trans h2
    have hle1 : ((⌊B⌋₊ - ⌊A⌋₊ : ℕ) : ℝ) ≤ B - A + 1 := by
      have hfl : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_le_floor hAB
      rw [Nat.cast_sub hfl]
      have h1 : ((⌊B⌋₊ : ℕ) : ℝ) ≤ B := Nat.floor_le hB0
      have h2 : A - 1 ≤ ((⌊A⌋₊ : ℕ) : ℝ) := by
        have h3 := Nat.lt_floor_add_one A
        linarith
      linarith
    have hle2 : B - A ≤ u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) := by
      have hgap := pow_sub_pow_ge_mul A B hA0 hAB (2 * k)
      have hAn' : A ^ (2 * k) = t := by
        rw [← Real.rpow_natCast, hnat]; exact hAn
      have hBn' : B ^ (2 * k) = t + u := by
        rw [← Real.rpow_natCast, hnat]; exact hBn
      rw [hAn', hBn'] at hgap
      have hAge : (Y / 4) ^ (1 / nr) ≤ A := by
        rw [hAdef]
        exact Real.rpow_le_rpow hY4 ht (by positivity)
      have hpow : ((Y / 4) ^ (1 / nr)) ^ (2 * k - 1) ≤ A ^ (2 * k - 1) :=
        pow_le_pow_left₀ (by positivity) hAge _
      have hexp : ((Y / 4) ^ (1 / nr)) ^ (2 * k - 1) = (Y / 4) ^ (1 - 1 / (2 * (k : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY4]
        congr 1
        rw [hnrdef]
        have h2k1 : (((2 * k - 1 : ℕ)) : ℝ) = 2 * (k : ℝ) - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
          ring
        rw [h2k1]
        have hkne : (k : ℝ) ≠ 0 := hkR.ne'
        field_simp
      rw [hexp] at hpow
      have hnn : (0 : ℝ) ≤ B - A := by linarith
      refine (le_div_iff₀ (by positivity : (0:ℝ) < 2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ))))).mpr ?_
      have hstep : ((2 * k : ℕ) : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ))) * (B - A) ≤
          ((2 * k : ℕ) : ℝ) * A ^ (2 * k - 1) * (B - A) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hnn
      nlinarith [hstep, hgap]
    linarith
  have hcardN : (N.card : ℝ) ≤ 2 * (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y := by
    have hsub : N ⊆ (Finset.Icc 2 K).biUnion
        (fun k => N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)) := by
      intro m hm
      obtain ⟨p, k, hp, hk2, hpk⟩ := hex m hm
      have hkK : k ≤ K := by
        have h1 := hk_le m hm p k hp hpk
        simp only [hKdef]
        omega
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkK⟩,
        Finset.mem_filter.mpr ⟨hm, ⟨p, hp, hpk⟩⟩⟩
    have hb1 : N.card ≤ ((Finset.Icc 2 K).biUnion
        (fun k => N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m))).card :=
      Finset.card_le_card hsub
    have hb2 : ((Finset.Icc 2 K).biUnion
        (fun k => N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m))).card ≤
        ∑ k ∈ Finset.Icc 2 K, (N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card :=
      Finset.card_biUnion_le
    have hb3 : ((∑ k ∈ Finset.Icc 2 K,
        (N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 2 K, (u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1) := by
      exact_mod_cast Finset.sum_le_sum hfib
    have hb4 : (∑ k ∈ Finset.Icc 2 K,
        (u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1) : ℝ) ≤
        2 * (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y := by
      have hY34 : (0 : ℝ) < Y ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hYp _
      have hstep1 : ∀ k ∈ Finset.Icc 2 K,
          u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1 ≤
            2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ)) + 1 := by
        intro k hk
        obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
        have hk0 : k ≠ 0 := by omega
        have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hexp : (3 / 4 : ℝ) ≤ 1 - 1 / (2 * (k : ℝ)) := by
          have h1 : 1 / (2 * (k : ℝ)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity : (0:ℝ) < 2 * (k:ℝ)) (by norm_num : (0:ℝ) < 4)]
            linarith
          linarith
        have hq : (Y / 4) ^ (3 / 4 : ℝ) ≤ (Y / 4) ^ (1 - 1 / (2 * (k : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ Y/4) hexp
        have h4 : (4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
          calc (4 : ℝ) ^ (3 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one 4
        have hq2 : Y ^ (3 / 4 : ℝ) / 4 ≤ (Y / 4) ^ (3 / 4 : ℝ) := by
          rw [Real.div_rpow hY0 (by norm_num : (0:ℝ) ≤ 4)]
          exact div_le_div_of_nonneg_left (Real.rpow_nonneg hY0 _)
            (Real.rpow_pos_of_pos (by norm_num) _) h4
        have hkey : u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) ≤
            u / (2 * (k : ℝ) * (Y / 4) ^ (3 / 4 : ℝ)) := by
          refine div_le_div_of_nonneg_left hu (by positivity) ?_
          exact mul_le_mul_of_nonneg_left hq (by positivity)
        have hkey2 : u / (2 * (k : ℝ) * (Y / 4) ^ (3 / 4 : ℝ)) ≤
            2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h1 : Y ^ (3 / 4 : ℝ) ≤ 4 * ((Y / 4) ^ (3 / 4 : ℝ)) := by linarith
          have h2 : u * ((k : ℝ) * Y ^ (3 / 4 : ℝ)) ≤
              u * ((k : ℝ) * (4 * ((Y / 4) ^ (3 / 4 : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ hu
            exact mul_le_mul_of_nonneg_left h1 hkR.le
          nlinarith [h2]
        linarith
      have hsum1 : ∑ k ∈ Finset.Icc 2 K,
          (u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1)
          ≤ ∑ k ∈ Finset.Icc 2 K, (2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ)) + 1) :=
        Finset.sum_le_sum hstep1
      have hsum2 : ∑ k ∈ Finset.Icc 2 K, (2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ)) + 1)
          ≤ 2 * u / Y ^ (3 / 4 : ℝ) * (∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹) +
            ((K - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib]
        have hcongr : ∑ k ∈ Finset.Icc 2 K, 2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ))
            = 2 * u / Y ^ (3 / 4 : ℝ) * ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          obtain ⟨hk2, hkK⟩ := Finset.mem_Icc.mp hk
          have hk0 : k ≠ 0 := by omega
          have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
          have hY34' : (Y : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := hY34.ne'
          field_simp
        rw [hcongr]
        have hcard : ∑ k ∈ Finset.Icc 2 K, (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have h1 : (Finset.Icc 2 K).card ≤ K - 1 := by
            have h2 : (Finset.Icc 2 K).card ≤ K + 1 - 2 := card_Icc_le 2 K
            omega
          exact_mod_cast h1
        linarith
      have hsum3 : ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ ≤ ((K - 1 : ℕ) : ℝ) / 2 := by
        have h : ∀ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
          intro k hk
          have h2' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
          have h3 := inv_anti₀ (by norm_num : (0:ℝ) < 2) h2'
          simpa using h3
        calc ∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹ ≤ ∑ k ∈ Finset.Icc 2 K, (1 / 2 : ℝ) :=
              Finset.sum_le_sum h
          _ ≤ ((K - 1 : ℕ) : ℝ) / 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have h1 : (Finset.Icc 2 K).card ≤ K - 1 := by
                have h2 : (Finset.Icc 2 K).card ≤ K + 1 - 2 := card_Icc_le 2 K
                omega
              have h2 : ((Finset.Icc 2 K).card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast h1
              nlinarith
      have hfin : 2 * u / Y ^ (3 / 4 : ℝ) * (((K - 1 : ℕ) : ℝ) / 2) + ((K - 1 : ℕ) : ℝ) ≤
          2 * (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y := by
        have hL0 : 0 ≤ Real.log Y := by linarith
        have hq : 0 ≤ u / Y ^ (3 / 4 : ℝ) := div_nonneg hu hY34.le
        have e : 2 * u / Y ^ (3 / 4 : ℝ) * (((K - 1 : ℕ) : ℝ) / 2) =
            u / Y ^ (3 / 4 : ℝ) * ((K - 1 : ℕ) : ℝ) := by
          field_simp
        rw [e]
        have h1 : u / Y ^ (3 / 4 : ℝ) * ((K - 1 : ℕ) : ℝ) ≤
            u / Y ^ (3 / 4 : ℝ) * Real.log Y :=
          mul_le_mul_of_nonneg_left hK1 hq
        have h2 : 0 ≤ u / Y ^ (3 / 4 : ℝ) * Real.log Y := mul_nonneg hq hL0
        nlinarith [h1, h2, hq, hL0, hK1]
      calc ∑ k ∈ Finset.Icc 2 K,
            (u / (2 * (k : ℝ) * (Y / 4) ^ (1 - 1 / (2 * (k : ℝ)))) + 1)
          ≤ ∑ k ∈ Finset.Icc 2 K, (2 * u / ((k : ℝ) * Y ^ (3 / 4 : ℝ)) + 1) := hsum1
        _ ≤ 2 * u / Y ^ (3 / 4 : ℝ) * (∑ k ∈ Finset.Icc 2 K, ((k : ℝ))⁻¹) +
              ((K - 1 : ℕ) : ℝ) := hsum2
        _ ≤ 2 * u / Y ^ (3 / 4 : ℝ) * (((K - 1 : ℕ) : ℝ) / 2) + ((K - 1 : ℕ) : ℝ) := by
            have hnn : (0 : ℝ) ≤ 2 * u / Y ^ (3 / 4 : ℝ) := div_nonneg (by linarith) hY34.le
            have hmul := mul_le_mul_of_nonneg_left hsum3 hnn
            linarith
        _ ≤ 2 * (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y := hfin
    have hcast1 : ((N.card : ℕ) : ℝ) ≤ (((Finset.Icc 2 K).biUnion
        (fun k => N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m))).card : ℝ) := by
      exact_mod_cast hb1
    have hcast2 : (((Finset.Icc 2 K).biUnion
        (fun k => N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m))).card : ℝ) ≤
        ((∑ k ∈ Finset.Icc 2 K,
          (N.filter (fun m : ℕ => ∃ p, p.Prime ∧ p ^ k = m)).card : ℕ) : ℝ) := by
      exact_mod_cast hb2
    linarith [hcast1, hcast2, hb3, hb4]
  have hsum_bound : ‖∑ m ∈ S, (if IsPrimePow m ∧ ¬ m.Prime then
        ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖
      ≤ (N.card : ℝ) / 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hsplit : ∑ m ∈ S, ‖(if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖
        = ∑ m ∈ N, ‖(if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro m hmS hmN
      have hnot : ¬ (IsPrimePow m ∧ ¬ m.Prime) := by
        intro h
        exact hmN (Finset.mem_filter.mpr ⟨hmS, h⟩)
      simp [hnot]
    rw [hsplit]
    calc ∑ m ∈ N, ‖(if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖
        ≤ ∑ m ∈ N, (1 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (N.card : ℝ) / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  refine hsum_bound.trans ?_
  linarith [hcardN]

/-- The prime power energy, exact twin of leaf_prime_power_energy.
CONDITIONAL ON leaf_prime_power_pointwise. The termwise bound squared times
3 Y / 4 is below 20 W^2 P^(-4), since log X ^ (4B + 2) is at most X ^ (7/48),
at most Y ^ (1/4), and W is at least Y ^ (5/8). -/
theorem prime_power_energy_of_pointwise (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X1, h1⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (4 * B + 2) (by norm_num : (0 : ℝ) < 7 / 48)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨20, max X1 4096, by norm_num, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans hX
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
    have h3 : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set r := Y ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hYp _
  have hr4 : r ^ 4 = Y := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]; norm_num
  have hr3 : Y ^ (3 / 4 : ℝ) = r ^ 3 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le]; norm_num
  have hr1 : 1 ≤ r := by
    by_contra h; push_neg at h
    have := pow_lt_one₀ hr0.le h (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have hW5 : r ^ 5 ≤ W ^ 2 := by
    have hw : Y ^ (5 / 8 : ℝ) ≥ 0 := Real.rpow_nonneg hYp.le _
    have e : (Y ^ (5 / 8 : ℝ)) ^ 2 = r ^ 5 := by
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hYp.le, ← Real.rpow_natCast,
        ← Real.rpow_mul hYp.le]; norm_num
    rw [← e]; exact pow_le_pow_left₀ hw hW1 2
  set P := (L ^ B) ^ (-4 : ℤ) with hPdef
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < P := zpow_pos hLB _
  have hPeq : P * L ^ (4 * B) = 1 := by
    rw [hPdef, zpow_neg, zpow_ofNat, mul_comm (4 : ℝ) B, Real.rpow_mul hL0.le,
      Real.rpow_ofNat]
    exact inv_mul_cancel₀ (pow_pos hLB 4).ne'
  have hlo : L ^ (4 * B + 2) ≤ X ^ (7 / 48 : ℝ) := by
    have := h1 X hx1
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at this
  have hXr : X ^ (7 / 48 : ℝ) ≤ r := by
    rw [hr, hYdef, windowY, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
  have hPL : L ^ 2 ≤ r * P := by
    have e : L ^ (4 * B + 2) = L ^ (4 * B) * L ^ 2 := by
      rw [Real.rpow_add hL0, Real.rpow_two]
    have h := (hlo.trans hXr)
    rw [e] at h
    have := mul_le_mul_of_nonneg_left h hP0.le
    rw [← mul_assoc, hPeq, one_mul] at this
    linarith
  have hlogY : Real.log Y ≤ L := by
    rw [hYdef, windowY, Real.log_rpow hX0]
    nlinarith
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hYp.le _).trans hu1
  set K := (u / Y ^ (3 / 4 : ℝ) + 2) * Real.log Y with hK
  have hpt : ∀ t ∈ Set.Icc (Y / 4) Y, ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        (if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2 ≤
        K ^ 2 := fun t ht =>
    pow_le_pow_left₀ (norm_nonneg _) (leaf_prime_power_pointwise χ Y t u hY16 ht.1 hu0) 2
  have hE : additiveSquareEnergy Y u
      (fun m => if IsPrimePow m ∧ ¬ m.Prime then
        ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
      (Y - Y / 4) * K ^ 2 := by
    have hint : IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
          (if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2)
        volume (Y / 4) Y := by
      have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
            (if IsPrimePow m ∧ ¬ m.Prime then
              ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖ ^ 2) := by
        simp_rw [Finset.sum_filter]
        refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
        refine Measurable.ite ?_ measurable_const measurable_const
        exact (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))
      refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖(if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)‖) ^ 2)).mono_fun'
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    have hm := intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const hpt
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  -- size: (3Y/4) K^2 ≤ 20 W^2 P
  have hKr : K = (u / r ^ 3 + 2) * Real.log Y := by rw [hK, hr3]
  have hY' : Y = r ^ 4 := hr4.symm
  have hlg : Real.log Y ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlogY0 hlogY 2
  have hlgr : Real.log Y ^ 2 ≤ r * P := hlg.trans hPL
  have hu2 : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have key : (Y - Y / 4) * K ^ 2 ≤ 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := by
    rw [hKr, show Y - Y / 4 = r ^ 4 - r ^ 4 / 4 by rw [hY']]
    have e : (r ^ 4 - r ^ 4 / 4) * ((u / r ^ 3 + 2) * Real.log Y) ^ 2 =
        3 / 4 * (u / r + 2 * r ^ 2) ^ 2 * Real.log Y ^ 2 := by
      field_simp; ring
    rw [e]
    have hdv : (u / r) ^ 2 = u ^ 2 / r ^ 2 := div_pow _ _ _
    have hsq0 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
      have h := two_mul_le_add_sq a b
      have e : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b := by ring
      rw [e]; linarith only [h]
    have hsq : (u / r + 2 * r ^ 2) ^ 2 ≤ 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) := by
      calc (u / r + 2 * r ^ 2) ^ 2 ≤ 2 * ((u / r) ^ 2 + (2 * r ^ 2) ^ 2) := hsq0 _ _
        _ = 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) := by rw [hdv]; ring
    have hl0 : 0 ≤ Real.log Y ^ 2 := sq_nonneg _
    calc 3 / 4 * (u / r + 2 * r ^ 2) ^ 2 * Real.log Y ^ 2
        ≤ 3 / 4 * (2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4)) * Real.log Y ^ 2 := by gcongr
      _ = 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := by ring
  have k1 : u ^ 2 / r ^ 2 * Real.log Y ^ 2 ≤ u ^ 2 * P := by
    have hq : Real.log Y ^ 2 / r ^ 2 ≤ P := by
      rw [div_le_iff₀ (pow_pos hr0 2)]
      have hrr : r ≤ r ^ 2 := by nlinarith only [hr1]
      have h' := mul_le_mul_of_nonneg_right hrr hP0.le
      linarith only [hlgr, h']
    calc u ^ 2 / r ^ 2 * Real.log Y ^ 2 = u ^ 2 * (Real.log Y ^ 2 / r ^ 2) := by ring
      _ ≤ u ^ 2 * P := mul_le_mul_of_nonneg_left hq (sq_nonneg u)
  have k2 : r ^ 4 * Real.log Y ^ 2 ≤ W ^ 2 * P := by
    calc r ^ 4 * Real.log Y ^ 2 ≤ r ^ 4 * (r * P) :=
          mul_le_mul_of_nonneg_left hlgr (pow_nonneg hr0.le 4)
      _ = r ^ 5 * P := by ring
      _ ≤ W ^ 2 * P := mul_le_mul_of_nonneg_right hW5 hP0.le
  have k3 : u ^ 2 * P ≤ 9 * W ^ 2 * P := by
    have := mul_le_mul_of_nonneg_right hu2 hP0.le; linarith
  have k4 : 0 ≤ W ^ 2 * P := mul_nonneg (sq_nonneg _) hP0.le
  calc _ ≤ (Y - Y / 4) * K ^ 2 := hE
    _ ≤ 3 / 2 * (u ^ 2 / r ^ 2 + 4 * r ^ 4) * Real.log Y ^ 2 := key
    _ = 3 / 2 * (u ^ 2 / r ^ 2 * Real.log Y ^ 2 + 4 * (r ^ 4 * Real.log Y ^ 2)) := by ring
    _ ≤ 20 * W ^ 2 * P := by linarith

/-- P0088 page 8 display 34 and page 2 display 5: for large X the cutoff
z0 = Y ^ (1/4) P ^ (-2) lies below every m of the square window, and every
such m is at least 2. -/
theorem eventually_z0_le_squareWindow (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ m ∈ squareWindow (windowY X ε),
      Task506b.z0 X B ε ≤ (m : ℝ) ∧ (2 : ℝ) ≤ m := by
  refine ⟨4096, fun X hX m hm => ?_⟩
  have hX0 : 0 < X := by linarith
  set Y := windowY X ε with hYdef
  have hY16 : 16 ≤ Y := by
    have h1 : X ^ (7 / 12 : ℝ) ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (4096 : ℝ) ^ (7 / 12 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hX (by norm_num)
    have h3 : (4096 : ℝ) ^ (7 / 12 : ℝ) = 128 := by
      rw [show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hY0 : 0 ≤ Y := by linarith
  have hm' := (Finset.mem_filter.mp hm).2.1
  set s := Y ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hY0 _
  have hs4 : s ^ 4 = Y := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hY0]
    norm_num
  have hsq : Real.sqrt Y = s ^ 2 := by
    rw [← hs4, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hs2 : 2 ≤ s := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h hs0 (by norm_num : (4 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have hL : 1 ≤ Real.log X ^ B := by
    have hl : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hX
    exact Real.one_le_rpow hl hB.le
  have hP : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ hL (by norm_num)
  have hz : Task506b.z0 X B ε = s * (Real.log X ^ B) ^ (-2 : ℤ) := rfl
  constructor
  · rw [hz]
    calc s * (Real.log X ^ B) ^ (-2 : ℤ) ≤ s * 1 := mul_le_mul_of_nonneg_left hP hs0
      _ ≤ s ^ 2 / 2 := by nlinarith
      _ = Real.sqrt Y / 2 := by rw [hsq]
      _ ≤ m := hm'
  · nlinarith

/-- P0088 page 15: on the square window, once the cutoff is below m and m is at
least 2, the prime coefficient is the von Mangoldt coefficient over log m minus
the prime powers with exponent at least two, each of weight Lambda(m) / log m. -/
theorem prime_coefficient_eq_vonMangoldt_div_log {q : ℕ} (χ : DirichletCharacter ℂ q)
    (X B ε : ℝ) (m : ℕ) (hz : Task506b.z0 X B ε ≤ (m : ℝ)) (hm : (2 : ℝ) ≤ m) :
    squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
        (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)) m =
      squareCharacterCoefficient χ
          (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
          ((Real.log (m : ℝ) : ℝ) : ℂ) -
        (if IsPrimePow m ∧ ¬ m.Prime then
          ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) := by
  have hlog : (Real.log (m : ℝ) : ℂ) ≠ 0 := by
    have := Real.log_pos (by linarith : (1 : ℝ) < m)
    exact_mod_cast this.ne'
  unfold squareCharacterCoefficient blockSquarePrimeWeight
  simp only [Complex.ofReal_div, Complex.ofReal_one]
  by_cases hp : m.Prime
  · have hΛ : ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) = ((Real.log (m : ℝ) : ℝ) : ℂ) := by
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hΛ]
    simp only [hp, hz, and_self, if_true, not_true_eq_false, and_false, if_false]
    generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
    split_ifs <;> field_simp <;> ring
  · simp only [hp, false_and, if_false, not_false_eq_true, and_true]
    by_cases hpp : IsPrimePow m
    · simp only [hpp, if_true]
      generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
      split_ifs <;> field_simp <;> ring
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      simp only [hpp, if_false, Complex.ofReal_zero, mul_zero, zero_mul]
      generalize ((Real.log (m : ℝ) : ℝ) : ℂ) = L at hlog ⊢
      split_ifs <;> field_simp <;> ring

/-- P0088 page 5 hypothesis A2.2: only coefficients inside the square window
enter the fixed window energy. -/
theorem additiveSquareEnergy_congr {Y u : ℝ} {a b : ℕ → ℂ}
    (h : ∀ m ∈ squareWindow Y, a m = b m) :
    additiveSquareEnergy Y u a = additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  congr 1
  ext t
  rw [Finset.sum_congr rfl (fun m hm => h m (Finset.mem_filter.mp hm).1)]

/-- P0088 page 5 hypothesis A2.2: the fixed window integrand is a bounded
measurable step function. -/
theorem additiveSquareEnergy_integrable (Y u : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
      volume (Y / 4) Y := by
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

/-- The fixed window energy is nonnegative for Y at least 0. -/
theorem additiveSquareEnergy_nonneg {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (c : ℕ → ℂ) :
    0 ≤ additiveSquareEnergy Y u c :=
  intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)

/-- P0088 page 5 hypothesis A2.2: the energy of a difference of coefficients is
at most twice the sum of the two energies. -/
theorem additiveSquareEnergy_sub_le {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (a b : ℕ → ℂ) :
    additiveSquareEnergy Y u (fun m => a m - b m) ≤
      2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  have ha := (additiveSquareEnergy_integrable Y u a).const_mul (2 : ℝ)
  have hb := (additiveSquareEnergy_integrable Y u b).const_mul (2 : ℝ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_mono_on (by linarith)
    (additiveSquareEnergy_integrable Y u _) (ha.add hb) (fun t _ => ?_)
  rw [Finset.sum_sub_distrib]
  set x := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), a m
  set y := ∑ m ∈ (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), b m
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- LEAF: P0088 page 15, partial summation removing the factor 1 / log m. Class MEDIUM.
For m in a window of length about u / sqrt Y near sqrt t, 1 / log m differs from
1 / log m0 at the left end by about u / (Y log^2 X); the von Mangoldt coefficient
has size at most log X. So the energy of the von Mangoldt coefficient over log m
is at most C times its energy over log^2 X plus the freezing error, which is
about u^4 / (Y^2 log^2 X) plus Y / log^2 X, below W^2 P^(-4). -/
theorem leaf_vonMangoldt_div_log_energy (B ε : ℝ)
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
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :=
  -- Split: freeze log m at log sqrt t, then integrate.
  vonMangoldt_div_log_energy_of_freeze B ε hB hε hε'

/-- LEAF: P0088 page 15, the prime powers with exponent at least two. Class MEDIUM.
Each has weight Lambda(m) / log m = 1 / k at most 1/2. On the square window an
m interval of length l near sqrt Y holds at most l / Y ^ (1/4) plus a multiple
of log X of them, so the energy is about u^2 / sqrt Y plus Y log^2 X, below
W^2 P^(-4) since W is at least Y ^ (5/8) and u at most 3 W. -/
theorem leaf_prime_power_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if IsPrimePow m ∧ ¬ m.Prime then
            ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
  -- Split: count per window, integrated over t from Y/4 to Y.
  prime_power_energy_of_pointwise B ε hB hε hε'

/-- P0088 page 15, the removal of the von Mangoldt weight, exact twin of
leaf_block_square_prime_weight_removal. CONDITIONAL ON
leaf_vonMangoldt_div_log_energy and leaf_prime_power_energy. -/
theorem block_square_prime_weight_removal_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_vonMangoldt_div_log_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_prime_power_energy B ε hB hε hε'
  obtain ⟨X3, h3⟩ := eventually_z0_le_squareWindow B ε hB hε
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) (max X3 1), by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hx3 : X3 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hx4 : 1 ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  rw [additiveSquareEnergy_congr (fun m hm => prime_coefficient_eq_vonMangoldt_div_log χ X B ε m
    (h3 X hx3 m hm).1 (h3 X hx3 m hm).2)]
  have hs := additiveSquareEnergy_sub_le hY0 u
    (fun m => squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) m /
      ((Real.log (m : ℝ) : ℝ) : ℂ))
    (fun m => if IsPrimePow m ∧ ¬ m.Prime then
      ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ) * χ m else 0)
  have e1 := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have e2 := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hE : 0 ≤ additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 :=
    div_nonneg (additiveSquareEnergy_nonneg hY0 _ _) (sq_nonneg _)
  have hP : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hx4) _) _)
  refine hs.trans ?_
  nlinarith

-- ============================================================================
-- End of the transplanted helpers.
-- ============================================================================

/-- Liu and Zhan 1997 page 389: primitive characters use the centered coefficient. -/
theorem primitive_coefficient_t12166 {q : ℕ} (hq : 1 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    squareCharacterCoefficient χ
      (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1) =
    fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
      (if χ = 1 then 1 else 0)) * χ m := by
  letI : NeZero q := ⟨by omega⟩
  funext m
  by_cases hp : χ = 1
  · have hq1 : q = 1 := by
      rw [DirichletCharacter.isPrimitive_def, hp, DirichletCharacter.conductor_one] at hχ
      exact hχ.symm
    subst q
    have hm : IsUnit (m : ZMod 1) :=
      (ZMod.isUnit_iff_coprime m 1).2 (Nat.coprime_one_right m)
    simp [squareCharacterCoefficient, hp, MulChar.one_apply hm]
  · simp [squareCharacterCoefficient, hp]

/-- Wide windows use the long interval Siegel Walfisz estimate. -/
theorem wide_dyadic_mean_t12166 (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y →
      ∀ u : ℝ, y / Real.log y ^ (4 * B + 1) ≤ u → u ≤ y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q,
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          K * u ^ 2 / Real.log y ^ (4 * B) :=
  dyadic_vonMangoldt_energy_wide (B + 1) (4 * B) (4 * B + 1)
    (by positivity) (by positivity) (by positivity)

/-- Assemble the Liu and Zhan dyadic input from the short and wide parts. -/
theorem liu_zhan_dyadic_mean_of_parts_t12166 (B : ℝ) (hB : 0 < B)
    (hshort :
      ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
        ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
          u < y / Real.log y ^ (4 * B + 1) →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
              (if χ = 1 then 1 else 0)) * χ m) ≤ K * u ^ 2 / Real.log y ^ (4 * B))
    (hwide : ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y →
      ∀ u : ℝ, y / Real.log y ^ (4 * B + 1) ≤ u → u ≤ y →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q,
        dyadicSquareEnergy y u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          K * u ^ 2 / Real.log y ^ (4 * B)) :
    ∃ K y0 : ℝ, 0 < K ∧
      ∀ y : ℝ, y0 ≤ y → ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          dyadicSquareEnergy y u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
            K * u ^ 2 / Real.log y ^ (4 * B) := by
  obtain ⟨KS, yS, hKS, hshort⟩ := hshort
  obtain ⟨KW, yW, hKW, hwide⟩ := hwide
  refine ⟨max KS KW, max (max yS yW) 2, hKS.trans_le (le_max_left _ _), ?_⟩
  intro y hy u hu huY q hq hqY χ hχ
  have hy2 : 2 ≤ y := (le_max_right _ _).trans hy
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  have hpow : 0 ≤ Real.log y ^ (4 * B) := Real.rpow_nonneg hlog.le _
  by_cases hw : y / Real.log y ^ (4 * B + 1) ≤ u
  · have hyW := (le_max_right yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    refine (hwide y hyW u hw huY q hq hqY χ).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      hpow
  · have hyS := (le_max_left yS yW).trans ((le_max_left (max yS yW) 2).trans hy)
    rw [primitive_coefficient_t12166 hq χ hχ]
    refine (hshort y hyS hy2 u hu huY (lt_of_not_ge hw) q hq hqY χ hχ).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      hpow

/-- LEAF: Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, one primitive character. Class HARD.
CITED, quoted by P0088 page 15 for A2.2 with primes. Lemma 5.1: for q at most
L ^ C and (sqrt y) ^ (1/6 + eps) < Q / sqrt y at most sqrt y, the sum over chi
mod q of the integral over (y, 2y] of the squared sum over t < m^2 at most
t + Q of Lambda(m, chi) chi(m) is O(Q^2 L^(-A)), Lambda(m, chi0) = Lambda(m) - 1.
Take one term, two dyadic ranges, A = 4B - 2. The cap m below sqrt Y is the
trivial bound u^3 log^2 X / Y. Proof omitted there, after Saffari and Vaughan. -/
theorem leaf_block_square_vonMangoldt_primitive_energy (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ
            (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) ≤
          C * u ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) * Real.log X ^ 2 := by
  apply block_square_vonMangoldt_primitive_energy_of_liu_zhan B ε hB hε hε'
  exact liu_zhan_dyadic_mean_of_parts_t12166 B hB
    (by
      -- Liu and Zhan 1997 Lemma 5.1, pages 388 and 389, short square intervals.
      sorry)
    (wide_dyadic_mean_t12166 B hB)

/-- LEAF: removal of the von Mangoldt weight, P0088 page 15 with f1 = 1 / log u of page 15. Class MEDIUM.
On the square window m lies between sqrt Y / 2 and sqrt Y, so the prime
cutoff z0 of page 8 display 34 is below every m for large X. Write the prime
coefficient as the von Mangoldt coefficient over log m minus the prime power
terms. Freezing log m at the left end of each window costs at most u / sqrt Y
plus one terms of size about u / (Y log X); the prime powers with exponent at
least two number at most u / Y ^ (3/4) plus a multiple of log X per window.
Both remainders have energy below W^2 times the minus fourth power of
log X ^ B, since W is at least Y ^ (5/8) and at most Y times that power. -/
theorem leaf_block_square_prime_weight_removal (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * (additiveSquareEnergy (windowY X ε) u
            (squareCharacterCoefficient χ
              (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
              Real.log X ^ 2 + W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :=
  block_square_prime_weight_removal_of_parts B ε hB hε hε'

/-- P0088 page 5 hypothesis A2.2 and page 15, the fixed window primitive
prime energy of leaf_block_square_prime_primitive_energy, assembled from
leaf_block_square_vonMangoldt_primitive_energy and
leaf_block_square_prime_weight_removal, using u at most 3 W. -/
theorem block_square_prime_primitive_energy_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (squareCharacterCoefficient χ (blockSquarePrimeWeight X B ε)
            (fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, X1, hC1, h1⟩ := leaf_block_square_vonMangoldt_primitive_energy B ε hB hε hε'
  obtain ⟨C2, X2, hC2, h2⟩ := leaf_block_square_prime_weight_removal B ε hB hε hε'
  refine ⟨C2 * (9 * C1 + 1), max (max X1 X2) 2, by positivity, ?_⟩
  intro X hX W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hx1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hx2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log X ^ 2 := by positivity
  set P := (Real.log X ^ B) ^ (-4 : ℤ) with hPdef
  have hP : 0 ≤ P := zpow_nonneg (Real.rpow_nonneg hL.le _) _
  have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith) _
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hY0 _).trans hu1
  have huW : u ^ 2 ≤ 9 * W ^ 2 := by nlinarith
  have hA := h1 X hx1 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hR := h2 X hx2 W hW1 hW2 q hq1 hq2 χ hχ u hu1 hu2
  have hdiv : additiveSquareEnergy (windowY X ε) u
      (squareCharacterCoefficient χ
        (fun m => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ)) (fun _ => 1)) /
        Real.log X ^ 2 ≤ C1 * u ^ 2 * P := by
    rw [div_le_iff₀ hL2]
    exact hA
  calc _ ≤ C2 * (C1 * u ^ 2 * P + W ^ 2 * P) := hR.trans
        (mul_le_mul_of_nonneg_left (by linarith) hC2.le)
    _ ≤ C2 * (C1 * (9 * W ^ 2) * P + W ^ 2 * P) := by
        gcongr
    _ = C2 * (9 * C1 + 1) * W ^ 2 * P := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
