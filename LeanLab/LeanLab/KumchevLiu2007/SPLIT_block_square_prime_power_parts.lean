import LeanLab.KumchevLiu2007.SPLIT_block_square_additive_transfer

/-!
Kumchev and Liu 2007, P0088 page 15, the prime powers with exponent at least
two in the removal of the von Mangoldt weight. A termwise count bound per
window, integrated over t from Y/4 to Y, is below W^2 P^(-4).
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Task556a MeasureTheory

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
  sorry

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

end LeanLab.KumchevLiu2007.BlockSplit628
