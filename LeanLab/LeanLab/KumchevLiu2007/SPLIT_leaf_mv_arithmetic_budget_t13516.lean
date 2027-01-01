import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_vaughan_square_t13516

/-!
SPLIT decomposition for `leaf_mv_arithmetic_budget_t13516` in
`KumchevLiu2007/SPLIT_leaf_montgomery_vaughan_square_t13516.lean`.
Splits the final elementary arithmetic estimate into the cutoff product
identity, the square-root floor bound, the logarithmic power growth gap,
and the pure real inequality combining those inputs.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the arithmetic budget: for positive `Y`, the cutoff
product `highCutoff Y P * P ^ 2` equals `Y ^ (3 / 8) * P ^ 4`. -/
theorem leaf_mv_budget_highcutoff_eq_t13516 (Y P : ℝ) (hY : 0 < Y) :
    highCutoff Y P * P ^ 2 = Y ^ (3 / 8 : ℝ) * P ^ 4 := by
  unfold highCutoff
  calc
    Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ) * P ^ 2 =
        Real.sqrt Y / Y ^ (1 / 8 : ℝ) * P ^ 4 := by ring
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hY]
      norm_num

/-- LEAF. Step 2 of the arithmetic budget: the natural floor of the square
root is at most the square root itself. -/
theorem leaf_mv_budget_floor_le_sqrt_t13516 (Y : ℝ) :
    ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y := by
  exact Nat.floor_le (Real.sqrt_nonneg Y)

/-- LEAF. Step 3 of the arithmetic budget: eventually twice the fourth power
of `P = (log X) ^ B` is at most `Y ^ (1 / 8)` for `Y = windowY X ε`. -/
theorem leaf_mv_budget_log_power_gap_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      2 * P ^ 4 ≤ Y ^ (1 / 8 : ℝ) := by
  let exponent : ℝ := (7 / 12 + ε / 2) * (1 / 8)
  have hExponent : 0 < exponent := by
    dsimp [exponent]
    linarith
  have hSmall := (isLittleO_log_rpow_rpow_atTop (B * 4) hExponent).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hSmall, eventually_gt_atTop (1 : ℝ)] with X hCompare hX
  have hXpos : 0 < X := by linarith
  have hLog : 0 ≤ Real.log X := Real.log_nonneg hX.le
  change ‖Real.log X ^ (B * 4)‖ ≤ (1 / 2) * ‖X ^ exponent‖ at hCompare
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hCompare
  change 2 * (Real.log X ^ B) ^ (4 : ℕ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 8 : ℝ)
  have hPower : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (B * 4) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hLog B 4).symm
  rw [hPower, ← Real.rpow_mul hXpos.le]
  change 2 * Real.log X ^ (B * 4) ≤ X ^ exponent
  linarith

/-- LEAF. Step 4 of the arithmetic budget: the pure real inequality taking
`2 * T ≤ √Y`, `N ≤ √Y`, `0 ≤ P`, `Y > 0` and `2 * P ^ 4 ≤ Y ^ (1 / 8)`
to the final estimate `2 * (2 * T + N) * (Y ^ (1 / 4) * P ^ 2) ≤
Y * P ^ (-6)`. -/
theorem leaf_mv_budget_algebra_t13516 (Y P T N : ℝ) (hY : 0 < Y)
    (hP : 0 ≤ P) (hT : 2 * T ≤ Real.sqrt Y) (hN : N ≤ Real.sqrt Y)
    (hgap : 2 * P ^ 4 ≤ Y ^ (1 / 8 : ℝ)) :
    2 * (2 * T + N) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  by_cases hPzero : P = 0
  · norm_num [hPzero]
  have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hPzero)
  let E := Y ^ (1 / 8 : ℝ)
  have hE : 0 ≤ E := Real.rpow_nonneg hY.le _
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k :=
    Real.rpow_mul_natCast hY.le _ _
  have hQuarter : Y ^ (1 / 4 : ℝ) = E ^ 2 := by
    rw [← hpow]
    norm_num
  have hSqrt : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpow]
    norm_num
  have hY8 : Y = E ^ 8 := by
    rw [← hpow]
    norm_num
  have hBudget :
      2 * (2 * T + N) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤
        2 * (2 * Real.sqrt Y) * (Y ^ (1 / 4 : ℝ) * P ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine hBudget.trans ?_
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hPpos 6)]
  calc
    2 * (2 * Real.sqrt Y) * (Y ^ (1 / 4 : ℝ) * P ^ 2) * P ^ 6 =
        E ^ 6 * (2 * P ^ 4) ^ 2 := by
      rw [hSqrt, hQuarter]
      ring
    _ ≤ E ^ 6 * E ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hgap 2) (pow_nonneg hE 6)
    _ = Y := by
      rw [hY8]
      ring

/-- Assembly theorem: the arithmetic budget proved from the four LEAF lemmas
above with no `sorry`. -/
theorem leaf_mv_arithmetic_budget_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P * P ^ 2
      let N := ⌊Real.sqrt Y⌋₊
      2 * (2 * T + (N : ℝ)) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤
        Y * P ^ (-6 : ℤ) := by
  filter_upwards [leaf_mv_budget_log_power_gap_t13516 B ε hB hB' hε,
    eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hgap hXpos hlog
  dsimp only at hgap ⊢
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P * P ^ 2
  let N : ℝ := ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ)
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hPnonneg : 0 ≤ P := Real.rpow_nonneg (by linarith) B
  have hTeq : T = Y ^ (3 / 8 : ℝ) * P ^ 4 :=
    leaf_mv_budget_highcutoff_eq_t13516 Y P hYpos
  have hcut : 2 * T ≤ Real.sqrt Y := by
    rw [hTeq, Real.sqrt_eq_rpow]
    calc
      2 * (Y ^ (3 / 8 : ℝ) * P ^ 4) = (2 * P ^ 4) * Y ^ (3 / 8 : ℝ) := by ring
      _ ≤ Y ^ (1 / 8 : ℝ) * Y ^ (3 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hYpos.le _)
      _ = Y ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hYpos]
        norm_num
  have hN : N ≤ Real.sqrt Y := leaf_mv_budget_floor_le_sqrt_t13516 Y
  exact leaf_mv_budget_algebra_t13516 Y P T N hYpos hPnonneg hcut hN hgap

end

end LeanLab.KumchevLiu2007.BlockSplit628
