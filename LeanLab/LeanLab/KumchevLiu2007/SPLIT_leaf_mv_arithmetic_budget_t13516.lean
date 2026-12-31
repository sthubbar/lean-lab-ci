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
  sorry

/-- LEAF. Step 2 of the arithmetic budget: the natural floor of the square
root is at most the square root itself. -/
theorem leaf_mv_budget_floor_le_sqrt_t13516 (Y : ℝ) :
    ((⌊Real.sqrt Y⌋₊ : ℕ) : ℝ) ≤ Real.sqrt Y := by
  sorry

/-- LEAF. Step 3 of the arithmetic budget: eventually twice the fourth power
of `P = (log X) ^ B` is at most `Y ^ (1 / 8)` for `Y = windowY X ε`. -/
theorem leaf_mv_budget_log_power_gap_t13516 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      2 * P ^ 4 ≤ Y ^ (1 / 8 : ℝ) := by
  sorry

/-- LEAF. Step 4 of the arithmetic budget: the pure real inequality taking
`2 * T ≤ √Y`, `N ≤ √Y`, `0 ≤ P`, `Y > 0` and `2 * P ^ 4 ≤ Y ^ (1 / 8)`
to the final estimate `2 * (2 * T + N) * (Y ^ (1 / 4) * P ^ 2) ≤
Y * P ^ (-6)`. -/
theorem leaf_mv_budget_algebra_t13516 (Y P T N : ℝ) (hY : 0 < Y)
    (hP : 0 ≤ P) (hT : 2 * T ≤ Real.sqrt Y) (hN : N ≤ Real.sqrt Y)
    (hgap : 2 * P ^ 4 ≤ Y ^ (1 / 8 : ℝ)) :
    2 * (2 * T + N) * (Y ^ (1 / 4 : ℝ) * P ^ 2) ≤ Y * P ^ (-6 : ℤ) := by
  sorry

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
