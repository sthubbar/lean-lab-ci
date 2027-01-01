import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_small_B_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_small_B_budget_t372_x7k4` of
KumchevLiu2007. The arithmetic budget on the enlarged middle band is cut into
the eventual power gap, the conversion of that power gap into the twentieth
power budget, the elementary algebraic identity for the left-hand side, and
the final division and integer-power comparison.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. First step of `leaf_P09_small_B_budget_t372_x7k4`: the eventual
power gap `12800 ≤ L ^ (2 - 20 * B)` for large positive `L`, using only
`0 < B < 1 / 10`. -/
theorem leaf_P09_small_B_budget_power_gap_t372_x7k4 (B : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) :
    ∀ᶠ L : ℝ in atTop, (12800 : ℝ) ≤ L ^ (2 - 20 * B) := by
  exact (tendsto_rpow_atTop (show 0 < 2 - 20 * B by linarith)).eventually_ge_atTop _

/-- LEAF. Second step of `leaf_P09_small_B_budget_t372_x7k4`: convert the
power gap at `L = Real.log X` and `P = L ^ B` into the budget inequality
`12800 * P ^ 20 ≤ L ^ 2`. -/
theorem leaf_P09_small_B_budget_power_convert_t372_x7k4 (B X : ℝ)
    (hB : 0 < B) (hX0 : 0 < X) (hL1 : 1 ≤ Real.log X)
    (hgap : (12800 : ℝ) ≤ (Real.log X) ^ (2 - 20 * B)) :
    12800 * (Real.log X ^ B) ^ 20 ≤ (Real.log X) ^ 2 := by
  have hL : 0 < Real.log X := zero_lt_one.trans_le hL1
  rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_natCast]
  calc
    _ ≤ Real.log X ^ (2 - 20 * B) * Real.log X ^ (B * (20 : ℕ)) :=
      mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; congr 1; push_cast; ring

/-- LEAF. Third step of `leaf_P09_small_B_budget_t372_x7k4`: the algebraic
identity rewriting the left-hand side with `Y = windowY X ε`,
`P = Real.log X ^ B` and `M = Y ^ (1 / 4) * P ^ 2` as
`12800 * P ^ 8 * Y / (Real.log X) ^ 2`. -/
theorem leaf_P09_small_B_budget_identity_t372_x7k4 (B ε X : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hX0 : 0 < X) (hL1 : 1 ≤ Real.log X) :
    let Y := windowY X ε
    let P := Real.log X ^ B
    let M := Y ^ (1 / 4 : ℝ) * P ^ 2
    4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 =
      12800 * P ^ 8 * Y / (Real.log X) ^ 2 := by
  intro Y P M
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hpow : (Y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = Y := by
    rw [← Real.rpow_mul_natCast hY.le]
    norm_num
  rw [div_pow]
  dsimp only [M]
  calc
    _ = 12800 * P ^ 8 * (Y ^ (1 / 4 : ℝ)) ^ (4 : ℕ) / Real.log X ^ 2 := by ring
    _ = _ := by rw [hpow]

/-- LEAF. Fourth step of `leaf_P09_small_B_budget_t372_x7k4`: the final
division and negative integer power comparison, turning
`12800 * P ^ 20 ≤ (Real.log X) ^ 2` with `1 ≤ P`, `1 ≤ Real.log X` and
`0 < Y` into `12800 * P ^ 8 * Y / (Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ)`. -/
theorem leaf_P09_small_B_budget_final_compare_t372_x7k4 (B X Y P : ℝ)
    (hB : 0 < B) (hX0 : 0 < X) (hY : 0 < Y)
    (hL1 : 1 ≤ Real.log X) (hP1 : 1 ≤ P)
    (hP20 : 12800 * P ^ 20 ≤ (Real.log X) ^ 2) :
    12800 * P ^ 8 * Y / (Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ) := by
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hL : 0 < Real.log X := zero_lt_one.trans_le hL1
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (pow_pos hL _) (pow_pos hP _)).2
  calc
    _ = Y * (12800 * P ^ 20) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hP20 hY.le

theorem leaf_P09_small_B_budget_t372_x7k4_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      4 * (2 * M ^ 2) * (40 * M / Real.log X) ^ 2 ≤ Y * P ^ (-12 : ℤ) := by
  have hgapX : ∀ᶠ X : ℝ in atTop, (12800 : ℝ) ≤ (Real.log X) ^ (2 - 20 * B) :=
    Real.tendsto_log_atTop.eventually
      (leaf_P09_small_B_budget_power_gap_t372_x7k4 B hB hB')
  filter_upwards [hgapX,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℝ)] with X hgap hL1 hX0
  intro Y P M
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP20 : 12800 * P ^ 20 ≤ L ^ 2 :=
    leaf_P09_small_B_budget_power_convert_t372_x7k4 B X hB hX0 hL1 hgap
  have hid := leaf_P09_small_B_budget_identity_t372_x7k4 B ε X hB hε hX0 hL1
  have hfin : 12800 * P ^ 8 * Y / L ^ 2 ≤ Y * P ^ (-12 : ℤ) :=
    leaf_P09_small_B_budget_final_compare_t372_x7k4 B X Y P hB hX0 hY hL1 hP1 hP20
  calc 4 * (2 * M ^ 2) * (40 * M / L) ^ 2
      = 12800 * P ^ 8 * Y / L ^ 2 := hid
    _ ≤ Y * P ^ (-12 : ℤ) := hfin

end

end LeanLab.KumchevLiu2007.BlockSplit628
