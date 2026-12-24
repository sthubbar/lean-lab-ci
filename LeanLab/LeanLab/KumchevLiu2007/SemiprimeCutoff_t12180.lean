/-
Kumchev and Liu, moduli cutoff for semiprime weights.
AI wrote the Lean code. Goldbach is open.
Cycle-free bridge for FREE-cursor task12180.
-/
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.Decomp506bBase

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter Task556a

/-- The cutoff from P0088 display 34 eventually exceeds the entire
logarithmic range of character moduli. -/
theorem semiprime_cutoff_above_moduli_t12180 (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, Real.log X ^ B < Task506b.z0 X B ε := by
  filter_upwards [Eq33RouteC.log_rpow_le_eventually (3 * B) (7 / 48) (1 / 2)
      (by norm_num) (by norm_num), eventually_gt_atTop (1 : ℝ)] with X hsmall hX
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hL : 0 < Real.log X := Real.log_pos hX
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  unfold Task506b.z0 Task506b.Y
  rw [← Real.rpow_mul hX0.le, zpow_neg, zpow_ofNat, ← div_eq_mul_inv,
    lt_div_iff₀ (pow_pos hP 2)]
  calc
    _ = Real.log X ^ (3 * B) := by
      rw [pow_two, ← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ ≤ 1 / 2 * X ^ (7 / 48 : ℝ) := hsmall
    _ < X ^ (7 / 48 : ℝ) := by
      linarith [Real.rpow_pos_of_pos hX0 (7 / 48 : ℝ)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX.le (by linarith)

end LeanLab.KumchevLiu2007.BlockSplit628