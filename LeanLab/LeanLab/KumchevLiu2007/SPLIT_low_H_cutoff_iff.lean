/- AI wrote the Lean code. Goldbach is open. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.Task768

/-- LEAF. Class EASY. P0088 page 15 after display 52. The cutoff for
Lemma 3.4 is equivalent to an explicit lower bound on the interval length.
Here L is log X and eta is the auxiliary cutoff parameter. -/
theorem low_H_cutoff_iff {Y L : ℝ} (hY : 0 < Y) (hL : 0 < L) (H B η : ℝ) :
    Y ^ (1 / 6 + η / 2) ≤ H * Y ^ (-(1 / 2 : ℝ)) * L ^ (-(2 * B)) ↔
      Y ^ (2 / 3 + η / 2) * L ^ (2 * B) ≤ H := by
  rw [Real.rpow_neg hY.le, Real.rpow_neg hL.le, ← div_eq_mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hL _), le_div_iff₀ (Real.rpow_pos_of_pos hY _)]
  rw [mul_right_comm, ← Real.rpow_add hY]
  ring_nf

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_cutoff_iff

example : (64 : ℝ) ^ (1 / 6 + (0 : ℝ) / 2) ≤
      16 * (64 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (-(2 * (1 : ℝ))) ↔
    (64 : ℝ) ^ (2 / 3 + (0 : ℝ) / 2) * (2 : ℝ) ^ (2 * (1 : ℝ)) ≤ 16 :=
  LeanLab.KumchevLiu2007.Task768.low_H_cutoff_iff (by norm_num) (by norm_num) 16 1 0
