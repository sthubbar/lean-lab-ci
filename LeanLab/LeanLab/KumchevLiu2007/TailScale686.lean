/- AI wrote this Lean code. Goldbach is open.
This is a scale diagnostic for P0088 page 7 before display 27. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.Task686

open Real Filter

/-- A diagnostic for P0088 page 7 before display 27. A fixed saving of two
powers of L does not supply the requested saving of two B powers for B above one.
This compares scales only and asserts no estimate for the tail integral. -/
theorem fixed_log_square_saving_insufficient (B : ℝ) (hB : 1 < B) :
    ∀ C L0 : ℝ, ∃ L : ℝ, max L0 1 ≤ L ∧
      C * L ^ (-(2 * B)) < L ^ (-2 : ℝ) := by
  intro C L0
  have hp : 0 < 2 * B - 2 := by linarith
  have ht := (tendsto_rpow_atTop hp).eventually (eventually_gt_atTop C)
  obtain ⟨L, hL, hpow⟩ := ((eventually_ge_atTop (max L0 2)).and ht).exists
  have hL2 : 2 ≤ L := (le_max_right L0 2).trans hL
  have hLpos : 0 < L := by linarith
  refine ⟨L, max_le ((le_max_left L0 2).trans hL) (by linarith), ?_⟩
  calc C * L ^ (-(2 * B)) < L ^ (2 * B - 2) * L ^ (-(2 * B)) :=
      mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hLpos _)
    _ = L ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring

example : ∃ L : ℝ, 2 ≤ L ∧ L ^ (-4 : ℝ) < L ^ (-2 : ℝ) := by
  simpa only [show -(2 * (2 : ℝ)) = (-4 : ℝ) by norm_num,
    max_eq_left (by norm_num : (1 : ℝ) ≤ 2), one_mul] using
      fixed_log_square_saving_insufficient 2 (by norm_num) 1 2

end LeanLab.KumchevLiu2007.Task686

#print axioms LeanLab.KumchevLiu2007.Task686.fixed_log_square_saving_insufficient
