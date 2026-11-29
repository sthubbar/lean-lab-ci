/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockSquareCorrection628
import LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square
import LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 6 display 20. The square discrepancy enters by its mean square.
CONDITIONAL ON block_square_correction_mean_square. -/
theorem bound_termB :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := block_square_correction_mean_square B hB ε hε hε'
  refine ⟨Real.sqrt (2 * C), max X0 3, by positivity, ?_⟩
  intro X H hX hlo hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ (1 : ℝ))
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1
    (S := Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P) Set.inter_subset_left
    (fun α => roughSum Y P α - S2star Y H P α) ((roughSum_memLp_top Y P).sub (S2star_memLp_top Y H P)) hC.le
    (hbound X H ((le_max_left _ _).trans hX) hlo hhi) hP n

/-- P0088 page 6 display 24. The outer major arc square model enters by its mean square.
CONDITIONAL ON block_outer_model_mean_square. -/
theorem bound_termC :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hbound⟩ := block_outer_model_mean_square B hB ε hε hε'
  refine ⟨Real.sqrt (2 * C), max X0 3, by positivity, ?_⟩
  intro X H hX hlo hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ (1 : ℝ))
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1
    (S := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)) Set.inter_subset_left
    (S2star Y H P) (S2star_memLp_top Y H P) hC.le
    (hbound X H ((le_max_left _ _).trans hX) hlo hhi) hP n

end LeanLab.KumchevLiu2007.BlockSplit628
