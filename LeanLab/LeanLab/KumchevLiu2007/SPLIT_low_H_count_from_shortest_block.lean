/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_low_H_count_of_square_sum

namespace LeanLab.KumchevLiu2007.Task768

open Real Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 8 display 33 and page 16 display 53.
Whenever the corrected translated blocks exist, their shortest length is
enough to bound every longer interval up to Y. This covers intervals below
the original X power by the factor P to the fourth. CONDITIONAL ON the
major arc and rough energy inputs of the corrected block mean square. -/
theorem low_H_count_from_shortest_block
    (hblock : type_of% @Task628.weighted_block_mean_square) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ windowY X ε →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε →
        (cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
          err53 X ε B n) X H : ℝ) ≤ C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, hb⟩ := hblock (3 * A) (by positivity)
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  obtain ⟨C, X0, hC, hX0, hb⟩ := hb B hB ε hε
  refine ⟨2 * C, X0, by positivity, hX0, ?_⟩
  intro X H hX hJ hH hHY
  have hX1 : 1 < X := by linarith
  have hX0' : 0 < X := zero_lt_one.trans hX1
  have hL := Real.log_pos hX1
  let J := X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ)
  let K := C * windowY X ε / Real.log X ^ (3 * A)
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos hX0' _
  have hP := Real.rpow_pos_of_pos hL B
  have hJpos : 0 < J := mul_pos (Real.rpow_pos_of_pos hX0' _) (zpow_pos hP _)
  have hK : 0 ≤ K := div_nonneg (mul_nonneg hC.le hY.le) (Real.rpow_nonneg hL.le _)
  have hcov := Eq33Window1117.sum_interval_le_of_blocks (fun n => err53 X ε B n ^ 2)
    (fun _ => sq_nonneg _) X H J K hX0'.le hJpos hH hK (by
      intro x hx hxh
      have h := hb X x J hX hx (by linarith) le_rfl
        (mul_le_mul_of_nonneg_right hJ (zpow_pos hP (-4 : ℤ)).le)
      calc _ ≤ _ := h
           _ = K * J := by dsimp [K]; ring)
  apply low_H_count_of_square_sum hX1
  exact hcov.trans_eq (by dsimp [K]; ring)

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_count_from_shortest_block
