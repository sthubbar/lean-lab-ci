/- AI wrote this Lean code. Schoenfeld 1976 p. 340. Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldThetaChunksA887
import LeanLab.BS2022GRH.SchoenfeldThetaChunksB887
import LeanLab.BS2022GRH.SchoenfeldThetaChunksC887
import LeanLab.BS2022GRH.SchoenfeldThetaChunksD887
import LeanLab.BS2022GRH.SchoenfeldWindowCountsLate883

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

open Finset Real

attribute [local irreducible] windowWeight

private theorem last_weight :
    (∑ j ∈ range 16, windowWeight 100000000 (99000000 + j * 62500) 62500 16) =
      16351007011487324638060573495712395098347517557726680 := by
  calc
    _ = ∑ j ∈ range 16, finalWindowUnits j := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      interval_cases j
      · exact checkChunk99_00
      · exact checkChunk99_01
      · exact checkChunk99_02
      · exact checkChunk99_03
      · exact checkChunk99_04
      · exact checkChunk99_05
      · exact checkChunk99_06
      · exact checkChunk99_07
      · exact checkChunk99_08
      · exact checkChunk99_09
      · exact checkChunk99_10
      · exact checkChunk99_11
      · exact checkChunk99_12
      · exact checkChunk99_13
      · exact checkChunk99_14
      · exact checkChunk99_15
    _ = _ := by decide +kernel

/-- The checked prime logarithm sum for the final window of the Schoenfeld endpoint. -/
theorem theta_window_99 :
    (1000559.909396 : ℝ) ≤ ∑ p ∈ (Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 99000000 100000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000559.909397 :=
  theta_window_99_of_data SchoenfeldWindowCounts883.blockCount_99 last_weight

#print axioms last_weight
#print axioms theta_window_99

end LeanLab.BS2022GRH.SchoenfeldTheta887
