/-
Kumchev and Liu 2007, P0088. The low theta2 display 27 and display 24 term
bounds of Task768e.leaf_termA_low_theta and Task768e.leaf_termC_low_theta,
proved from the Task800 low slice theorems of
SPLIT_block_low_theta_arcs_leaves for epsilon at most seven eighteenths.

The statements of the two LEAFs carry epsilon at most five sixths; every low
slice theorem of the Task800 chain carries epsilon at most seven eighteenths,
which is exactly the condition X ^ (7/18 + eps) at most Y that makes the long
block bound of BlockSplit628.block_inner_model_tail apply at H' = Y P ^ (-4).
The range seven eighteenths below epsilon at most five sixths is not covered
by any theorem in the tree.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs_leaves

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 7 display 27, low theta2 slice, for epsilon at most seven
eighths. Same statement as Task768e.leaf_termA_low_theta with the epsilon
range of BlockSplit628.block_inner_model_tail, from
Task800.low_theta_inner_model_tail. -/
theorem leaf_termA_low_theta_of_le_seven_eighths (B : ℝ) (hB : 0 < B)
    (ε : ℝ) (hε : 0 < ε) (hε7 : ε ≤ 7 / 18) (η : ℝ) (hη : 0 < η) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hE⟩ := Task800.low_theta_inner_model_tail B ε η hB hε hε7 hη
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp hE
  exact ⟨C, X0, hC, fun X H hX hlo _hmid hhi n => hX0 X hX H hlo hhi n⟩

/-- P0088 page 6 display 24, low theta2 slice, for epsilon at most seven
eighths. Same statement as Task768e.leaf_termC_low_theta with the epsilon
range of the Task800 low slice, from Task800.low_theta_outer_model_mean_square
through Cauchy's inequality in the pair integral. -/
theorem leaf_termC_low_theta_of_le_seven_eighths (B : ℝ) (hB : 0 < B)
    (ε : ℝ) (hε : 0 < ε) (hε7 : ε ≤ 7 / 18) (η : ℝ) (hη : 0 < η) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨D, hD, hE⟩ := Task800.low_theta_outer_model_mean_square B ε η hB hε hε7 hη
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hE
  refine ⟨Real.sqrt (2 * D), max a 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXa : a ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (S2star (windowY X ε) H (Real.log X ^ B)) (S2star_memLp_top _ _ _) hD.le
    (ha X hXa H hlo hhi) hP n

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termA_low_theta_of_le_seven_eighths
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termC_low_theta_of_le_seven_eighths
