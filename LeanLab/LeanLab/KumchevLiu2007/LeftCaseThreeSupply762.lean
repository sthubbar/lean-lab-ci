/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_case_three
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import LeanLab.KumchevLiu2007.Lemma34Case3Split
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4.
The finite restriction removal supplies the exact earlier left window
statement. The coefficient pair is uniform in the integration variable. -/
theorem case_three_removal_left_clean762 :
    type_of% @Eq33RouteD.leaf_case3_lemma33_reduction := by
  exact Eq33RouteD.leaf_case3_lemma33_reduction

end LeanLab.KumchevLiu2007.BlockSplit628
