/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Case3General1122
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_general
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4.
The finite restriction removal gives the exact earlier statement in product
coordinates. The first coefficient has norm at most one and the second
has norm at most the divisor count. The allowed additive error is unused. -/
theorem case_three_removal_clean762 :
    type_of% @Lemma34Case3General1122.leaf_case3_lemma33_general := by
  exact Lemma34Case3General1122.leaf_case3_lemma33_general

end LeanLab.KumchevLiu2007.BlockSplit628
