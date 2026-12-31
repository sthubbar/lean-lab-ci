import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_support_exponent_gap_t13516

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the proof. Unfolding the Task506b window definition, its value is X to the power seven twelfths plus epsilon over two. -/
theorem leaf_taskY_unfold (X ε : ℝ) :
    Task506b.Y X ε = X ^ (7 / 12 + ε / 2) := by
  sorry

/-- LEAF. Step 2 of the proof. Unfolding the inherited BlockSplit window definition, its value is X to the power seven twelfths plus epsilon over two. -/
theorem leaf_windowY_unfold (X ε : ℝ) :
    windowY X ε = X ^ (7 / 12 + ε / 2) := by
  sorry

/-- Assembly theorem: the two window definitions agree for every real X and epsilon, obtained from the two unfolding leaves above with no sorry. -/
theorem leaf_windowY_eq_TaskY_split (X ε : ℝ) : Task506b.Y X ε = windowY X ε := by
  rw [leaf_taskY_unfold X ε, leaf_windowY_unfold X ε]

end

end LeanLab.KumchevLiu2007.BlockSplit628
