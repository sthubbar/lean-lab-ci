/-
Split of the sealed elementary comparison between a reciprocal-logarithm
sum and its integral.  One leaf gives a uniform discrepancy bound and the
other shows that the window envelope eventually dominates that bound.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, compare the sum and integral at one real endpoint.
The absolute discrepancy is at most four for every real w.  For w at most
two both sides are zero; for w above two, monotonicity of 1 / log controls
both the integer-endpoint discrepancy and the partial last interval. -/
theorem LEAF_log_sum_li_uniform (w : ℝ) :
    |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4 := by
  sorry

/-- LEAF: Step 2, show that the window envelope eventually dominates the
fixed discrepancy.  For positive A and ε there is a threshold above which
four is at most windowY X ε times (log X)^(-A). -/
theorem LEAF_log_sum_li_envelope (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X →
      (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
  sorry

/-- Exact sealed statement, assembled from the two leaves above. -/
theorem LEAF_log_sum_li_error_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) : ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X → |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)) - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨X₂, hX₂⟩ := LEAF_log_sum_li_envelope A hA ε hε
  refine ⟨1, X₂, zero_lt_one, ?_⟩
  intro X hX w _ _
  simpa only [one_mul, mul_assoc] using
    (LEAF_log_sum_li_uniform w).trans (hX₂ X hX)

end LeanLab.KumchevLiu2007.Task768e
