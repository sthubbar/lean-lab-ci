/-
P0088 pages 10 and 11. The Type I case on the range starting at Y to the
two thirds plus a positive power.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneLemma34Halves788
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_F2085
import LeanLab.KumchevLiu2007.TypeCaseWindows857

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.1 and page 11 display 42 in Case 1. On the range
of the relative block hypothesis, the lower power bound pays for the
diagonal. The logarithmic dyadic range fits on both clipped halves. -/
theorem type_one_case_window_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_lemma31_window_F2085 A hA) := by
  exact type_one_case_window_F2085_core A hA

/-- P0088 page 11 display 42 in Case 1. The Möbius coefficients satisfy the
unit bound and have the needed dyadic support. -/
theorem lemma34_case_one_F2085_clean (A : ℝ) (hA : 0 < A) :
    type_of% (F2085.leaf_case1_F2085 A hA) := by
  obtain ⟨B0, hB0, h⟩ := type_one_case_window_F2085_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hε' η hη => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε hε' η hη
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hup α q a hcop hq1 hq2 hdio z _ j hj
  simp only [F2085.case1_coeff_F2085 z j]
  exact k X H hX hlow hup α q a hcop hq1 hq2 hdio j hj _
    (fun r => (F2085.case1_coeff_bound_F2085 z j r).1)
    (fun r hr => (F2085.case1_coeff_bound_F2085 z j r).2 hr)

end LeanLab.KumchevLiu2007.BlockSplit628
