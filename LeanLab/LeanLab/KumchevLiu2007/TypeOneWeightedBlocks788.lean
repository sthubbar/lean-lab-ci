/-
P0088 page 10 Lemma 3.1 and pages 11 and 15 displays 42 and 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneSquareWindowWeighted788
import LeanLab.KumchevLiu2007.SecondDyadicCaseTwo788
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.SPLIT_leaf_case1_small_D

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Task556a Eq33RouteD SecondDyadicInterior1122
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 1 for one prime block of the second
sum of display 52. The prime and Möbius convolution is supported on two
adjacent Type I blocks. -/
theorem second_dyadic_case_one_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Split1122SecondDyadicBlock.case1_small_D A hA) := by
  exact Split1122SecondDyadicBlock.case1_small_D A hA

/-- P0088 pages 11 and 15. Restrict the whole clipped Case 1 estimate to
the interior that ends two window lengths before the upper boundary. -/
theorem second_dyadic_case_one_interior_clean (A : ℝ) (hA : 0 < A) :
    type_of% (SecondDyadicCases1122.case1_interior A hA) := by
  exact SecondDyadicCases1122.case1_interior A hA

end LeanLab.KumchevLiu2007.BlockSplit628
