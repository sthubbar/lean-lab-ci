/-
P0088 page 11 display 42 in Case 2 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoSquareWindow788
import LeanLab.KumchevLiu2007.SecondDyadicInterior1122
import LeanLab.KumchevLiu2007.Split1122SecondDyadicBlock

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD SecondDyadicInterior1122
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 display 42 in Case 2 for a dyadic block of the prime
cofactor sum of display 52. Both coefficient bounds follow from divisors. -/
theorem second_dyadic_case_two_clean (A : ℝ) (hA : 0 < A) :
    type_of% (Split1122SecondDyadicBlock.case2_middle_D A hA) := by
  exact Split1122SecondDyadicBlock.case2_middle_D A hA

/-- P0088 pages 11 and 15. Restrict the whole clipped Case 2 estimate to
the interior that ends two window lengths before the upper boundary. -/
theorem second_dyadic_case_two_interior_clean (A : ℝ) (hA : 0 < A) :
    type_of% (SecondDyadicCases1122.case2_interior A hA) := by
  exact SecondDyadicCases1122.case2_interior A hA

end LeanLab.KumchevLiu2007.BlockSplit628
