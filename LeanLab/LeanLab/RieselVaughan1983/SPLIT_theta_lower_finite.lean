import LeanLab.RieselVaughan1983.Decomp600

/-!
Split of the leaf `theta_lower_finite` into four bounded subrange estimates.
The closed-open interval from 678407 to 1263229 is partitioned at 800000,
1000000 and 1150000 into four contiguous pieces. Each piece estimate is the
same lower bound on theta restricted to a strict subinterval, so it is
strictly weaker than the whole-interval statement. The assembly
`theta_lower_finite_split` has no sorry of its own and does not use the
original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

/-- LEAF: the finite-range lower bound on theta on the first bounded piece,
from 678407 up to 800000 inclusive. This is the lowest subinterval step. -/
theorem theta_lower_finite_piece_1 (x : ℝ) (hx : 678407 ≤ x)
    (hu : x ≤ 800000) :
    x - x / (40 * log x) < θ x := by
  sorry

/-- LEAF: the finite-range lower bound on theta on the second bounded piece,
from 800000 up to 1000000 inclusive. This is the lower-middle subinterval step. -/
theorem theta_lower_finite_piece_2 (x : ℝ) (hx : 800000 ≤ x)
    (hu : x ≤ 1000000) :
    x - x / (40 * log x) < θ x := by
  sorry

/-- LEAF: the finite-range lower bound on theta on the third bounded piece,
from 1000000 up to 1150000 inclusive. This is the upper-middle subinterval step. -/
theorem theta_lower_finite_piece_3 (x : ℝ) (hx : 1000000 ≤ x)
    (hu : x ≤ 1150000) :
    x - x / (40 * log x) < θ x := by
  sorry

/-- LEAF: the finite-range lower bound on theta on the fourth bounded piece,
from 1150000 up to 1263229 exclusive. This is the top subinterval step. -/
theorem theta_lower_finite_piece_4 (x : ℝ) (hx : 1150000 ≤ x)
    (hu : x < 1263229) :
    x - x / (40 * log x) < θ x := by
  sorry

/-- The whole finite-range lower bound assembled from the four piece leaves. -/
theorem theta_lower_finite_split (x : ℝ) (hx : 678407 ≤ x) (hu : x < 1263229) :
    x - x / (40 * log x) < θ x := by
  by_cases h1 : x ≤ 800000
  · exact theta_lower_finite_piece_1 x hx h1
  by_cases h2 : x ≤ 1000000
  · exact theta_lower_finite_piece_2 x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 1150000
  · exact theta_lower_finite_piece_3 x (le_of_not_ge h2) h3
  · exact theta_lower_finite_piece_4 x (le_of_not_ge h3) hu

end LeanLab.RieselVaughan1983.Task600
