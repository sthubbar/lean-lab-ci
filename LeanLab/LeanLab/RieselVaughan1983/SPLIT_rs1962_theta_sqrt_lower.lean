import LeanLab.RieselVaughan1983.Decomp600

/-!
Split of the leaf `rs1962_theta_sqrt_lower` into four range estimates.
The full interval from 1423 to 10^8 is partitioned into four bounded ranges.
Each range estimate is strictly weaker than the whole-interval statement.
The assembly `rs1962_theta_sqrt_lower_split` has no sorry of its own and does
not use the original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

/-- LEAF: the square-root lower estimate on the first bounded range,
from 1423 up to 10^4 inclusive. This is the small finite step. -/
theorem rs1962_theta_sqrt_lower_range_low (x : ℝ) (hx : 1423 ≤ x)
    (hu : x ≤ 10 ^ 4) :
    x - 2 * sqrt x < θ x := by
  sorry

/-- LEAF: the square-root lower estimate on the second bounded range,
from 10^4 up to 10^6 inclusive. This is the lower-middle finite step. -/
theorem rs1962_theta_sqrt_lower_range_mid_low (x : ℝ) (hx : 10 ^ 4 ≤ x)
    (hu : x ≤ 10 ^ 6) :
    x - 2 * sqrt x < θ x := by
  sorry

/-- LEAF: the square-root lower estimate on the third bounded range,
from 10^6 up to 10^7 inclusive. This is the upper-middle finite step. -/
theorem rs1962_theta_sqrt_lower_range_mid_high (x : ℝ) (hx : 10 ^ 6 ≤ x)
    (hu : x ≤ 10 ^ 7) :
    x - 2 * sqrt x < θ x := by
  sorry

/-- LEAF: the square-root lower estimate on the fourth bounded range,
from 10^7 up to 10^8 inclusive. This is the top finite step. -/
theorem rs1962_theta_sqrt_lower_range_high (x : ℝ) (hx : 10 ^ 7 ≤ x)
    (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  sorry

/-- The whole-interval estimate assembled from the four range leaves. -/
theorem rs1962_theta_sqrt_lower_split (x : ℝ) (hx : 1423 ≤ x) (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  by_cases h1 : x ≤ 10 ^ 4
  · exact rs1962_theta_sqrt_lower_range_low x hx h1
  by_cases h2 : x ≤ 10 ^ 6
  · exact rs1962_theta_sqrt_lower_range_mid_low x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 10 ^ 7
  · exact rs1962_theta_sqrt_lower_range_mid_high x (le_of_not_ge h2) h3
  · exact rs1962_theta_sqrt_lower_range_high x (le_of_not_ge h3) hu

end LeanLab.RieselVaughan1983.Task600
