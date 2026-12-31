import LeanLab.RieselVaughan1983.Decomp600

/-!
Split of the leaf `rs1962_psi_theta_gap` into five bounded range estimates.
The full interval from 0 up to 10^16 is partitioned into five contiguous ranges.
Each range estimate is the same gap inequality restricted to a strictly smaller
range, so it is strictly weaker than the whole-interval statement.
The assembly `rs1962_psi_theta_gap_split` has no sorry of its own and does not
use the original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

/-- LEAF: the gap estimate on the first bounded range, from 0 up to 100 inclusive.
This is the small initial finite step. -/
theorem rs1962_psi_theta_gap_range_small (x : ℝ) (hx : 0 < x) (hu : x ≤ 100) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF: the gap estimate on the second bounded range, from 100 up to 10^4 inclusive.
This is the lower-middle finite step. -/
theorem rs1962_psi_theta_gap_range_low (x : ℝ) (hx : 100 ≤ x) (hu : x ≤ 10 ^ 4) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF: the gap estimate on the third bounded range, from 10^4 up to 10^8 inclusive.
This is the middle finite step. -/
theorem rs1962_psi_theta_gap_range_mid (x : ℝ) (hx : 10 ^ 4 ≤ x) (hu : x ≤ 10 ^ 8) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF: the gap estimate on the fourth bounded range, from 10^8 up to 10^12 inclusive.
This is the upper-middle finite step. -/
theorem rs1962_psi_theta_gap_range_mid_high (x : ℝ) (hx : 10 ^ 8 ≤ x) (hu : x ≤ 10 ^ 12) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF: the gap estimate on the fifth bounded range, from 10^12 up to 10^16 inclusive.
This is the top finite step. -/
theorem rs1962_psi_theta_gap_range_high (x : ℝ) (hx : 10 ^ 12 ≤ x) (hu : x ≤ 10 ^ 16) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- The whole-interval gap estimate assembled from the five range leaves. -/
theorem rs1962_psi_theta_gap_split (x : ℝ) (hx : 0 < x) (hu : x ≤ 10 ^ 16) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  by_cases h1 : x ≤ 100
  · exact rs1962_psi_theta_gap_range_small x hx h1
  by_cases h2 : x ≤ 10 ^ 4
  · exact rs1962_psi_theta_gap_range_low x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 10 ^ 8
  · exact rs1962_psi_theta_gap_range_mid x (le_of_not_ge h2) h3
  by_cases h4 : x ≤ 10 ^ 12
  · exact rs1962_psi_theta_gap_range_mid_high x (le_of_not_ge h3) h4
  · exact rs1962_psi_theta_gap_range_high x (le_of_not_ge h4) hu

end LeanLab.RieselVaughan1983.Task600
