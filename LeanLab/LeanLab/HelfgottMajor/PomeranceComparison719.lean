import LeanLab.HelfgottMajor.PolyaVinogradov123

/-!
A bound comparison for the remaining sharp odd leaves.
P0014 page 36 display 4.20 and Frolenkov page 3 display 4 give the larger bound.
The smaller expression is a lab target. This comparison does not refute that target.
The paper domain has q above one. The q one extension uses Mathlib log zero equal to zero.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.PomeranceComparison719
open Real

/-- The published odd bound is strictly above the lab sharp bound at every positive modulus.
This is a derived obstruction to direct comparison, not a quoted paper claim. -/
theorem odd_sharp_lt_pomerance (q : ℕ) (hq : 0 < q) :
    sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10) <
      1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q := by
  have hs : 0 < sqrt (q : ℝ) := sqrt_pos.mpr (by exact_mod_cast hq)
  have hc : (17 : ℝ) / (10 * π) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [pi_gt_three]
  rw [← sub_pos]
  have he :
      (1 / (2 * π) * sqrt q * log q + 1 / π * sqrt q * log (log q) + sqrt q) -
          (sqrt (q : ℝ) / π * (1 / 2 * log (q : ℝ) + log (log (q : ℝ)) + 17 / 10)) =
        (1 - 17 / (10 * π)) * sqrt q := by
    field_simp
    ring
  rw [he]
  exact mul_pos (sub_pos.mpr hc) hs

end LeanLab.HelfgottMajor.PomeranceComparison719
