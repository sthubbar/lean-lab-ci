/-
Split of the sealed leaf `rs1962_thm18` of RSMertens1122 into four range leaves:
the upper bound `θ x < x` and the lower bound `x - 2.05282 * √x < θ x`, each on the
lower range `0 < x ≤ 10^4` and the upper range `10^4 < x ≤ 10^8`.
The assembly `rs1962_thm18_split` states `rs1962_thm18` unchanged and proves it from the
four leaves by cases on `x ≤ 10^4`.
-/
import LeanLab.LiuWang2002.RSMertens1122

open Real Finset Filter MeasureTheory

noncomputable section
namespace LeanLab.LiuWang2002.RSMertens1122

/-- LEAF: the upper bound `Chebyshev.theta x < x` on the lower range `0 < x ≤ 10^4`,
the finite table part of the upper estimate. -/
theorem rs1962_thm18_upper_low (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 10 ^ 4) :
    Chebyshev.theta x < x := by
  sorry

/-- LEAF: the upper bound `Chebyshev.theta x < x` on the upper range `10^4 < x ≤ 10^8`,
the sieve part of the upper estimate. -/
theorem rs1962_thm18_upper_high (x : ℝ) (hx4 : 10 ^ 4 < x) (hx8 : x ≤ 10 ^ 8) :
    Chebyshev.theta x < x := by
  sorry

/-- LEAF: the lower bound `x - 2.05282 * √x < Chebyshev.theta x` on the lower range
`0 < x ≤ 10^4`, the finite table part of the lower estimate. -/
theorem rs1962_thm18_lower_low (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 10 ^ 4) :
    x - 2.05282 * √x < Chebyshev.theta x := by
  sorry

/-- LEAF: the lower bound `x - 2.05282 * √x < Chebyshev.theta x` on the upper range
`10^4 < x ≤ 10^8`, the sieve part of the lower estimate. -/
theorem rs1962_thm18_lower_high (x : ℝ) (hx4 : 10 ^ 4 < x) (hx8 : x ≤ 10 ^ 8) :
    x - 2.05282 * √x < Chebyshev.theta x := by
  sorry

/-- The sealed statement `rs1962_thm18`, assembled from the four range leaves. -/
theorem rs1962_thm18_split (x : ℝ) (hx : 0 < x) (hx8 : x ≤ 10 ^ 8) :
    x - 2.05282 * √x < Chebyshev.theta x ∧ Chebyshev.theta x < x := by
  rcases le_or_gt x (10 ^ 4) with h4 | h4
  · exact ⟨rs1962_thm18_lower_low x hx h4, rs1962_thm18_upper_low x hx h4⟩
  · exact ⟨rs1962_thm18_lower_high x h4 hx8, rs1962_thm18_upper_high x h4 hx8⟩

end LeanLab.LiuWang2002.RSMertens1122
