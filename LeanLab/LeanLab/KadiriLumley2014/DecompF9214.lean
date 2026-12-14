/-
SPLIT FREE-nv-10 task9214 of CostaSplit.dusart_theta_k2_005.
The proof uses a finite dyadic primorial cover up to 7713133853 and the
stronger 0.01 theta row above that cutoff. The existing arithmetic assembly
in SPLIT_CostaSplit_811 combines these two inputs.
AI wrote the new Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.CostaSplit
import LeanLab.KadiriLumley2014.SPLIT_CostaSplit_811

namespace LeanLab.KadiriLumley2014.CostaSplit

open Real Chebyshev
open LeanLab.KadiriLumley2014.Task64 (CostaEstimate)

/-- LEAF: Finite-range step. Every integer from 122568683 up to 7713133853
has a dyadic cell with primorial power enclosures and a positive rational
error margin. This is the finite computation that covers the low range. -/
theorem leaf_dyadic_cover_F9214 :
    ∀ n : ℕ, 122568683 ≤ n → n < 7713133853 →
      ∃ a b k m j : ℕ, 1 < a ∧ a ≤ n ∧ n < b ∧
        2 ^ k ≤ primorial a ∧ primorial (b - 1) < 2 ^ m ∧ b ^ 1024 < 2 ^ j ∧
        20 * max ((b : ℚ) - 0.6931471803 * k) (0.6931471808 * m - a) *
          (0.6931471808 * j / 1024) ^ 2 < a := by
  sorry

/-- LEAF: High-range step. For every real x at least 7713133853, the absolute
error of theta x is at most 0.01 x divided by the square of log x. The smaller
coefficient on this shorter range supplies the analytic tail. -/
theorem leaf_high_theta_row_F9214 :
    LeanLab.Common.ThetaWindow.DusartThm52k2 := by
  sorry

/-- Assembly of the exact target from the finite cover and the high-range row. -/
theorem dusart_theta_k2_005_F9214 (t : ℝ) (ht : 122568683 ≤ t) : |Chebyshev.theta t - t| < 0.05 * t / Real.log t ^ 2 := by
  exact Dusart811.dusart_row_of_dyadic_cover
    leaf_dyadic_cover_F9214 leaf_high_theta_row_F9214 t ht

#eval decide (122568683 < 7713133853)
#eval decide (2 ^ 3 ≤ primorial 5)
#eval decide ((1 : ℚ) / 100 < 5 / 100)

end LeanLab.KadiriLumley2014.CostaSplit
