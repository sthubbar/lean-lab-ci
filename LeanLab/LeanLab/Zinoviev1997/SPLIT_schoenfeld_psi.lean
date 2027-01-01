/-
Split of the sealed leaf schoenfeld_psi of Zinoviev1997/Decomp575c into four interval
leaves and an assembly with no sorry. The lower three leaves are bounded interval
estimates on 75 < x <= 100, 100 < x <= 1000 and 1000 < x <= 10000, each finite in terms
of the integer blocks of the step function psi. The fourth leaf is the analytic tail
estimate under GRH on x >= 10000. The assembly is a case split over the four intervals.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Zinoviev1997.Decomp575c

namespace LeanLab.Zinoviev1997.Decomp575c
open LeanLab.Zinoviev1997.State1546 ArithmeticFunction

/-- LEAF: first bounded interval step of the psi error estimate. On the initial interval
75 < x <= 100 the inequality is checked on the finitely many integer blocks of the step
function psi, with the tightest block near 96 and 97. No analytic input is used here. -/
theorem schoenfeld_psi_low_band {x : ℝ} (hx : 75 < x) (hx100 : x ≤ 100) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  sorry

/-- LEAF: second bounded interval step of the psi error estimate. On the interval
100 < x <= 1000 the same inequality is checked on the finitely many integer blocks of
psi after the tightest low block and before the scale of one thousand. -/
theorem schoenfeld_psi_mid_band {x : ℝ} (hx : 100 < x) (hx1000 : x ≤ 1000) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  sorry

/-- LEAF: third bounded interval step of the psi error estimate. On the interval
1000 < x <= 10000 the same inequality is checked on the finitely many integer blocks of
psi before the analytic tail takes over at ten thousand. -/
theorem schoenfeld_psi_high_band {x : ℝ} (hx : 1000 < x) (hx10000 : x ≤ 10000) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  sorry

/-- LEAF: asymptotic tail step of the psi error estimate. Under GRH and for x >= 10000,
the explicit formula for psi bounds the zero sum and the elementary terms jointly by the
square root x log squared x divided by eight pi term. This is the analytic step carrying
the full constant on the unbounded range. -/
theorem schoenfeld_psi_tail (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 10000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  sorry

/-- Assembly of the four interval leaves into the full psi error bound. -/
theorem schoenfeld_psi_split (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 75 < x) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  by_cases h1 : x ≤ 100
  · exact schoenfeld_psi_low_band hx h1
  · have hx100 : 100 < x := lt_of_not_ge h1
    by_cases h2 : x ≤ 1000
    · exact schoenfeld_psi_mid_band hx100 h2
    · have hx1000 : 1000 < x := lt_of_not_ge h2
      by_cases h3 : x ≤ 10000
      · exact schoenfeld_psi_high_band hx1000 h3
      · have hx10000 : 10000 ≤ x := le_of_not_ge h3
        exact schoenfeld_psi_tail hG hx10000

end LeanLab.Zinoviev1997.Decomp575c
