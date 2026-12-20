/-
Schoenfeld 1976 page 358 epsilon column, four row split of the open LEAF
Decomp426a.schoenfeld_relative_rows. Source
https://doi.org/10.1090/S0025-5718-1976-0457373-X.
AI wrote the Lean code. Binary Goldbach is open.
The four row leaves below are the branch split of Decomp426a.schoenfeld_relative_rows.
The assembly in Decomp426a proves schoenfeld_relative_rows from them.
-/
import Mathlib.NumberTheory.Chebyshev

namespace LeanLab.RieselVaughan1983.Decomp426aLeaves
open Real Chebyshev

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 921/50 = 18.42 with u = 20:
for 921/50 <= log t <= 20, the absolute value of psi t minus t is below
11976/10000000 times t. HARD -/
theorem schoenfeld_relative_rows_row1 (t : ℝ) (ht : 0 < t)
    (hb : (921 / 50 : ℝ) ≤ log t) (hu : log t ≤ 20) :
    |psi t - t| < (11976 / 10000000 : ℝ) * t := by
  sorry

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 20 with u = 35:
for 20 <= log t <= 35, the absolute value of psi t minus t is below
65759/100000000 times t. HARD -/
theorem schoenfeld_relative_rows_row2 (t : ℝ) (ht : 0 < t)
    (hb : (20 : ℝ) ≤ log t) (hu : log t ≤ 35) :
    |psi t - t| < (65759 / 100000000 : ℝ) * t := by
  sorry

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 35 with u = 1000:
for 35 <= log t <= 1000, the absolute value of psi t minus t is below
18314/1000000000 times t. HARD -/
theorem schoenfeld_relative_rows_row3 (t : ℝ) (ht : 0 < t)
    (hb : (35 : ℝ) ≤ log t) (hu : log t ≤ 1000) :
    |psi t - t| < (18314 / 1000000000 : ℝ) * t := by
  sorry

/-- LEAF: Schoenfeld 1976 page 358, epsilon column at b = 1000 with u = 1950:
for 1000 <= log t <= 1950, the absolute value of psi t minus t is below
70481/10000000000 times t. HARD -/
theorem schoenfeld_relative_rows_row4 (t : ℝ) (ht : 0 < t)
    (hb : (1000 : ℝ) ≤ log t) (hu : log t ≤ 1950) :
    |psi t - t| < (70481 / 10000000000 : ℝ) * t := by
  sorry

end LeanLab.RieselVaughan1983.Decomp426aLeaves
