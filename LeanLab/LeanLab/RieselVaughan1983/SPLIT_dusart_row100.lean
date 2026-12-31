import LeanLab.RieselVaughan1983.S143SplitDusartRows

/-!
Split of the leaf dusart_row100 into three band estimates on the interval
100 ≤ log x ≤ 300. Each leaf covers a proper subinterval of the band, so each
is strictly weaker than the whole-band statement. The assembly
dusart_row100_split has no sorry of its own and does not use the original
target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev

namespace LeanLab.RieselVaughan1983.S143SplitDusartRows

/-- LEAF: the theta error bound on the lower band, 100 ≤ log x ≤ 150. -/
theorem dusart_row100_band_low (x : ℝ) (hx : 0 < x) (hb : 100 ≤ log x)
    (hu : log x ≤ 150) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  sorry

/-- LEAF: the theta error bound on the middle band, 150 ≤ log x ≤ 220. -/
theorem dusart_row100_band_mid (x : ℝ) (hx : 0 < x) (hb : 150 ≤ log x)
    (hu : log x ≤ 220) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  sorry

/-- LEAF: the theta error bound on the upper band, 220 ≤ log x ≤ 300. -/
theorem dusart_row100_band_high (x : ℝ) (hx : 0 < x) (hb : 220 ≤ log x)
    (hu : log x ≤ 300) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  sorry

/-- Assembly of the three band leaves into the full band estimate. -/
theorem dusart_row100_split (x : ℝ) (hx : 0 < x) (hb : 100 ≤ log x) (hu : log x ≤ 300) :
    |θ x - x| < (2903 / 100000000000000 : ℝ) * x := by
  by_cases h1 : log x ≤ 150
  · exact dusart_row100_band_low x hx hb h1
  · by_cases h2 : log x ≤ 220
    · exact dusart_row100_band_mid x hx (by linarith) h2
    · exact dusart_row100_band_high x hx (by linarith) hu

end LeanLab.RieselVaughan1983.S143SplitDusartRows
