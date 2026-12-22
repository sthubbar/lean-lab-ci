import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
The elementary fractional part bound used in the Voronoi argument on
Halupczok page 337 below display 2.2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SawtoothSumBound

/-- The sawtooth has absolute value at most one half. -/
theorem abs_sawtooth_le (t : ℝ) : |Int.fract t - 1 / 2| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end LeanLab.Halupczok2012.Feed1122SawtoothSumBound
