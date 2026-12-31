import LeanLab.RamareSaouter2003.Decomp290b

/-!
Split of the finite-range zero-count error estimate into four one-sided
subinterval bounds. The assembly combines the two signs on each of the two
height arcs and uses no sorry.
-/

namespace LeanLab.RamareSaouter2003.Decomp290b

open Real Row1

/-- LEAF. Upper one-sided error estimate on the lower height arc, T between
1000 and 1200: the zero count does not exceed the main term by more than 2. -/
theorem low_count_upper_low (T : ℝ) (hT : 1000 ≤ T) (hThi : T ≤ 1200) :
    L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8) ≤ 2 := by
  sorry

/-- LEAF. Upper one-sided error estimate on the upper height arc, T between
1200 and 1400: the zero count does not exceed the main term by more than 2. -/
theorem low_count_upper_high (T : ℝ) (hT : 1200 ≤ T) (hThi : T ≤ 1400) :
    L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8) ≤ 2 := by
  sorry

/-- LEAF. Lower one-sided error estimate on the lower height arc, T between
1000 and 1200: the main term does not exceed the zero count by more than 2. -/
theorem low_count_lower_low (T : ℝ) (hT : 1000 ≤ T) (hThi : T ≤ 1200) :
    -(L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)) ≤ 2 := by
  sorry

/-- LEAF. Lower one-sided error estimate on the upper height arc, T between
1200 and 1400: the main term does not exceed the zero count by more than 2. -/
theorem low_count_lower_high (T : ℝ) (hT : 1200 ≤ T) (hThi : T ≤ 1400) :
    -(L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)) ≤ 2 := by
  sorry

theorem low_count_split (T : ℝ) (hT : 1000 ≤ T) (hThi : T ≤ 1400) :
    |L1Zeta.NZr T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8)| ≤ 2 := by
  exact abs_le.mpr ⟨by
    by_cases h : T ≤ 1200
    · have h1 := low_count_lower_low T hT h
      linarith
    · have h1 := low_count_lower_high T (by linarith) hThi
      linarith, by
    by_cases h : T ≤ 1200
    · have h1 := low_count_upper_low T hT h
      linarith
    · have h1 := low_count_upper_high T (by linarith) hThi
      linarith⟩

end LeanLab.RamareSaouter2003.Decomp290b
