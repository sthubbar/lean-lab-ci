import LeanLab.ChirreHagen2025.Statements

/-!
P0075 page 3, the four-term budget for Backlund's approach.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp122b

/-- P0075 page 3, the bound obtained by adding the four terms of equation 2.1. -/
noncomputable def backlundRhs (u N : ℝ) : ℝ :=
  Real.log (N - 1) +
    1.001 * u * (Real.log N ^ 2 + 4 * Real.log N + 8) / (4 * Real.pi * Real.sqrt N) -
    Real.eulerMascheroniConstant + 1.3 / Real.log (N - 1) ^ 2 + 1 / u +
    Real.log N ^ 2 / (8 * Real.pi * Real.sqrt N)

end LeanLab.ChirreHagen2025.Decomp122b
