import LeanLab.ChirreHagen2025.Statements

/-!
P0075 page 5 equation 2.11, definitions shared by the Taylor and Berndt proofs.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp272a

/-- P0075 page 5, the regular part of the Laurent expansion at one.
The value at zero is the constant Laurent coefficient, Euler's constant. -/
noncomputable def regularPart (z : ℂ) : ℂ :=
  if z = 0 then (Real.eulerMascheroniConstant : ℂ) else riemannZeta (1 + z) - 1 / z

/-- P0075 page 5, equation 2.11. The Taylor coefficient of the regular part.
This is the paper's coefficient `(-1)^n * gamma_n / n!`. -/
noncomputable def laurentCoeff (n : ℕ) : ℂ :=
  iteratedDeriv n regularPart 0 / (Nat.factorial n : ℂ)

end LeanLab.ChirreHagen2025.Decomp272a
