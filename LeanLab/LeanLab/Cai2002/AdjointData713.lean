/-
Existing integral data for Nathanson chapter 9, pages 263 to 265.
Split1122bAdjoint8 also uses these shared declarations.
The declarations moved here keep their original statements.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.BoundaryData713

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- The entire exponential integral Ein x = the integral over [0, x] of (1 - e ^ -t) / t,
used in the adjoint function of Nathanson Theorem 9.4, as quoted by BJS arXiv 2207.09452
page 6. -/
def einB8 (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 - exp (-t)) / t

/-- The adjoint function of Nathanson Theorem 9.4, as quoted by BJS arXiv 2207.09452 page 6:
q(s) = the integral over x > 0 of exp (- s x - Ein x). -/
def adjQB8 (s : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), exp (-s * x - einB8 x)

end LeanLab.Cai2002
