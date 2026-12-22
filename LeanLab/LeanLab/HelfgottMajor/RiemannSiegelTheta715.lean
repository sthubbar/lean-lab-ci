import Mathlib

/-! AI wrote this Lean code. Binary Goldbach is open.
This is the only copy of `rsTheta`; `BookZeroS1127b` imports it. -/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open Complex

/-- The Riemann Siegel theta function, theta of T = Im log Gamma of 1/4 + iT/2 minus T/2 log pi
with the branch continuous from theta of 0 = 0, written as the integral of its derivative, one half
of the real part of the digamma function at 1/4 + it/2, minus one half log pi. Book Part I page 73
uses it through 2 Im log Gamma of iT/2 + 1/4, the Gamma part of the change of argument on C. -/
noncomputable def rsTheta (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) -
    T / 2 * Real.log Real.pi

end LeanLab.HelfgottMajor.BookZeroS1127b
