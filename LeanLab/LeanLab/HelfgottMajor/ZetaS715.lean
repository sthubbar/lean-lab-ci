import Mathlib

/-! AI wrote this Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- S of T, Bellotti and Wong arXiv 2412.15470v2 page 3 and Trudgian 2012: one over pi times the
change of the argument of zeta along the segments from 2 to 2 + iT and from 2 + iT to 1/2 + iT,
starting from arg zeta of 2 = 0, written as the imaginary part of the integral of the logarithmic
derivative. Book Part I page 73 writes the same S of T as one over 2 pi times the change of
argument along the symmetric contour C. Meaningful only when no zero of zeta lies on the path;
every statement below about it assumes that. -/
noncomputable def zetaS (T : ℝ) : ℝ :=
  ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
    ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im / Real.pi

end LeanLab.HelfgottMajor.BookZeroS1127
