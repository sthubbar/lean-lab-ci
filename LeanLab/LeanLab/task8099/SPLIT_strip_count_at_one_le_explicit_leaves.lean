import LeanLab.PNTPort.StrongPNT.Rectangle
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Leaves of the two border steps of `HelfgottMajor/SPLIT_strip_count_at_one_le_explicit`

The rectangle argument principle for `strip_count_at_one_le_explicit` needs two facts on the
border of the box `[-1/4, 5/4] x [-3/2, 3/2]`: the logarithmic derivative of the `L`-function
is at most `0.5 log q + 11.7` there, and the `L`-function has no zero there.  Both are split
into the principal character case, where the pole-removed `LFunctionTrivChar₁` is used, and
the nonprincipal case.

These four case statements are the open input.  The parent file proves its two border
theorems from them by the case split on `chi = 1`, so the parent file itself carries no
`sorry`.  Paper step: H. A. Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4,
Section 4.6, the explicit height-one zero count of a primitive character.

AI wrote this Lean code.  Binary Goldbach is open.
-/
namespace LeanLab.task8099.SplitStripCount

/-- LEAF: principal character case of the border bound.  On the border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` the logarithmic derivative of the pole-removed trivial character
`L`-function `LFunctionTrivChar₁ q` is at most `0.5 log q + 11.7`.  This is the count-free
pointwise analytic input of the rectangle argument principle, on a fixed contour. -/
theorem border_norm_logDeriv_le_principal (q : ℕ) [NeZero q] :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      ‖logDeriv (DirichletCharacter.LFunctionTrivChar₁ q) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  sorry

/-- LEAF: nonprincipal character case of the border bound.  On the border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` the logarithmic derivative of `L χ`, for a primitive character
`χ` that is not trivial, is at most `0.5 log q + 11.7`.  The right edge is a Dirichlet series
bound; the other three edges need the functional equation and the convexity of `L χ`. -/
theorem border_norm_logDeriv_le_nonprincipal (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤ 0.5 * Real.log q + 11.7 := by
  sorry

/-- LEAF: principal character case of the zero-free border.  The border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` carries no zero of the pole-removed trivial character
`L`-function `LFunctionTrivChar₁ q`. -/
theorem border_zero_free_principal (q : ℕ) [NeZero q] :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      DirichletCharacter.LFunctionTrivChar₁ q u ≠ 0 := by
  sorry

/-- LEAF: nonprincipal character case of the zero-free border.  The border of the box
`[-1/4, 5/4] x [-3/2, 3/2]` carries no zero of `L χ` for a primitive character `χ` that is
not trivial.  This is a zero-free region at height `3/2` for every modulus `q`, explicit in
the conductor. -/
theorem border_zero_free_nonprincipal (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      DirichletCharacter.LFunction χ u ≠ 0 := by
  sorry

end LeanLab.task8099.SplitStripCount
