import LeanLab.HelfgottMajor.SPLIT_border_logDeriv_le_of_one_le_re

/-!
# Decomposition of the nonprincipal logarithmic derivative estimate near one

This file isolates the geometric reduction and the two analytic estimates needed for
`border_nonprincipal_logDeriv_le_near_one`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitStripCount

open Real MeasureTheory Set Filter
open scoped Topology LSeries.notation
open LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF: the geometric step that every point of the lower horizontal border segment has
imaginary part of absolute value three halves. -/
theorem near_one_border_imag (u : ℂ)
    (hu : u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ)
      (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ))
    (hre : 1 ≤ u.re) (hre2 : u.re ≤ 11 / 10) :
    |u.im| = 3 / 2 := by
  have hzre : ((⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ)).re = -1/4 := rfl
  have hzim : ((⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ)).im = -3/2 := rfl
  have hwre : ((⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ)).re = 5/4 := rfl
  have hwim : ((⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ)).im = 3/2 := rfl
  simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
    hzre, hzim, hwre, hwim] at hu
  rcases hu with ((⟨-, hi⟩ | ⟨hr, -⟩) | ⟨⟨-, hi⟩) | ⟨hr, -⟩)
  · rw [hi]
    norm_num
  · linarith
  · rw [hi]
    norm_num
  · linarith

/-- LEAF: the zero-free step on the horizontal segment with real part from one to eleven
tenths and absolute imaginary part three halves. -/
theorem near_one_horizontal_zero_free (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (u : ℂ) (hre : 1 ≤ u.re) (hre2 : u.re ≤ 11 / 10) (him : |u.im| = 3 / 2) :
    DirichletCharacter.LFunction χ u ≠ 0 := by
  sorry

/-- LEAF: the real-part estimate for the logarithmic derivative on the horizontal segment,
conditional only on the preceding zero-free step. -/
theorem near_one_logDeriv_real_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (u : ℂ) (hre : 1 ≤ u.re) (hre2 : u.re ≤ 11 / 10) (him : |u.im| = 3 / 2)
    (hzero : DirichletCharacter.LFunction χ u ≠ 0) :
    |(logDeriv (DirichletCharacter.LFunction χ) u).re| ≤ 0.5 * log q + 5.85 := by
  sorry

/-- LEAF: the imaginary-part estimate for the logarithmic derivative on the horizontal
segment, conditional only on the preceding zero-free step. -/
theorem near_one_logDeriv_imag_le (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1)
    (u : ℂ) (hre : 1 ≤ u.re) (hre2 : u.re ≤ 11 / 10) (him : |u.im| = 3 / 2)
    (hzero : DirichletCharacter.LFunction χ u ≠ 0) :
    |(logDeriv (DirichletCharacter.LFunction χ) u).im| ≤ 5.85 := by
  sorry

/-- The nonprincipal logarithmic derivative estimate near one, assembled from the geometric
reduction, the zero-free step, and the two component estimates. -/
theorem border_nonprincipal_logDeriv_le_near_one_F5989 (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) :
    ∀ u ∈ RectangleBorder (⟨(-1/4 : ℝ), (-3/2 : ℝ)⟩ : ℂ) (⟨(5/4 : ℝ), (3/2 : ℝ)⟩ : ℂ),
      1 ≤ u.re → u.re ≤ 11 / 10 →
      ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤ 0.5 * log q + 11.7 := by
  intro u hu hre hre2
  have him := near_one_border_imag u hu hre hre2
  have hzero := near_one_horizontal_zero_free q χ hχ hχ1 u hre hre2 him
  have hreal := near_one_logDeriv_real_le q χ hχ hχ1 u hre hre2 him hzero
  have himag := near_one_logDeriv_imag_le q χ hχ hχ1 u hre hre2 him hzero
  calc
    ‖logDeriv (DirichletCharacter.LFunction χ) u‖ ≤
        |(logDeriv (DirichletCharacter.LFunction χ) u).re| +
          |(logDeriv (DirichletCharacter.LFunction χ) u).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (0.5 * log q + 5.85) + 5.85 := add_le_add hreal himag
    _ = 0.5 * log q + 11.7 := by norm_num; ring

end LeanLab.HelfgottMajor.SplitStripCount
