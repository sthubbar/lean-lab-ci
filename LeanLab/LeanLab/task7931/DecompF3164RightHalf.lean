import LeanLab.HelfgottMajor.ZeroCount1623

/-!
# Right half of the conductor sixteen window, repair of FREE-gq-1 task7931

`HelfgottMajor/DecompF3164` reduces `book_count_band_above_one_mult_le_card_level_sixteen_F1607`
to `LEAF_window_empty_sixteen_F3164`: a primitive character of conductor `16` has no strip zero
of `L(s, chi)` in the window `1 < Im rho <= 2 pi e / 16`, which is about `1.0675`. Helfgott,
Major arcs for Goldbach's problem, arXiv 1305.2897v4, Section 4.6 page 56, takes the zeros of
small conductor from Platt's rigorous verification [Pla11].

The FREE arm of task7931 closed that leaf by placing the missing finite verification as a new
statement carrying a `sorry` inside `DecompF3164.lean` itself, which an existing file may never
gain. The repair moves the missing input here, as a leaf of its own, and proves the parent in
place from it with the reflection argument:

* PROVED, reused: `Feed1127LowZeroRightHalf.LFunction_one_sub_conj_eq_zero`, the reflection
  `rho -> 1 - conj rho` of strip zeros of a primitive `L(s, chi)`, from Mathlib's functional
  equation `IsPrimitive.completedLFunction_one_sub` and Schwarz reflection, Davenport,
  Multiplicative Number Theory, Chapter 9. It keeps `Im rho` and sends `Re rho` to `1 - Re rho`.
  It is imported by `DecompF3164` and not by this file, which needs no mathematics of its own.
* OPEN LEAF `leaf_rightHalf_window_sixteen_7931`: no zero with `1/2 <= Re rho < 1` and
  `1 < Im rho <= 2 pi e / 16` for a primitive `chi` of conductor `16`, Platt's verification as
  cited at P0014 Section 4.6 page 56. It is the same missing input as
  `SPLIT_S1_window_sixteen.LEAF_rightHalf_window_sixteen_S1`; that module imports `DecompF3164`
  and cannot be imported by it, so the input is named again here, which is the whole content of
  this file.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF: Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4 Section 4.6 page 56,
Platt's rigorous verification [Pla11] of the zeros of `L(s, chi)` for small conductor, here
conductor `16` restricted to the right half of the window: a primitive character `chi` of
conductor `16` has no zero `rho` of `L(s, chi)` with `1/2 <= Re rho < 1` and
`1 < Im rho <= 2 pi e / 16`. The left half of the window follows by the functional equation,
which `DecompF3164` does. Class HARD. -/
theorem leaf_rightHalf_window_sixteen_7931 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 1 < ρ.im →
      2 * Real.pi * Real.exp 1 / (q : ℝ) < ρ.im := by
  sorry

end LeanLab.HelfgottMajor.ZeroCount1623
