import LeanLab.HelfgottMajor.Feed1122BandZeroFree
import LeanLab.HelfgottMajor.DecompF3164
import LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf

/-!
# Split of the conductor sixteen band window exclusion, FREE-nv-14 task6508

The target says that a primitive Dirichlet character of modulus sixteen has no strip zero of
its `L`-function with imaginary part above one and at most `2πe/16`. The split uses the
functional equation to reduce the strip to its right half. The remaining finite window check
is isolated in one leaf.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1122BandZeroFree
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF Window height arithmetic: the upper endpoint of the conductor sixteen window is
strictly below `1.07`. -/
theorem LEAF_window_height_upper_F6508 :
    (2 : ℝ) * Real.pi * Real.exp 1 / 16 < 1.07 := by
  exact ZeroCount1623.LEAF_height_bound_sixteen_F3164

/-- LEAF Right half exclusion: for a primitive character of modulus sixteen, a zero of its
`L`-function in the right half of the strip either has imaginary part at most one or has
imaginary part at least `1.07`. -/
theorem LEAF_right_half_height_case_F6508 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      ρ.im ≤ 1 ∨ 1.07 ≤ ρ.im := by
  sorry

/-- LEAF Left half exclusion: for a primitive character of modulus sixteen, a zero of its
`L`-function in the left half of the strip either has imaginary part at most one or has
imaginary part at least `1.07`. The functional equation reflects such a zero into the right
half. -/
theorem LEAF_left_half_height_case_F6508 (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 / 2 →
      ρ.im ≤ 1 ∨ 1.07 ≤ ρ.im := by
  intro ρ hL h0 h1
  have hq1 : q ≠ 1 := by omega
  have hz := Feed1127LowZeroRightHalf.LFunction_one_sub_conj_eq_zero χ hχ hq1 hL h0 h1
  have hright := LEAF_right_half_height_case_F6508 χ hχ hq (1 - (starRingEnd ℂ) ρ) hz
    (by simp; linarith) (by simp; linarith)
  simpa using hright

/-- Assembly of the conductor sixteen band window exclusion. The height leaf places the
window below `1.07`. The two half-strip leaves then exclude every strip zero above one. -/
theorem band_window_zero_free_level_sixteen_F6508 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 16) : ∀ ρ ∈ stripZeros χ (2 * Real.pi * Real.exp 1 / (q : ℝ)), ρ.im ≤ 1 := by
  intro ρ hρ
  obtain ⟨hL, h0, h1, habs⟩ := hρ
  by_contra him
  have him' : 1 < ρ.im := lt_of_not_ge him
  have hT : ρ.im ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ) :=
    le_trans (le_abs_self _) habs
  have hupper := LEAF_window_height_upper_F6508
  have hsmall : ρ.im < 1.07 := by
    rw [hq] at hT
    linarith
  rcases le_or_gt (1 / 2) ρ.re with hr | hl
  · rcases LEAF_right_half_height_case_F6508 χ hχ hq ρ hL hr h1 with hcase | hcase
    · linarith
    · linarith
  · rcases LEAF_left_half_height_case_F6508 χ hχ hq ρ hL h0 hl with hcase | hcase
    · linarith
    · linarith

end LeanLab.HelfgottMajor.Feed1122BandZeroFree
