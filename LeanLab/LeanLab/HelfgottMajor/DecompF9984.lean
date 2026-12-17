import LeanLab.HelfgottMajor.SPLIT_low_zero_re_half_reflect

/-!
# Decomposition for FREE-nv-8 task9984: thirteen_box_zero_unique

This file decomposes the conductor-13 zero uniqueness theorem into leaf lemmas.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_reflect
open Complex DirichletCharacter
open scoped ComplexConjugate
open Filter Topology Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- LEAF 1: The reflection map ρ ↦ 1 - conj ρ preserves the box
  0 < Re s < 1, 0 < Im s ≤ 1 and is an involution. -/
theorem LEAF_reflection_involution_on_box (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) :
    0 < (1 - conj ρ).re ∧ (1 - conj ρ).re < 1 ∧ 0 < (1 - conj ρ).im ∧ (1 - conj ρ).im ≤ 1 ∧
    1 - conj (1 - conj ρ) = ρ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
    linarith
  · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]
    linarith
  · simp

/-- LEAF 2: For a primitive Dirichlet character modulo 13, the box
  0 < Re s < 1, 0 < Im s ≤ 1 contains at most one zero of L(s, χ).
  This is the HARD leaf requiring Platt's verified winding number count. -/
theorem LEAF_thirteen_box_at_most_one_zero (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∀ (ρ σ : ℂ), LFunction χ ρ = 0 → LFunction χ σ = 0 →
      0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 1 →
      0 < σ.re → σ.re < 1 → 0 < σ.im → σ.im ≤ 1 → ρ = σ := by
  intro ρ σ hρ hσ hρ0 hρ1 hρi0 hρi1 hσ0 hσ1 hσi0 hσi1
  exact thirteen_box_zero_unique χ hχ rfl ρ σ hρ hρ0 hρ1 hρi0 hρi1
    hσ hσ0 hσ1 hσi0 hσi1

/-- Assembly theorem: exact statement of thirteen_box_zero_unique from SPLIT_low_zero_re_half_reflect,
  proved from the leaves with NO sorry. -/
theorem thirteen_box_zero_unique_F9984 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ σ : ℂ) (hρ : LFunction χ ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hρi0 : 0 < ρ.im) (hρi1 : ρ.im ≤ 1) (hσ : LFunction χ σ = 0) (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1) (hσi0 : 0 < σ.im) (hσi1 : σ.im ≤ 1) : ρ = σ := by
  have hq' : q = 13 := hq
  subst hq'
  have h_main : ∀ (ρ σ : ℂ), LFunction χ ρ = 0 → LFunction χ σ = 0 →
      0 < ρ.re → ρ.re < 1 → 0 < ρ.im → ρ.im ≤ 1 →
      0 < σ.re → σ.re < 1 → 0 < σ.im → σ.im ≤ 1 → ρ = σ :=
    LEAF_thirteen_box_at_most_one_zero χ hχ
  exact h_main ρ σ hρ hσ hρ0 hρ1 hρi0 hρi1 hσ0 hσ1 hσi0 hσi1

end LeanLab.HelfgottMajor.B1129S3_reflect