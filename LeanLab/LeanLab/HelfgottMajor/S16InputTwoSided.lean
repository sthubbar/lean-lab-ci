import LeanLab.HelfgottArcs.Statements
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
# S16: the two sided GRH input from a one sided verification

P0014, Helfgott, Major arcs for Goldbach's problem, arXiv 1305.2897v4, section 1.2, page 6,
defines a verification of GRH up to `T_q` as: every non-trivial zero `ρ = σ + iτ` with
`|τ| ≤ T_q` has real part `1/2`. Section 4.6, page 56, and the abstract of Platt's paper speak
of zeros with imaginary part at most `T_q`, and the header of
`LeanLab/GRHComputations/Statements.lean` records the QUESTION whether both signs of the
ordinate are covered.

This file answers it: nothing is lost either way. The primitive characters of a modulus are
closed under inversion and `L(conj s, χ⁻¹) = conj L(s, χ)`, `ZeroCount1623.LFunction_inv_conj`,
so a verification for the ordinates `0 ≤ τ ≤ T_q` of every primitive character gives the two
sided statement. Both `GRHComputations.GRHCheck` and `HelfgottArcs.HelfgottInput`, the named
input of `Decomp123.Theorem11`, follow from their one sided forms.

No sorry, no new definition. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16InputTwoSided
open ComplexConjugate LeanLab.HelfgottArcs LeanLab.GRHComputations

/-- The inverse of a primitive character is primitive, Mathlib `conductor_inv`. Proved. -/
theorem isPrimitive_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    χ⁻¹.IsPrimitive := by
  simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv] using hχ

/-- A zero `s` of `L(·, χ)` with real part below `1` gives the zero `conj s` of `L(·, χ⁻¹)`,
the reflection behind the two signs of the ordinate in P0014 section 1.2, page 6. Proved from
`ZeroCount1623.LFunction_inv_conj`. -/
theorem zero_inv_conj {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : DirichletCharacter.LFunction χ s = 0) (h1 : s.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (conj s) = 0 := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at h1
    simp at h1
  rw [ZeroCount1623.LFunction_inv_conj χ hs1, hs, map_zero]

/-- P0014 section 1.2, page 6, the definition of a GRH verification up to `T_q`, against the
one sided wording of section 4.6, page 56: a verification for the ordinates `0 ≤ Im s ≤ T q`
of every primitive character of modulus at most `Q` is the two sided check
`GRHComputations.GRHCheck Q T`, whose ordinates range over `|Im s| ≤ T q`. Proved. -/
theorem grhCheck_of_upper_half (Q : ℕ) (T : ℕ → ℝ)
    (h : ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        0 ≤ s.im → s.im ≤ T q → s.re = 1 / 2) :
    GRHCheck Q T := by
  unfold GRHCheck
  intro q _ hq χ hχ s hs h0 h1 him
  rcases le_or_gt 0 s.im with hpos | hneg
  · exact h q hq χ hχ s hs h0 h1 hpos (by rwa [abs_of_nonneg hpos] at him)
  · have hz := zero_inv_conj χ hs h1
    have hre : (conj s).re = s.re := Complex.conj_re s
    have him' : (conj s).im = -s.im := Complex.conj_im s
    have := h q hq χ⁻¹ (isPrimitive_inv χ hχ) (conj s) hz (by rw [hre]; exact h0)
      (by rw [hre]; exact h1) (by rw [him']; linarith)
      (by rw [him']; rwa [abs_of_neg hneg] at him)
    rwa [hre] at this

/-- The converse, for the record: the two sided check contains the one sided one. Proved. -/
theorem upper_half_of_grhCheck (Q : ℕ) (T : ℕ → ℝ) (h : GRHCheck Q T) :
    ∀ (q : ℕ) [NeZero q], q ≤ Q → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
        0 ≤ s.im → s.im ≤ T q → s.re = 1 / 2 :=
  fun q _ hq χ hχ s hs h0 h1 hpos him =>
    h q hq χ hχ s hs h0 h1 (by rwa [abs_of_nonneg hpos])

/-- P0014 section 1.2, page 6, and section 4.6, page 56: the named input
`HelfgottArcs.HelfgottInput` of `Decomp123.Theorem11`, which ranges over `|Im s| ≤ T_q`, follows
from the same ranges read one sided, `0 ≤ Im s ≤ T_q`: all odd `q ≤ 3 · 10^5` with
`T_q = 10^8 / q`, all even `q ≤ 4 · 10^5` with `T_q = max(10^8 / q, 200 + 7.5 · 10^7 / q)`.
Proved. -/
theorem helfgottInput_of_upper_half
    (h : ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 → 0 ≤ s.im →
        ((¬ Even q ∧ q ≤ 300000 ∧ s.im ≤ 10 ^ 8 / (q : ℝ)) ∨
          (Even q ∧ q ≤ 400000 ∧
            s.im ≤ max (10 ^ 8 / (q : ℝ)) (200 + 7.5e7 / (q : ℝ)))) → s.re = 1 / 2) :
    HelfgottInput := by
  unfold HelfgottInput
  intro q _ χ hχ s hs h0 h1 hcase
  rcases le_or_gt 0 s.im with hpos | hneg
  · rw [abs_of_nonneg hpos] at hcase
    exact h q χ hχ s hs h0 h1 hpos hcase
  · have hz := zero_inv_conj χ hs h1
    have hre : (conj s).re = s.re := Complex.conj_re s
    have him' : (conj s).im = -s.im := Complex.conj_im s
    rw [abs_of_neg hneg] at hcase
    have := h q χ⁻¹ (isPrimitive_inv χ hχ) (conj s) hz (by rw [hre]; exact h0)
      (by rw [hre]; exact h1) (by rw [him']; linarith) (by rw [him']; exact hcase)
    rwa [hre] at this

end LeanLab.HelfgottMajor.S16InputTwoSided

#print axioms LeanLab.HelfgottMajor.S16InputTwoSided.isPrimitive_inv
#print axioms LeanLab.HelfgottMajor.S16InputTwoSided.zero_inv_conj
#print axioms LeanLab.HelfgottMajor.S16InputTwoSided.grhCheck_of_upper_half
#print axioms LeanLab.HelfgottMajor.S16InputTwoSided.upper_half_of_grhCheck
#print axioms LeanLab.HelfgottMajor.S16InputTwoSided.helfgottInput_of_upper_half
