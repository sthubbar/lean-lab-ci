import LeanLab.HelfgottMajor.DecompF1602
import LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip

/-!
Split of `real_zero_mult_le_one_offcenter` in
`LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip`.

The target bounds by one the analytic multiplicity of an off-central real
zero of a Dirichlet `L`-function in the open critical strip. The split
isolates the passage to the underlying primitive character, the reflection
of real zeros and multiplicities about the central line, and the
nonvanishing of the derivative at a real zero in the right half of the
strip. The assembly theorem `real_zero_mult_le_one_offcenter_split` proves
the exact target from these leaves with no remaining open proof hole.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-- LEAF: Reduction to the primitive character, the vanishing step. On the
open critical strip the `L`-function of a Dirichlet character vanishes at a
point exactly when the `L`-function of its primitive inducing character
vanishes there, since the extra Euler factors are nonzero in the right
half plane. -/
theorem real_zero_primitiveCharacter_eq_zero (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ ρ = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 := by
  sorry

/-- LEAF: Reduction to the primitive character, the multiplicity identity.
On the open critical strip the analytic order of vanishing of the
`L`-function of a Dirichlet character at a zero equals the analytic order of
vanishing of the `L`-function of its primitive inducing character at the
same point. -/
theorem real_zero_mult_offcenter_eq_primitive (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ZeroCount1623.mult χ ρ =
      ZeroCount1623.mult χ.primitiveCharacter ρ := by
  exact _root_.LeanLab.HelfgottMajor.SplitGaussian123.mult_eq_primitiveCharacter q χ h0 h1 hz

/-- LEAF: Reflection symmetry on the real axis, the vanishing step. For a
primitive character and a real point of the open critical strip, the
`L`-function vanishes at the reflected point one minus the point exactly
when it vanishes at the point itself, by the functional equation and
conjugation symmetry. -/
theorem real_zero_offcenter_reflect_primitive_eq_zero (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0) :
    DirichletCharacter.LFunction ψ (1 - ρ) = 0 ↔
      DirichletCharacter.LFunction ψ ρ = 0 := by
  sorry

/-- LEAF: Reflection symmetry on the real axis, the multiplicity identity.
For a primitive character and a real point of the open critical strip, the
multiplicity at the reflected point one minus the point equals the
multiplicity at the point itself. -/
theorem real_zero_mult_offcenter_reflect_primitive (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0) :
    ZeroCount1623.mult ψ (1 - ρ) = ZeroCount1623.mult ψ ρ := by
  sorry

/-- LEAF: Nonvanishing of the derivative in the right half of the strip.
For a primitive character, a real strip zero with real part strictly
greater than one half is not a critical point of the `L`-function, so the
derivative of the `L`-function does not vanish at that zero. -/
theorem real_zero_deriv_ne_zero_right_half_of_isPrimitive (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (hright : (1 / 2 : ℝ) < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0)
    (hz : DirichletCharacter.LFunction ψ ρ = 0) :
    deriv (DirichletCharacter.LFunction ψ) ρ ≠ 0 := by
  sorry

/-- A zero of an `L`-function of a Dirichlet character at which the
derivative does not vanish has analytic multiplicity at most one. Proved
from analyticity off the point one. -/
private lemma real_zero_mult_le_one_of_deriv_ne_zero (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) {ρ : ℂ} (h1 : ρ.re < 1)
    (hL : DirichletCharacter.LFunction ψ ρ = 0)
    (hd : deriv (DirichletCharacter.LFunction ψ) ρ ≠ 0) :
    ZeroCount1623.mult ψ ρ ≤ 1 := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    norm_num at h1
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {s : ℂ | s ≠ 1} :=
    fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl hs)).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have han : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ :=
    hdiff.analyticAt (hopen.mem_nhds hne1)
  have hord := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL hd
  simp [ZeroCount1623.mult, analyticOrderNatAt, hord]

/-- Assembly: the exact target statement follows from the five leaves by
reducing to the primitive character, splitting the off-central real point
between the right and left halves of the strip, handling the right half
with the nonvanishing derivative leaf and reflecting the left half onto
the right half by the two symmetry leaves. -/
theorem real_zero_mult_le_one_offcenter_split (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hρ : ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset)
    (him : ρ.im = 0) (hne : ρ ≠ (1 / 2 : ℂ)) :
    ZeroCount1623.mult χ ρ ≤ 1 := by
  classical
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hmem : ρ ∈ ZeroCount1623.stripZeros χ (2 * π * exp 1 * exp 1 * exp 1 / q) :=
    (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).mem_toFinset.mp hρ
  obtain ⟨hLχ, hre0, hre1, _⟩ := hmem
  have hLψ : DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
    (real_zero_primitiveCharacter_eq_zero q χ hre0 hre1).mp hLχ
  have hmult : ZeroCount1623.mult χ ρ = ZeroCount1623.mult χ.primitiveCharacter ρ :=
    real_zero_mult_offcenter_eq_primitive q χ hre0 hre1 hLχ
  have hψ : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hre_ne : ρ.re ≠ (1 / 2 : ℝ) := by
    intro h
    apply hne
    apply Complex.ext
    · simpa using h
    · simpa using him
  by_cases hright : (1 / 2 : ℝ) < ρ.re
  · have hd := real_zero_deriv_ne_zero_right_half_of_isPrimitive
      χ.conductor χ.primitiveCharacter hψ hright hre1 him hLψ
    have hle := real_zero_mult_le_one_of_deriv_ne_zero χ.conductor
      χ.primitiveCharacter hre1 hLψ hd
    omega
  · have hlt : ρ.re < (1 / 2 : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt hright) hre_ne
    have hre'_0 : 0 < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hre'_1 : (1 - ρ).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have him' : (1 - ρ).im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, him, neg_zero]
    have hLψ' : DirichletCharacter.LFunction χ.primitiveCharacter (1 - ρ) = 0 :=
      (real_zero_offcenter_reflect_primitive_eq_zero χ.conductor
        χ.primitiveCharacter hψ hre0 hre1 him).mpr hLψ
    have hright' : (1 / 2 : ℝ) < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hd' := real_zero_deriv_ne_zero_right_half_of_isPrimitive
      χ.conductor χ.primitiveCharacter hψ hright' hre'_1 him' hLψ'
    have hle' := real_zero_mult_le_one_of_deriv_ne_zero χ.conductor
      χ.primitiveCharacter hre'_1 hLψ' hd'
    have hrel := real_zero_mult_offcenter_reflect_primitive χ.conductor
      χ.primitiveCharacter hψ hre0 hre1 him
    have hleψ : ZeroCount1623.mult χ.primitiveCharacter ρ ≤ 1 := by
      rw [← hrel]
      exact hle'
    omega

end LeanLab.HelfgottMajor.DecompF10073
