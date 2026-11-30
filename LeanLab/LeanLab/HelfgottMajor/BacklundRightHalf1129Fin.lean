import LeanLab.HelfgottMajor.BacklundRightHalf1129
import LeanLab.HelfgottMajor.ZeroCount1623

/-!
# Finiteness half of the Backlund count leaf, burst fable-20261129 S3

PROVED `strip_zeros_below_200_finite`: the first conjunct of
`BacklundRightHalf1129.backlund_strip_count_le_79`, from the lab's
`ZeroCount1623.stripZeros_finite` at the trivial character modulo 1, the set counted by `N(T)`
in Helfgott arXiv 1305.2897v4 page 38 display 4.26. So the open content of that leaf is the
cardinality bound alone.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BacklundRightHalf1129
open Complex

/-- The zeros of `ζ` with `0 < Re < 1` and `0 < Im < 200` form a finite set. -/
theorem strip_zeros_below_200_finite :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.Finite := by
  refine (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite
    (1 : DirichletCharacter ℂ 1) 200).subset ?_
  intro ρ hρ
  obtain ⟨hz, h0, h1, h2, h3⟩ := hρ
  refine ⟨?_, h0, h1, ?_⟩
  · rw [DirichletCharacter.LFunction_modOne_eq]; exact hz
  · rw [abs_le]; constructor <;> linarith

end LeanLab.HelfgottMajor.BacklundRightHalf1129

#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.strip_zeros_below_200_finite
