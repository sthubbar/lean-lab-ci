import LeanLab.HelfgottMajor.SPLIT_low_zero_deriv_bounds_thirteen_seventeen

/-!
# Split of the conductor thirteen two point lower bound, FREE-nv-9 task7052

The target compares the values of a Dirichlet `L` function at `1/2 + 0.88396 i` and at
`51/100 + 0.88396 i`. Helfgott Section 4.6 page 56 uses the underlying computation to isolate
the low zero. The numerical route here evaluates the two points separately by a finite
Euler Maclaurin approximation with a certified tail. Only the real coordinates are needed.

A high precision exploratory evaluation for the character selected by the zero hypothesis gives
real parts `0.007451800567...` at the shifted point and `0.000000142745...` at the centre. The
leaves use the loose rational bounds `7/1000` and `1/1000`. Their difference is at least `6/1000`,
and the norm of a complex number bounds its real part from above.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_derivBounds
open Complex Metric

variable {q : ℕ} [NeZero q]

/-- LEAF. The shifted point evaluation step: under the same primitive character and nearby zero
hypotheses as the target, the real part of `L(51/100 + 0.88396 i, χ)` is at least `7/1000`.
A finite Euler Maclaurin sum and its remainder estimate give this one coordinate inequality. -/
theorem thirteen_shift_re_ge_F7052 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    7 / 1000 ≤ (DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩).re := by
  sorry

/-- LEAF. The centre evaluation step: under the same primitive character and nearby zero
hypotheses as the target, the real part of `L(1/2 + 0.88396 i, χ)` is at most `1/1000`.
A finite Euler Maclaurin sum and its remainder estimate give this one coordinate inequality. -/
theorem thirteen_centre_re_le_F7052 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    (DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩).re ≤ 1 / 1000 := by
  sorry

/-- LEAF. The final complex norm step: if the real part of a complex number is at least `6/1000`,
then its norm is at least `6/1000`. This is the absolute value of the real coordinate followed by
the standard coordinate bound for the complex norm. -/
theorem thirteen_norm_of_re_ge_F7052 (z : ℂ) (hz : 6 / 1000 ≤ z.re) : 6 / 1000 ≤ ‖z‖ :=
  hz.trans (Complex.re_le_norm z)

/-- Assembly of the two point lower bound from separate real coordinate enclosures at the shifted
point and the centre, followed by the complex norm comparison. -/
theorem thirteen_L_diff_ge_F7052 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0) (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) : 6 / 1000 ≤ ‖DirichletCharacter.LFunction χ ⟨51 / 100, 88396 / 100000⟩ - DirichletCharacter.LFunction χ ⟨1 / 2, 88396 / 100000⟩‖ := by
  apply thirteen_norm_of_re_ge_F7052
  have hshift := thirteen_shift_re_ge_F7052 χ hχ hq ρ₀ hL hd
  have hcentre := thirteen_centre_re_le_F7052 χ hχ hq ρ₀ hL hd
  simp only [Complex.sub_re]
  norm_num at hshift hcentre ⊢
  linarith

#eval decide ((6 : Rat) / 1000 ≤ (7 : Rat) / 1000 - 1 / 1000)

end LeanLab.HelfgottMajor.B1129S3_derivBounds
