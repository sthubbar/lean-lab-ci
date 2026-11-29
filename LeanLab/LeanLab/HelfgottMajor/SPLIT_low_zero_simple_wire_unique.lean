import LeanLab.HelfgottMajor.SPLIT_low_zero_simple_thirteen_seventeen
import LeanLab.HelfgottMajor.SPLIT_low_zero_unique_thirteen_seventeen

/-!
# Wiring the simplicity derivative leaves to the isolation leaves, burst 20261129 S3

The split file `SPLIT_low_zero_simple_thirteen_seventeen` carries two LEAF lemmas,
`thirteen_low_zero_deriv_ne_zero` and `seventeen_low_zero_deriv_ne_zero`: for `χ` primitive
modulo `13`, respectively `17`, `L'(ρ, χ) ≠ 0` at a zero `ρ` within `1/100` of
`c = 1/2 + 0.88396 i`, respectively `c = 1/2 + 0.39131 i`. The same file proves
`deriv_ne_zero_of_centre_osc_bound`: `‖f'(c)‖ ≥ 1/2` and `‖f'(ρ) - f'(c)‖ ≤ 1/10` give
`f'(ρ) ≠ 0`.

The split file `SPLIT_low_zero_unique_thirteen_seventeen` carries, under the very same
hypotheses, the centre bound LEAFs `thirteen_deriv_centre_ge`, `seventeen_deriv_centre_ge` and
the oscillation bound LEAFs `thirteen_deriv_osc_le`, `seventeen_deriv_osc_le`, which are the
isolation part of Platt's verification [Pla11], cited in Helfgott arXiv 1305.2897v4 Section 4.6
page 56. The simplicity step uses the same derivative enclosure: the zero `ρ` itself lies in
the disk, so the oscillation bound at `s = ρ` and the centre bound give `L'(ρ, χ) ≠ 0`.

This file proves the twins `thirteen_low_zero_deriv_ne_zero_of_leaves` and
`seventeen_low_zero_deriv_ne_zero_of_leaves`, with exactly the statements of the two
derivative leaves, from those four existing leaves. It adds no new sorry.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_wire
open Complex
open LeanLab.HelfgottMajor.ZeroCount1623

variable {q : ℕ} [NeZero q]

/-- Twin of `SPLIT_low_zero_simple_thirteen_seventeen.thirteen_low_zero_deriv_ne_zero`, exactly
its statement, from the centre and oscillation leaves `thirteen_deriv_centre_ge` and
`thirteen_deriv_osc_le` of `SPLIT_low_zero_unique_thirteen_seventeen`, taken with `ρ₀ = ρ` and
`s = ρ`, and the proved `deriv_ne_zero_of_centre_osc_bound`. -/
theorem thirteen_low_zero_deriv_ne_zero_of_leaves (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
  SPLIT_low_zero_simple_thirteen_seventeen.deriv_ne_zero_of_centre_osc_bound
    (DirichletCharacter.LFunction χ) ⟨1 / 2, 88396 / 100000⟩ ρ
    (SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_centre_ge χ hχ hq ρ hL hd)
    (SPLIT_low_zero_unique_thirteen_seventeen.thirteen_deriv_osc_le χ hχ hq ρ hL hd ρ hd)

/-- Twin of `SPLIT_low_zero_simple_thirteen_seventeen.seventeen_low_zero_deriv_ne_zero`,
exactly its statement, from the centre and oscillation leaves `seventeen_deriv_centre_ge` and
`seventeen_deriv_osc_le` of `SPLIT_low_zero_unique_thirteen_seventeen`, taken with `ρ₀ = ρ` and
`s = ρ`, and the proved `deriv_ne_zero_of_centre_osc_bound`. -/
theorem seventeen_low_zero_deriv_ne_zero_of_leaves (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
  SPLIT_low_zero_simple_thirteen_seventeen.deriv_ne_zero_of_centre_osc_bound
    (DirichletCharacter.LFunction χ) ⟨1 / 2, 39131 / 100000⟩ ρ
    (SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_centre_ge χ hχ hq ρ hL hd)
    (SPLIT_low_zero_unique_thirteen_seventeen.seventeen_deriv_osc_le χ hχ hq ρ hL hd ρ hd)

example : type_of% @thirteen_low_zero_deriv_ne_zero_of_leaves =
    type_of% @SPLIT_low_zero_simple_thirteen_seventeen.thirteen_low_zero_deriv_ne_zero := rfl

example : type_of% @seventeen_low_zero_deriv_ne_zero_of_leaves =
    type_of% @SPLIT_low_zero_simple_thirteen_seventeen.seventeen_low_zero_deriv_ne_zero := rfl

end LeanLab.HelfgottMajor.B1129S3_wire
