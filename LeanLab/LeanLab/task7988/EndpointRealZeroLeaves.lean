import LeanLab.HelfgottMajor.ZeroCount1623

/-!
# Leaves of `HelfgottMajor/SPLIT_endpoint_real_zero_sum_le.lean`, unit task7988

`HelfgottMajor/SPLIT_endpoint_real_zero_sum_le.lean` splits the target
`Decomp388a.endpoint_real_zero_sum_le` into two open statements about real zeros of a primitive
`L(s, chi)`.  The two open statements are stated in this file, each under a `LEAF` doc comment
naming the paper step, so that the existing file carries no `sorry`:

* `real_strip_zero_eq_half_of_primitive`: every real zero `beta` in `(0, 1)` of `L(s, chi)` is
  `1/2`, which for real `chi` is the absence of a Landau Siegel zero, Davenport chapter 14;
  open for general conductor `q`;
* `central_zero_mult_le_one_of_eq_zero`: at the central point `1/2` a vanishing value has
  multiplicity at most one, a Chowla type statement, Chowla 1965; open in general.

The third statement here is proved, not assumed: a nonzero value at `1/2` forces multiplicity
zero, which is the `L(1/2, chi) = 0`-free case of the second statement.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.task7988.EndpointRealZero

open Real

variable {q : ℕ} [NeZero q]

/-- LEAF: real zeros of a primitive `L(s, chi)` lie at `1/2`; the absence of real zeros off the
critical line, which for real `chi` is the absence of a Landau Siegel zero, Davenport chapter 14,
an open problem for general `q`; verified only for finitely many moduli, for instance by
Platt's computations.  HARD. -/
theorem real_strip_zero_eq_half_of_primitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : 2 * π ≤ (q : ℝ)) {β : ℝ} (h0 : 0 < β) (h1 : β < 1)
    (hz : DirichletCharacter.LFunction χ β = 0) : β = 1 / 2 := by
  sorry

/-- LEAF: the order of vanishing of a primitive `L(s, chi)` at the central point `1/2` is at most
one for a character whose value there vanishes; for real `chi` Chowla's conjecture says the order
is zero, open in general.  HARD. -/
theorem central_zero_mult_le_one_of_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) = 0) :
    LeanLab.HelfgottMajor.ZeroCount1623.mult χ (1 / 2) ≤ 1 := by
  sorry

/-- A nonzero value at `1/2` forces multiplicity zero: the analytic order of a function at a point
where it does not vanish is zero. -/
theorem mult_eq_zero_of_ne_zero (χ : DirichletCharacter ℂ q)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) ≠ 0) :
    LeanLab.HelfgottMajor.ZeroCount1623.mult χ (1 / 2) = 0 := by
  unfold LeanLab.HelfgottMajor.ZeroCount1623.mult
  have h := analyticOrderAt_eq_zero.mpr (Or.inr hz)
  simp only [analyticOrderNatAt, h, ENat.toNat_zero]

end LeanLab.task7988.EndpointRealZero
