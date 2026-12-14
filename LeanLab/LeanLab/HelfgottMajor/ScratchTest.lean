import Mathlib
import Mathlib.Analysis.Analytic.Order
import LeanLab.task783.RealZeroPairs
import LeanLab.HelfgottMajor.ZeroCount1623
import LeanLab.task7988.EndpointRealZeroLeaves

open Complex

variable {q : ℕ} [NeZero q]

#check analyticOrderNatAt
#check analyticOrderAt_eq_zero
#check DirichletCharacter.differentiableAt_LFunction
#check DirichletCharacter.LFunction_ne_zero_of_one_le_re

/-- Test: if L(1/2) ≠ 0 then mult = 0 -/
theorem test_mult_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hz : DirichletCharacter.LFunction χ (1 / 2 : ℂ) ≠ 0) :
    LeanLab.HelfgottMajor.ZeroCount1623.mult χ (1 / 2 : ℂ) = 0 :=
  LeanLab.task7988.EndpointRealZero.mult_eq_zero_of_ne_zero χ hz
