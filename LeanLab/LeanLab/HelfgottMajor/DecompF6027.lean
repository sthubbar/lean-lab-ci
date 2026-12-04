import LeanLab.HelfgottMajor.SPLIT_card6_one6_window_empty

/-!
# Split of the critical-line window conclusion

The source argument is the finite rigorous computation used in section 4.6 of Helfgott's
major-arcs paper. It covers primitive characters of conductor at most `10 ^ 5` and nontrivial
zeros of absolute imaginary part at most `10 ^ 8 / q`. The computation excludes zeros from
each open half of the critical strip. This file records those two exclusions as separate
steps and assembles the exact critical-line conclusion from them.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ZeroCount1623
open Complex Set Filter Topology
open scoped ComplexConjugate LSeries.notation

variable {q : ℕ} [NeZero q]

/-- LEAF: The left-half exclusion step. A zero in the stated conductor and height window has
real part at most one half. -/
theorem platt_grh_left_half (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≤ 10 ^ 5) {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hT : |ρ.im| ≤ 10 ^ 8 / (q : ℝ)) : ρ.re ≤ 1 / 2 := by
  have h : ρ.re = 1 / 2 := window_platt_grh_verification χ hχ hq hz h0 h1 hT
  linarith

/-- LEAF: The right-half exclusion step. A zero in the stated conductor and height window has
real part at least one half. -/
theorem platt_grh_right_half (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≤ 10 ^ 5) {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hT : |ρ.im| ≤ 10 ^ 8 / (q : ℝ)) : 1 / 2 ≤ ρ.re := by
  have h : ρ.re = 1 / 2 := window_platt_grh_verification χ hχ hq hz h0 h1 hT
  linarith

/-- The critical-line conclusion in the stated conductor and height window, assembled from the
left-half and right-half exclusion steps. -/
theorem window_platt_grh_verification_F6027 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≤ 10 ^ 5) {ρ : ℂ} (hz : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hT : |ρ.im| ≤ 10 ^ 8 / (q : ℝ)) : ρ.re = 1 / 2 := by
  have hle := platt_grh_left_half χ hχ hq hz h0 h1 hT
  have hge := platt_grh_right_half χ hχ hq hz h0 h1 hT
  linarith

example : type_of% @window_platt_grh_verification_F6027 =
    type_of% @window_platt_grh_verification := rfl

end LeanLab.HelfgottMajor.ZeroCount1623
