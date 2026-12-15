import LeanLab.Halupczok2012.Feed1122LargeModuliS136Char
import Mathlib.NumberTheory.Chebyshev

/-!
The one modulus Chebyshev step of the PPS1984 page 531 argument, in the form its parent
`dyadic_block_prim` uses it.

`DecompF8519.lean` splits `dyadic_block_prim` into steps and carries this step as
`LEAF_primBound_le_const_mul_x`. That cut of the step leaves out the hypothesis
`y ≤ x` that the parent carries, and without it the step is not true: at `x = 1/2`,
`y = 441/2`, `z` constantly `1/2`, `h` constantly `441/2` and `q = 1` the left side is
`psi 221 - 441/2`, about `9.0023`, while the right side is about `8.5794`. So the way
to settle that step is to put the parent's hypothesis back, which is what this file
does, in a new declaration rather than by editing the existing one.

The argument is `primBound_le_two_psi_add_abs_h`, then `vonMangoldt_Ioc_eq_psi`, then
`Chebyshev.psi_le_const_mul_self` at `z + h`, at `z`, and on the linear term, which
gives the constant `3 (log 4 + 4) + 1` exactly, with no slack.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8519OneModulus

open Finset
open LeanLab.Halupczok2012.Feed1122LargeModuliS136Char

/-- PPS1984 page 531 display 4 second and third lines, one modulus, with the hypothesis
`y ≤ x` that the parent `dyadic_block_prim` carries. For `q` in the dyadic block, with
`x/2 < z q ≤ x` and `0 < h q ≤ y ≤ x`, the primitive character bound is at most
`(3 (log 4 + 4) + 1) x`. -/
theorem primBound_le_const_mul_x_of_y_le_x (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h z : ℕ → ℝ) (hh : ∀ q, 0 < h q ∧ h q ≤ y) (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) (q : ℕ)
    (hq : q ∈ (Icc 1 ⌊y * x ^ (-(1 / 2 : ℝ))⌋₊)) :
    primBound (z q) (h q) q ≤ (3 * (Real.log 4 + 4) + 1) * x := by
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  obtain ⟨hz1, hz2⟩ := hz q
  obtain ⟨hh1, hh2⟩ := hh q
  have hzpos : 0 < z q := by linarith
  have hzhpos : 0 ≤ z q + h q := by linarith
  have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have h4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  have hpb : primBound (z q) (h q) q ≤
      Chebyshev.psi (z q + h q) + Chebyshev.psi (z q) + |h q| := by
    rw [← vonMangoldt_Ioc_eq_psi (z q + h q), ← vonMangoldt_Ioc_eq_psi (z q)]
    exact primBound_le_two_psi_add_abs_h (z q) (h q) q hq1
  have hzh : z q + h q ≤ 2 * x := by linarith
  have h2 : Chebyshev.psi (z q + h q) ≤ (Real.log 4 + 4) * (2 * x) := by
    have hb := Chebyshev.psi_le_const_mul_self hzhpos
    nlinarith [hb, hC, hzh]
  have h3 : Chebyshev.psi (z q) ≤ (Real.log 4 + 4) * x := by
    have hb := Chebyshev.psi_le_const_mul_self (le_of_lt hzpos)
    nlinarith [hb, hC, hz2]
  have h4 : |h q| ≤ x := by
    rw [abs_of_pos hh1]
    linarith
  have hkey : (Real.log 4 + 4) * (2 * x) + (Real.log 4 + 4) * x + x
      = (3 * (Real.log 4 + 4) + 1) * x := by ring
  linarith [hpb, h2, h3, h4, hkey]

/-- The same bound with no reference to the cosmetic quantity `y x^(-1/2)` beyond
membership of `q`, recorded so the block index and the range hypothesis are both
explicit: the estimate holds uniformly over the block. -/
theorem primBound_le_const_mul_x_all (x y : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (h z : ℕ → ℝ) (hh : ∀ q, 0 < h q ∧ h q ≤ y) (hz : ∀ q, x / 2 < z q ∧ z q ≤ x) :
    ∀ q ∈ (Icc 1 ⌊y * x ^ (-(1 / 2 : ℝ))⌋₊), primBound (z q) (h q) q ≤
      (3 * (Real.log 4 + 4) + 1) * x :=
  fun q hq => primBound_le_const_mul_x_of_y_le_x x y hx hy hyx h z hh hz q hq

end LeanLab.Halupczok2012.DecompF8519OneModulus

#print axioms LeanLab.Halupczok2012.DecompF8519OneModulus.primBound_le_const_mul_x_of_y_le_x
#print axioms LeanLab.Halupczok2012.DecompF8519OneModulus.primBound_le_const_mul_x_all
