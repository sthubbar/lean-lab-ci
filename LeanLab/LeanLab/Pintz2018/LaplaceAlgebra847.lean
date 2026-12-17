import Lean

/-!
# Polynomial and rational calculations for the Pintz Laplace kernel

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.LaplaceAlgebra847

open Lean.Grind in
/-- The value of the closed formula at minus one, as used in display 4.25. -/
theorem closed_form_at_neg_one {R : Type} [Field R] [IsCharP R 0] (e : R) :
    16 / (15 * (-1 : R)) - 8 / (3 * (-1 : R) ^ 3) + 4 / (-1 : R) ^ 4 - 4 / (-1 : R) ^ 6
      + 4 * e * ((-1 : R) + 1) ^ 2 / (-1 : R) ^ 6 = 8 / 5 := by
  grind

open Lean.Grind in
/-- Evaluating the scaled convolution primitive gives the polynomial in display 4.18. -/
theorem convolution_endpoint_polynomial {R : Type} [CommRing R] (u : R) :
    let primitive := fun v : R =>
      30 * (1 - u ^ 2) * v + 30 * u * v ^ 2 + 10 * (u ^ 2 - 2) * v ^ 3
        - 15 * u * v ^ 4 + 6 * v ^ 5
    primitive 1 - primitive (u - 1) = (2 - u) ^ 3 * (4 + 6 * u + u ^ 2) := by
  dsimp
  grind

open Lean.Grind in
/-- Combining the four monomial integrals of display 4.18 gives a single rational expression. -/
theorem kernel_moment_closed_form {R : Type} [Field R] [LE R] [LT R]
    [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]
    (k power : R) (hk : 0 ≤ k) :
    (64 * power / 30) * (1 / (k + 1) - 5 / (k + 3) + 5 / (k + 4) - 1 / (k + 6)) =
      64 * power / ((k + 1) * (k + 3) * (k + 4) * (k + 6)) := by
  have hclear (a b c d : R) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      (1 / a - 5 / b + 5 / c - 1 / d) * (a * b * c * d) =
        b * c * d - 5 * a * c * d + 5 * a * b * d - a * b * c := by
    simp only [Field.div_eq_mul_inv]
    have ia := Field.mul_inv_cancel ha
    have ib := Field.mul_inv_cancel hb
    have ic := Field.mul_inv_cancel hc
    have id := Field.mul_inv_cancel hd
    grind
  let q := (k + 1) * (k + 3) * (k + 4) * (k + 6)
  let s := 1 / (k + 1) - 5 / (k + 3) + 5 / (k + 4) - 1 / (k + 6)
  have hq : 0 < q := by
    apply OrderedRing.mul_pos
    · apply OrderedRing.mul_pos
      · exact OrderedRing.mul_pos (by grind) (by grind)
      · grind
    · grind
  have hs : s * q = 30 := by
    rw [show s * q = (k + 3) * (k + 4) * (k + 6) - 5 * (k + 1) * (k + 4) * (k + 6) +
        5 * (k + 1) * (k + 3) * (k + 6) - (k + 1) * (k + 3) * (k + 4) from
      hclear (k + 1) (k + 3) (k + 4) (k + 6) (by grind) (by grind) (by grind) (by grind)]
    grind
  have hsq : s = 30 / q := by
    rw [← hs, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.mul_inv_cancel (by grind),
      Semiring.mul_one]
  change (64 * power / 30) * s = 64 * power / q
  rw [hsq]
  grind

end LeanLab.Pintz2018.LaplaceAlgebra847
