import Init.Grind
import Lean.Elab.Tactic.Grind

/-!
Exponent comparisons for Jutila 1977, On Linnik's constant, pages 48 to 53.
Endpoint comparisons for Huxley and Jutila 1977, pages 298 to 311.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Lean.Grind.OrderedRing
open Std

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- Page 50 display 2.8 with the page 52 parameters. With the conductor scale at most D,
the exponent on the left exceeds the one on the right by at least three quarters of ε. -/
theorem jutila_condition28_exponent_task850 (ε α : R) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100)
    (hα : 1 - ε ≤ α) :
    (1 + 9 * ε) * (1 + ε) + 3 * ε / 4 ≤ (1 + 12 * ε) * α := by
  have hX : 0 ≤ 1 + 12 * ε := by grind
  have hEdge := mul_le_mul_of_nonneg_left hα hX
  have hSquare := mul_le_mul_of_nonneg_left hsmall (by grind : 0 ≤ ε)
  grind

example : (0 : Rat) < 1 / 100 ∧ (1 / 100 : Rat) ≤ 1 / 100 ∧
    1 - (1 / 100 : Rat) ≤ 99 / 100 := by
  grind

/-- Pages 48, 50 and 52. Shift to the line where the argument of the L function has real part ε.
The conductor exponent is one half if the tolerance in the page 48 bound is ε/2.
The sieve factors contribute the exponents of R and z₂. With the factor from X, the total
exponent is at most −3ε/4. -/
theorem jutila_shifted_mellin_exponent_task850 (ε β : R) (hε : 0 < ε)
    (hsmall : ε ≤ 1 / 100) (hβ : 1 - ε ≤ β) :
    (1 + 12 * ε) * (ε - β) + (1 / 2 + 8 * ε) + ε + 1 / 2 ≤ -(3 * ε / 4) := by
  have hShift : ε - β ≤ 2 * ε - 1 := by grind
  have hX := mul_le_mul_of_nonneg_left hShift (by grind : 0 ≤ 1 + 12 * ε)
  have hSquare := mul_le_mul_of_nonneg_left hsmall (by grind : 0 ≤ ε)
  grind

/-- Page 50 display 2.11 with a periodic character sum estimate in place of convexity.
The periodic bound contributes one power of D. The resulting total exponent is positive
throughout the parameter range. -/
theorem jutila_periodic_mellin_exponent_task850 (ε β : R) (hε : 0 < ε)
    (hsmall : ε ≤ 1 / 100) (hβ : β ≤ 1) :
    12 / 25 ≤ (1 + 12 * ε) * (ε - β) + (1 / 2 + 8 * ε) + ε + 1 := by
  have hShift : ε - 1 ≤ ε - β := by grind
  have hX := mul_le_mul_of_nonneg_left hShift (by grind : 0 ≤ 1 + 12 * ε)
  have hSquare := mul_nonneg (by grind : 0 ≤ ε) (by grind : 0 ≤ ε)
  grind

/-- Page 53 with the page 52 parameters. The power of D in the contour error
has a saving of at least 3ε/2 before accounting for logarithmic factors. -/
theorem jutila_bilinear_error_exponent_task850 (ε α : R) (hε : 0 < ε)
    (hsmall : ε ≤ 1 / 100) (hα : 1 - ε ≤ α) :
    (1 + 12 * ε) * (2 - 2 * α) + 1 / 2 - (1 / 2 + 7 * ε) * (1 - ε) ^ 2 + 2 * ε
      ≤ -(3 * ε / 2) := by
  have hShift : 2 - 2 * α ≤ 2 * ε := by grind
  have hX := mul_le_mul_of_nonneg_left hShift (by grind : 0 ≤ 1 + 12 * ε)
  have hε0 : 0 ≤ ε := by grind
  have hSquare := mul_le_mul_of_nonneg_left hsmall hε0
  have hCube := mul_nonneg (mul_nonneg hε0 hε0) hε0
  grind

/-- Huxley and Jutila 1977 page 298 display 1.3 at alpha equal to four fifths.
For the small height range, an epsilon tenth on both the height and the input exponent
leaves a margin of at least epsilon twentieth in the target logarithmic exponent. -/
theorem jutila_endpoint_small_height_exponent_task850 (ε logD logT : R)
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 5) (hD : 0 ≤ logD)
    (hT : logT ≤ (ε / 10) * logD) :
    (2 / 5 + ε / 10) * (logD + logT) + (ε / 20) * logD ≤ ((2 + ε) / 5) * logD := by
  have hHeight : logD + logT ≤ (1 + ε / 10) * logD := by grind
  have hScaledHeight := mul_le_mul_of_nonneg_left hHeight (by grind : 0 ≤ 2 / 5 + ε / 10)
  have hSquare := mul_le_mul_of_nonneg_left hsmall (by grind : 0 ≤ ε)
  have hExponent : (2 / 5 + ε / 10) * (1 + ε / 10) + ε / 20 ≤ (2 + ε) / 5 := by grind
  have hScaledExponent := mul_le_mul_of_nonneg_right hExponent hD
  grind

/-- Huxley and Jutila 1977 page 310 displays 5.5 and 5.6 with the first column of the
page 311 table. The parameters are a = 2, b = 2, c = 1 and d = 3.
The condition in display 5.5 has room to spare, and all four terms in display 5.6
satisfy the endpoint exponent with an explicit loss for the detector threshold. -/
theorem huxley_jutila_endpoint_long_blocks_task850 (η α logN logD : R)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2000) (hα : 4 / 5 - η ≤ α)
    (hN : 0 ≤ logN) (hD : 0 ≤ logD)
    (hLower : logD ≤ 3 * logN) (hUpper : 2 * logN ≤ (1 + 2 * η) * logD) :
    (1 + 3 / 250) * logD ≤ (4 * α - 3) * (46 / 3) * logN ∧
      4 * (1 - α) * logN ≤ (2 / 5 + 6 * η) * logD ∧
      8 * (1 - 2 * α) * logN + 2 * logD ≤ (2 / 5 + 6 * η) * logD ∧
      (14 - 18 * α) * logN + logD / 2 ≤ (2 / 5 + 6 * η) * logD ∧
      6 * (13 - 18 * α) * logN + 3 * logD ≤ (2 / 5 + 6 * η) * logD := by
  have hThird : logD / 3 ≤ logN := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hSlope : (759 / 250 : R) ≤ (4 * α - 3) * (46 / 3) := by grind
    have hAtN := mul_le_mul_of_nonneg_right hSlope hN
    have hAtD := mul_le_mul_of_nonneg_left hLower (by grind : (0 : R) ≤ 1 + 3 / 250)
    grind
  · have hAtN := mul_le_mul_of_nonneg_right
      (by grind : 4 * (1 - α) ≤ 4 / 5 + 4 * η) hN
    have hAtD := mul_le_mul_of_nonneg_left hUpper (by grind : 0 ≤ 2 / 5 + 2 * η)
    have hSquare := mul_le_mul_of_nonneg_left hη hη0
    have hSlope : (2 / 5 + 2 * η) * (1 + 2 * η) ≤ 2 / 5 + 6 * η := by grind
    have hTransfer := mul_le_mul_of_nonneg_right hSlope hD
    grind
  · have hAtN := mul_le_mul_of_nonneg_right
      (by grind : 8 * (1 - 2 * α) ≤ -(24 / 5) + 16 * η) hN
    have hAtD := mul_le_mul_of_nonpos_left hThird (by grind : -(24 / 5) + 16 * η ≤ 0)
    have hSlope := mul_le_mul_of_nonneg_right
      (by grind : (2 / 5 + 16 * η / 3 : R) ≤ 2 / 5 + 6 * η) hD
    grind
  · have hAtN := mul_le_mul_of_nonneg_right
      (by grind : 14 - 18 * α ≤ -(2 / 5) + 18 * η) hN
    have hAtD := mul_le_mul_of_nonpos_left hThird (by grind : -(2 / 5) + 18 * η ≤ 0)
    have hSlope := mul_le_mul_of_nonneg_right
      (by grind : (11 / 30 + 6 * η : R) ≤ 2 / 5 + 6 * η) hD
    grind
  · have hAtN := mul_le_mul_of_nonneg_right
      (by grind : 6 * (13 - 18 * α) ≤ -(42 / 5) + 108 * η) hN
    have hAtD := mul_le_mul_of_nonpos_left hThird (by grind : -(42 / 5) + 108 * η ≤ 0)
    have hSlope := mul_le_mul_of_nonneg_right
      (by grind : (1 / 5 + 36 * η : R) ≤ 2 / 5 + 6 * η) hD
    grind

/-- Huxley and Jutila page 311. The threshold for a = 3 in display 5.16 and the
threshold for a at least four in display 5.12 both lie below the detector threshold
used for the endpoint, with delta fixed at one hundredth. -/
theorem huxley_jutila_endpoint_short_blocks_task850 (η α a : R)
    (hη : η ≤ 1 / 2000) (hα : 4 / 5 - η ≤ α) (ha : 4 ≤ a) :
    11 / 14 + 1 / 100 ≤ α ∧ (3 * a - 1) / (4 * a - 2) + 1 / 100 ≤ α := by
  have hCross : 3 * a - 1 ≤ (11 / 14) * (4 * a - 2) := by grind
  have hInv := Lean.Grind.Field.IsOrdered.inv_nonneg_iff.mpr (by grind : 0 ≤ 4 * a - 2)
  have hRatio : (3 * a - 1) / (4 * a - 2) ≤ 11 / 14 := by
    have hScaled := mul_le_mul_of_nonneg_right hCross hInv
    have hCancel : (4 * a - 2) * (4 * a - 2)⁻¹ = 1 :=
      Lean.Grind.Field.mul_inv_cancel (by grind)
    grind
  grind

/-- Huxley and Jutila page 310 display 5.6 has a common factor with base DN.
Its logarithmic contribution and the detector threshold loss fit in the target power
of Jutila page 46 display 1.8, with room for the counting step. -/
theorem huxley_jutila_endpoint_absorb_losses_task850 (ε η κ logN logD : R)
    (hε : 0 < ε) (hη : η ≤ ε / 100) (hκ0 : 0 ≤ κ) (hκ : κ ≤ η)
    (hD : 0 ≤ logD) (hN : logN ≤ logD) :
    (2 / 5 + 6 * η) * logD + κ * (logD + logN) + (ε / 10) * logD
      ≤ ((2 + ε) / 5) * logD := by
  have hCommon := mul_le_mul_of_nonneg_left (by grind : logD + logN ≤ 2 * logD) hκ0
  have hExponent := mul_le_mul_of_nonneg_right
    (by grind : (2 / 5 + 6 * η) + 2 * κ + ε / 10 ≤ (2 + ε) / 5) hD
  grind

/-- Jutila page 50 display 2.11 and the page 52 parameters. At heights at most D to
the power ε, the periodic character sum bound contributes a conductor exponent of
one half plus ε/2. The resulting majorant saves at least ε/4. -/
theorem jutila_periodic_small_height_exponent_task850 (ε β : R) (hε : 0 < ε)
    (hsmall : ε ≤ 1 / 100) (hβ : 1 - ε ≤ β) :
    (1 + 12 * ε) * (ε - β) + (1 / 2 + 8 * ε) + ε + (1 / 2 + ε / 2)
      ≤ -(ε / 4) := by
  have hShift := jutila_shifted_mellin_exponent_task850 ε β hε hsmall hβ
  grind

end LeanLab.LPZ2007
