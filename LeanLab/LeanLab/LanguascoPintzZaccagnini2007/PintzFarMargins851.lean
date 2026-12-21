import Lean

/-!
Pintz 2018 page 24 display 8.11 and page 25 display 8.12.
The exponent comparisons at the arc exponent 41/100.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- In the Heath-Brown range the height exponent is nonpositive and the
remaining scale exponent at arc exponent at most 41/100 saves h/6. -/
theorem pintz_far_heath_brown_margin851 {θ h ε : Rat}
    (hθ : θ ≤ 41 / 100) (hε : 0 ≤ ε) (hεmax : ε ≤ 1 / 100)
    (hh : 0 ≤ h) (hsmall : h ≤ 3 / 8 - ε) :
    (6 / 5) * (20 / 9 + ε) * h - 1 ≤ 0 ∧
      2 * (θ * (20 / 9 + ε) - 1) * h ≤ -h / 6 := by
  have hcap : h ≤ 3 / 8 := by grind
  have hcross := Rat.mul_le_mul_of_nonneg_left hcap hε
  have hcoefficient : 0 ≤ (20 / 9 : Rat) + ε := by grind
  have hθproduct := Rat.mul_le_mul_of_nonneg_right hθ hcoefficient
  have hmargin : 2 * (θ * (20 / 9 + ε) - 1) ≤ -1 / 6 := by grind
  constructor
  · grind
  · have hres := Rat.mul_le_mul_of_nonneg_right hmargin hh
    grind

/-- In the Montgomery range the height exponent is nonpositive and the
remaining scale exponent saves h/6. The second inequality clears 1 + h. -/
theorem pintz_far_montgomery_margin851 {θ h ε : Rat}
    (hθ : θ ≤ 41 / 100) (hε : ε ≤ 1 / 100)
    (hlo : 3 / 8 - ε ≤ h) (hhi : h ≤ 1 / 2) :
    3 * h ≤ 1 + h ∧ 6 * θ * h ≤ (2 * h - h / 6) * (1 + h) := by
  have hh : 0 ≤ h := by grind
  have hmargin : 6 * θ ≤ (11 / 6 : Rat) * (1 + h) := by grind
  have hres := Rat.mul_le_mul_of_nonneg_right hmargin hh
  constructor <;> grind

end LeanLab.LPZ2007
