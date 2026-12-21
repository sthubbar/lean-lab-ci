import Lean

/-!
Jutila 1977 page 50 display 2.8 and page 52 above display 3.2.
The scale parameters leave a positive margin in the Mellin condition.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- If L is the log of D and log q is at most L, the square of epsilon
times L dominates log q once epsilon squared times L reaches one. -/
theorem jutila_mellin_log_margin851 {ε L qLog : Rat}
    (hL : 0 ≤ L) (hq : qLog ≤ L) (hlarge : 1 ≤ ε ^ 2 * L) :
    qLog ≤ (ε * L) ^ 2 := by
  have hprod := Rat.mul_le_mul_of_nonneg_right hlarge hL
  grind

/-- On the alternative Mellin line with real part epsilon over four for
the L-function, the Gamma argument stays between its poles at -1 and 0.
Jutila's convexity exponent and R z₂ leave a saving of epsilon over two. -/
theorem jutila_mellin_shifted_margin851 {ε β : Rat}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 100) (hβ : 1 - ε ≤ β) (hβhi : β ≤ 1) :
    -1 + ε / 4 ≤ ε / 4 - β ∧ ε / 4 - β ≤ -1 / 2 ∧
      (1 - ε / 4) / 2 + ε + (1 / 2 + 9 * ε) + ε / 2 ≤
        (1 + 12 * ε) * (β - ε / 4) := by
  have hε₀ : 0 ≤ ε := by grind
  have hquad := Rat.mul_le_mul_of_nonneg_right hεmax hε₀
  have hscale : 0 ≤ 1 + 12 * ε := by grind
  have hshift : 1 - ε - ε / 4 ≤ β - ε / 4 := by grind
  have hprod := Rat.mul_le_mul_of_nonneg_left hshift hscale
  grind

end LeanLab.LPZ2007
