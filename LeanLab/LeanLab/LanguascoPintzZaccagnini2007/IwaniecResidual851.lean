import Lean

/-!
Iwaniec 1974 pages 102 and 103, the end of Lemma 8 and display 17.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- If the power of N in the refined bound is at least one, the refined
bound exceeds the target. The inequality clears the positive denominators
3 l and σ. Here c is the conductor and x is that power of N. -/
theorem iwaniec_refined_comparison_obstruction851 {l c x σ : Rat}
    (hl : 1 ≤ l) (hc : 1 ≤ c) (hx : 1 ≤ x) (hσ : 0 < σ) :
    2 * σ < (3 * l) * (c * x) * (2 * σ + 1) := by
  have hc₀ : 0 ≤ c := by grind
  have hl₀ : 0 ≤ 3 * l := by grind
  have hprod := Rat.mul_le_mul_of_nonneg_left hx hc₀
  have hcx : 1 ≤ c * x := by grind
  have hres := Rat.mul_le_mul_of_nonneg_left hcx hl₀
  have hscale : 1 ≤ 3 * l * (c * x) := by grind
  have hlast := Rat.mul_le_mul_of_nonneg_right hscale (show 0 ≤ 2 * σ + 1 by grind)
  grind

end LeanLab.LPZ2007
