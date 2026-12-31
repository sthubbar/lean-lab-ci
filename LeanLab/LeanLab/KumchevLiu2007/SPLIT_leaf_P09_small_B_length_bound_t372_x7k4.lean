import LeanLab.KumchevLiu2007.SPLIT_leaf_P09_factor_fourth_small_B_t372

/-!
Split of the sealed OPEN leaf `leaf_P09_small_B_length_bound_t372_x7k4` of
KumchevLiu2007. The elementary comparison of the band length with the squared
support cutoff is cut into the identity for the enlarged cutoff, the identity
for the square of the middle quantity, the eventual domination of twice the
cutoff exponent by the remaining eighth power of `Y`, and the squared floor
bound for the support cutoff.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. First step of the proof of `leaf_P09_small_B_length_bound_t372_x7k4`:
the enlarged cutoff is eventually `T' = Y ^ (3 / 8 : ℝ) * P ^ 4`. This is the
identity that turns `highCutoff Y P * P ^ 2` into the `3 / 8` power of `Y`,
from the definition of `highCutoff` and the power laws for `Y > 0`. -/
theorem leaf_P09_small_B_cutoff_eq_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      T' = Y ^ (3 / 8 : ℝ) * P ^ 4 := by
  sorry

/-- LEAF. Second step of the proof of `leaf_P09_small_B_length_bound_t372_x7k4`:
the square of the middle quantity is eventually `M ^ 2 = Y ^ (1 / 2 : ℝ) * P ^ 4`.
This is the identity that matches the cutoff against the squared support
cutoff, from `M = Y ^ (1 / 4 : ℝ) * P ^ 2` and the power law for `Y ≥ 0`. -/
theorem leaf_P09_small_B_sq_cutoff_eq_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      M ^ 2 = Y ^ (1 / 2 : ℝ) * P ^ 4 := by
  sorry

/-- LEAF. Third step of the proof of `leaf_P09_small_B_length_bound_t372_x7k4`:
eventually `2 * Y ^ (3 / 8 : ℝ) ≤ Y ^ (1 / 2 : ℝ)`, that is, once `Y ^ (1 / 8 : ℝ)`
absorbs the factor two. This is the comparison that gives `2 * T' ≤ M ^ 2`
after the first two identities, and it is the only step that needs `X` large. -/
theorem leaf_P09_small_B_cutoff_dominated_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      2 * Y ^ (3 / 8 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
  sorry

/-- LEAF. Fourth step of the proof of `leaf_P09_small_B_length_bound_t372_x7k4`:
the squared floor of the middle quantity is eventually at most its square,
`(⌊M⌋₊ : ℝ) ^ 2 ≤ M ^ 2`. This is the support cutoff half of the band length
comparison, from `⌊M⌋₊ ≤ M` and monotonicity of squaring on nonnegative reals. -/
theorem leaf_P09_small_B_floor_sq_le_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊M⌋₊
      (N : ℝ) ^ 2 ≤ M ^ 2 := by
  sorry

/-- Assembly of `leaf_P09_small_B_length_bound_t372_x7k4` from the four leaves.
The enlarged cutoff is rewritten by the cutoff identity, bounded by the
dominated exponent estimate times `P ^ 4`, identified with `M ^ 2` by the
squared identity, and the squared floor is added on the right. -/
theorem leaf_P09_small_B_length_bound_t372_x7k4_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let M := Y ^ (1 / 4 : ℝ) * P ^ 2
      let N := ⌊M⌋₊
      2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
  filter_upwards [leaf_P09_small_B_cutoff_eq_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_sq_cutoff_eq_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_cutoff_dominated_t372_x7k4 B ε hB hB' hε,
    leaf_P09_small_B_floor_sq_le_t372_x7k4 B ε hB hB' hε]
    with X hT hM hdom hN2
  intro Y P T' M N
  have hTeq : T' = Y ^ (3 / 8 : ℝ) * P ^ 4 := hT
  have hMeq : M ^ 2 = Y ^ (1 / 2 : ℝ) * P ^ 4 := hM
  have hdom' : 2 * Y ^ (3 / 8 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := hdom
  have hN2' : (N : ℝ) ^ 2 ≤ M ^ 2 := hN2
  have hP4 : 0 ≤ P ^ 4 := by positivity
  have hT2 : 2 * T' ≤ M ^ 2 := by
    have e1 : 2 * T' = (2 * Y ^ (3 / 8 : ℝ)) * P ^ 4 := by rw [hTeq]; ring
    rw [e1, hMeq]
    exact mul_le_mul_of_nonneg_right hdom' hP4
  linarith [hT2, hN2']

end

end LeanLab.KumchevLiu2007.BlockSplit628
