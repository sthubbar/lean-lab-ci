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
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  intro Y P T'
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Y := by
    show 0 < X ^ (7 / 12 + ε / 2)
    exact Real.rpow_pos_of_pos hXpos _
  have hY18 : (0 : ℝ) < Y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hYpos _
  have hSplit : Y ^ (1 / 2 : ℝ) = Y ^ (1 / 8 : ℝ) * Y ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    congr 1
    norm_num
  have hsqrt : Real.sqrt Y = Y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow Y
  show Real.sqrt Y * P ^ 2 / Y ^ (1 / 8 : ℝ) * P ^ 2 = Y ^ (3 / 8 : ℝ) * P ^ 4
  rw [hsqrt, hSplit]
  field_simp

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
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  intro Y P M
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Y := by
    show 0 < X ^ (7 / 12 + ε / 2)
    exact Real.rpow_pos_of_pos hXpos _
  show (Y ^ (1 / 4 : ℝ) * P ^ 2) ^ 2 = Y ^ (1 / 2 : ℝ) * P ^ 4
  rw [mul_pow]
  have h14 : (1 : ℝ) / 4 + 1 / 4 = 1 / 2 := by norm_num
  have hY4 : (Y ^ (1 / 4 : ℝ)) ^ 2 = Y ^ (1 / 2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hYpos, h14]
  rw [hY4]
  ring

/-- LEAF. Third step of the proof of `leaf_P09_small_B_length_bound_t372_x7k4`:
eventually `2 * Y ^ (3 / 8 : ℝ) ≤ Y ^ (1 / 2 : ℝ)`, that is, once `Y ^ (1 / 8 : ℝ)`
absorbs the factor two. This is the comparison that gives `2 * T' ≤ M ^ 2`
after the first two identities, and it is the only step that needs `X` large. -/
theorem leaf_P09_small_B_cutoff_dominated_t372_x7k4 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      2 * Y ^ (3 / 8 : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
  have ha : (0 : ℝ) < 7 / 12 + ε / 2 := by linarith
  have hwin : Tendsto (fun X : ℝ => windowY X ε) atTop atTop :=
    tendsto_rpow_atTop ha
  have h8 : Tendsto (fun X : ℝ => (windowY X ε) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (y := (1 / 8 : ℝ)) (by norm_num)).comp hwin
  have hge : ∀ᶠ X in atTop, (2 : ℝ) ≤ (windowY X ε) ^ (1 / 8 : ℝ) :=
    h8.eventually (eventually_ge_atTop 2)
  filter_upwards [hge, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  intro Y
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hYpos : 0 < Y := by
    show 0 < X ^ (7 / 12 + ε / 2)
    exact Real.rpow_pos_of_pos hXpos _
  have h38 : 0 ≤ Y ^ (3 / 8 : ℝ) := (Real.rpow_pos_of_pos hYpos _).le
  have hSplit : Y ^ (1 / 2 : ℝ) = Y ^ (1 / 8 : ℝ) * Y ^ (3 / 8 : ℝ) := by
    rw [← Real.rpow_add hYpos]
    congr 1
    norm_num
  rw [hSplit]
  exact mul_le_mul_of_nonneg_right hX h38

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
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  intro Y P M N
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hYpos : 0 < Y := by
    show 0 < X ^ (7 / 12 + ε / 2)
    exact Real.rpow_pos_of_pos hXpos _
  have hM0 : 0 ≤ M := by
    show 0 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2
    exact mul_nonneg (Real.rpow_nonneg hYpos.le _) (sq_nonneg _)
  have hfloor : (N : ℝ) ≤ M := by
    show (⌊M⌋₊ : ℝ) ≤ M
    exact Nat.floor_le hM0
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  show (N : ℝ) ^ 2 ≤ M ^ 2
  exact pow_le_pow_left₀ hN0 hfloor 2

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
