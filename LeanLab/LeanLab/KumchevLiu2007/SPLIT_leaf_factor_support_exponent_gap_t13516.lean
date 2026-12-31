import LeanLab.KumchevLiu2007.DecompF13516

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the proof. The two window definitions agree for every real X and positive epsilon: the Task506b window equals the BlockSplit window. -/
theorem leaf_windowY_eq_TaskY (X ε : ℝ) :
    Task506b.Y X ε = windowY X ε := by
  rfl

/-- LEAF. Step 2 of the proof. Unfolding the lower cutoff, Task506b.z0 is the fourth root of the Task506b window times the inverse square of the logarithmic scale. -/
theorem leaf_z0_eq_taskY (X B ε : ℝ) :
    Task506b.z0 X B ε =
      Task506b.Y X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  rfl

/-- LEAF. Step 3 of the proof. For a strictly positive window Y and any real P, the quotient of sqrt Y by the cutoff Y to the one fourth times P to the minus two equals Y to the one fourth times P squared. -/
theorem leaf_sqrt_div_pow_identity (Y P : ℝ) (hY : 0 < Y) :
    Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) =
      Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  have hquarter : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hY _
  have hsqrt : Real.sqrt Y = (Y ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hY.le (1 / 4 : ℝ) 2]
    norm_num
  by_cases hP : P = 0
  · subst P
    simp [hsqrt, zpow_neg]
  · have hP2pos : 0 < P ^ 2 := sq_pos_of_ne_zero hP
    have hPneg : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by
      rw [zpow_neg]
      norm_num
    rw [hsqrt, hPneg]
    field_simp [hquarter.ne', hP2pos.ne']

/-- LEAF. Step 4 of the proof. The window is eventually strictly positive once epsilon is positive, because its exponent seven twelfths plus epsilon over two is positive. -/
theorem leaf_eventually_windowY_pos (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < windowY X ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
  exact Real.rpow_pos_of_pos hX _

/-- Assembly theorem: the factor support exponent gap bound, obtained from the
four leaves above with no sorry. -/
theorem leaf_factor_support_exponent_gap_t13516_split (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let z0 := Task506b.z0 X B ε
      Real.sqrt Y / z0 ≤ Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  filter_upwards [leaf_eventually_windowY_pos ε hε] with X hY
  dsimp only
  rw [leaf_z0_eq_taskY X B ε, leaf_windowY_eq_TaskY X ε]
  exact le_of_eq (leaf_sqrt_div_pow_identity (windowY X ε) (Real.log X ^ B) hY)

end

end LeanLab.KumchevLiu2007.BlockSplit628
