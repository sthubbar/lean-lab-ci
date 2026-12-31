import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_support_exponent_gap_t13516

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the proof. The exponent seven twelfths plus epsilon over two is strictly positive when epsilon is strictly positive. -/
theorem leaf_windowY_exp_pos (ε : ℝ) (hε : 0 < ε) :
    0 < (7 / 12 : ℝ) + ε / 2 := by
  linarith

/-- LEAF. Step 2 of the proof. Unfolding the window definition identifies the window value as the power of X with exponent seven twelfths plus epsilon over two. -/
theorem leaf_windowY_eq_rpow (X ε : ℝ) :
    windowY X ε = X ^ ((7 / 12 : ℝ) + ε / 2) := by
  rfl

/-- LEAF. Step 3 of the proof. A strictly positive real base raised to a strictly positive real exponent is strictly positive. -/
theorem leaf_rpow_pos_of_pos_exp (X p : ℝ) (hX : 0 < X) (hp : 0 < p) :
    0 < X ^ p := by
  exact Real.rpow_pos_of_pos hX p

/-- LEAF. Step 4 of the proof. The filter at infinity eventually consists of strictly positive real numbers. -/
theorem leaf_eventually_pos_base :
    ∀ᶠ X : ℝ in atTop, 0 < X := by
  exact eventually_gt_atTop (0 : ℝ)

/-- Assembly theorem: eventual positivity of the window, obtained from the
four leaves above with no sorry. -/
theorem leaf_eventually_windowY_pos_split (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, 0 < windowY X ε := by
  have hp : 0 < (7 / 12 : ℝ) + ε / 2 := leaf_windowY_exp_pos ε hε
  filter_upwards [leaf_eventually_pos_base] with X hX
  rw [leaf_windowY_eq_rpow X ε]
  exact leaf_rpow_pos_of_pos_exp X ((7 / 12 : ℝ) + ε / 2) hX hp

end

end LeanLab.KumchevLiu2007.BlockSplit628
