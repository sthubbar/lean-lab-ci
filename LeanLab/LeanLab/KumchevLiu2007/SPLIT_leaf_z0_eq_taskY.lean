import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_support_exponent_gap_t13516

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1 of the proof. Unfolding the lower cutoff Task506b.z0 writes it as the fourth root of the Task506b window times the inverse square of the logarithmic scale. -/
theorem leaf_z0_eq_mul_inv_sq (X B ε : ℝ) :
    Task506b.z0 X B ε =
      Task506b.Y X ε ^ (1 / 4 : ℝ) * ((Real.log X ^ B) ^ (2 : ℤ))⁻¹ := by
  unfold Task506b.z0
  rw [zpow_neg]

/-- LEAF. Step 2 of the proof. An inverse square over the reals is the negative second integer power of the same base, including at zero and negative bases. -/
theorem leaf_inv_sq_eq_zpow_neg_two (a : ℝ) :
    (a ^ (2 : ℤ))⁻¹ = a ^ (-2 : ℤ) := by
  rw [zpow_neg]

/-- Assembly theorem: the Task506b cutoff identity, obtained from the two leaves above with no sorry. -/
theorem leaf_z0_eq_taskY_split (X B ε : ℝ) : Task506b.z0 X B ε = Task506b.Y X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  rw [leaf_z0_eq_mul_inv_sq X B ε, leaf_inv_sq_eq_zpow_neg_two]

end

end LeanLab.KumchevLiu2007.BlockSplit628
