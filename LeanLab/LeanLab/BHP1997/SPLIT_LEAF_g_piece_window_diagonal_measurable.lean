/-
Split of `LEAF_g_piece_window_diagonal_measurable` into three leaves.

The target states that the moving-window set
`{u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z}` is measurable for every
natural index `m` and every real window parameter `z`.

The first leaf proves measurability of the lower closed half-line cut at the
natural index. The second leaf proves measurability of the half-line cut under
the affine window map `u ↦ u + u * z`, with no restriction on the sign or size
of the window parameter. The third leaf rewrites the moving-window set as the
intersection of the two half-line sets.

The assembly below uses only these three leaves and never invokes the target.
-/
import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_diagonal_integral_interchange

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF 1 of 3. Step: the lower half-line cut at a natural index is
measurable, as the preimage of the closed ray `(-∞, m]` under the continuous
coordinate map. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_measurable (m : ℕ) :
    MeasurableSet {u : ℝ | u ≤ (m : ℝ)} := by
  exact measurableSet_Iic

/-- LEAF 2 of 3. Step: the half-line cut at a natural index after the affine
window map `u ↦ u + u * z` is measurable, as the preimage of the closed ray
`[m, ∞)` under a continuous affine map; this holds for every real window
parameter, including `z = -1` and negative values. -/
theorem LEAF_g_piece_window_diagonal_upper_half_line_measurable (m : ℕ) (z : ℝ) :
    MeasurableSet {u : ℝ | (m : ℝ) ≤ u + u * z} := by
  have hset : {u : ℝ | (m : ℝ) ≤ u + u * z} =
      (fun u : ℝ => u + u * z) ⁻¹' Set.Ici (m : ℝ) := rfl
  rw [hset]
  have hici : MeasurableSet (Set.Ici (m : ℝ)) := by apply measurableSet_Ici
  exact MeasurableSet.preimage hici
    (measurable_id.add (measurable_id.mul measurable_const))

/-- LEAF 3 of 3. Step: rewrite the moving-window membership conjunction as the
intersection of the two half-line membership sets. -/
theorem LEAF_g_piece_window_diagonal_set_eq_inter (m : ℕ) (z : ℝ) :
    {u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z} =
      {u : ℝ | u ≤ (m : ℝ)} ∩ {u : ℝ | (m : ℝ) ≤ u + u * z} := by
  rfl

/-- The target statement, assembled from the three leaves with no sorry. The
set identity rewrites the moving-window set as an intersection, and the two
half-line measurability leaves make both factors measurable, so the
intersection is measurable. No step uses the target theorem. -/
theorem LEAF_g_piece_window_diagonal_measurable_split (m : ℕ) (z : ℝ) :
    MeasurableSet {u : ℝ | u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z} := by
  rw [LEAF_g_piece_window_diagonal_set_eq_inter m z]
  exact (LEAF_g_piece_window_diagonal_lower_half_line_measurable m).inter
    (LEAF_g_piece_window_diagonal_upper_half_line_measurable m z)

end LeanLab.BHP1997.DecompC165d
