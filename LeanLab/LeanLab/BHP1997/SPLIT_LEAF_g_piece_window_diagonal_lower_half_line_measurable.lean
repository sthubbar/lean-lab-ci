/-
Split of `LEAF_g_piece_window_diagonal_lower_half_line_measurable` into four
elementary leaves.

The target states that the lower closed half-line at a natural index,
`{u : ℝ | u ≤ (m : ℝ)}`, is measurable.

The first leaf records the pointwise inequality equivalence that shifts the
cut at `m` to the cut at `0`. The second leaf rewrites the set as the preimage
of the closed ray `(-∞, 0]` under the affine map `u ↦ u - (m : ℝ)`. The third
leaf shows that this affine map is measurable, and the fourth leaf shows that
the closed ray `(-∞, 0]` is measurable. The assembly uses only these four
leaves and never invokes the target.
-/
import LeanLab.BHP1997.SPLIT_LEAF_g_piece_window_diagonal_measurable

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF 1 of 4. Step: the pointwise inequality cut at the natural index `m`
is equivalent to the shifted inequality `u - m ≤ 0`, including at `u = 0`,
`u = 1` and negative values of `u`. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_membership_iff
    (m : ℕ) (u : ℝ) : u ≤ (m : ℝ) ↔ u - (m : ℝ) ≤ 0 := by
  constructor <;> linarith

/-- LEAF 2 of 4. Step: the lower half-line set is the preimage of the closed
ray `(-∞, 0]` under the affine map `u ↦ u - (m : ℝ)`. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_set_eq_preimage
    (m : ℕ) :
    {u : ℝ | u ≤ (m : ℝ)} = (fun u : ℝ => u - (m : ℝ)) ⁻¹' Set.Iic 0 := by
  apply Set.ext
  intro u
  constructor <;> intro h <;>
    simp_all [Set.mem_preimage, Set.mem_Iic,
      LEAF_g_piece_window_diagonal_lower_half_line_membership_iff] <;>
    linarith

/-- LEAF 3 of 4. Step: the affine map `u ↦ u - (m : ℝ)` is measurable as a
difference of the identity map and a constant map. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_sub_measurable
    (m : ℕ) : Measurable (fun u : ℝ => u - (m : ℝ)) := by
  exact measurable_sub measurable_id (measurable_const _)

/-- LEAF 4 of 4. Step: the closed ray `(-∞, 0]` in `ℝ` is a measurable set. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_Iic_zero_measurable :
    MeasurableSet (Set.Iic (0 : ℝ)) := by
  exact IsClosed.measurableSet (isClosed_Iic (0 : ℝ))

/-- The target statement, assembled from the four leaves with no sorry. The
set identity rewrites the half-line as a preimage, measurability of the affine
map and measurability of the closed ray give measurability of that preimage.
No step uses the target theorem. -/
theorem LEAF_g_piece_window_diagonal_lower_half_line_measurable_split (m : ℕ) :
    MeasurableSet {u : ℝ | u ≤ (m : ℝ)} := by
  rw [LEAF_g_piece_window_diagonal_lower_half_line_set_eq_preimage m]
  exact LEAF_g_piece_window_diagonal_lower_half_line_sub_measurable m
    LEAF_g_piece_window_diagonal_lower_half_line_Iic_zero_measurable

end LeanLab.BHP1997.DecompC165d
