import LeanLab.BHP1997.SPLIT_LEAF_g_piece_Dirichlet_series_tail_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF On a unit residue, reduce the character value to its associated unit and use that unit character values have norm one. -/
theorem LEAF_g_piece_character_unit_norm_eq_one
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : IsUnit (m : ZMod q)) :
    ‖χ (m : ZMod q)‖ = 1 := by
  exact χ.unit_norm_eq_one hm.unit

/-- LEAF On a nonunit residue, use vanishing of the character to identify its norm as zero. -/
theorem LEAF_g_piece_character_nonunit_norm_eq_zero
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : ¬ IsUnit (m : ZMod q)) :
    ‖χ (m : ZMod q)‖ = 0 := by
  rw [χ.map_nonunit hm, norm_zero]

/-- Split the character norm bound into unit and nonunit residues. -/
theorem LEAF_g_piece_character_norm_le_one_split
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖χ (m : ZMod q)‖ ≤ 1 := by
  by_cases hm : IsUnit (m : ZMod q)
  · exact (LEAF_g_piece_character_unit_norm_eq_one χ m hm).le
  · rw [LEAF_g_piece_character_nonunit_norm_eq_zero χ m hm]
    exact zero_le_one

end LeanLab.BHP1997.DecompC165d
