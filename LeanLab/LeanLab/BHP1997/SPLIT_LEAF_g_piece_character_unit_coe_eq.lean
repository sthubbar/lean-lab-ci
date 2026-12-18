import LeanLab.BHP1997.SPLIT_LEAF_g_piece_character_unit_norm_eq_one
import Mathlib.Algebra.Group.Units.Defs

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF State the coercion identity that the unit attached to the unit hypothesis represents the same residue as m. -/
theorem LEAF_g_piece_character_unit_coe_eq_unit_spec
    {q : ℕ} (m : ℕ) (hm : IsUnit (m : ZMod q)) :
    ((hm.unit : (ZMod q)ˣ) : ZMod q) = (m : ZMod q) := by
  rw [IsUnit.unit_spec]

/-- LEAF Apply congruence of the character evaluation to equal residues. -/
theorem LEAF_g_piece_character_unit_coe_eq_apply_congr
    {q : ℕ} (χ : DirichletCharacter ℂ q) {x y : ZMod q} (h : x = y) :
    χ x = χ y := by
  rw [h]

/-- Assemble the unit character coercion identity by rewriting the coerced unit to m and evaluating the character at equal residues. -/
theorem LEAF_g_piece_character_unit_coe_eq_split
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : IsUnit (m : ZMod q)) :
    χ ((hm.unit : (ZMod q)ˣ) : ZMod q) = χ (m : ZMod q) := by
  exact LEAF_g_piece_character_unit_coe_eq_apply_congr χ
    (LEAF_g_piece_character_unit_coe_eq_unit_spec m hm)

end LeanLab.BHP1997.DecompC165d
