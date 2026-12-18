import LeanLab.BHP1997.SPLIT_LEAF_g_piece_character_norm_le_one

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Replace the character value at m by the character value at the unit associated to the unit hypothesis. -/
theorem LEAF_g_piece_character_unit_coe_eq
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : IsUnit (m : ZMod q)) :
    χ ((hm.unit : (ZMod q)ˣ) : ZMod q) = χ (m : ZMod q) := by
  rw [hm.unit_spec]

/-- LEAF Raise the character value at that unit to the cardinality of the unit group, obtaining one. -/
theorem LEAF_g_piece_character_unit_pow_eq_one
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : IsUnit (m : ZMod q)) :
    χ ((hm.unit : (ZMod q)ˣ) : ZMod q) ^ Nat.card (ZMod q)ˣ = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one, map_one]

/-- LEAF Extract a nonnegative real number from its nonzero power equal to one. -/
theorem LEAF_g_piece_character_real_pow_eq_one
    {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (hpow : x ^ N = 1) :
    x = 1 := by
  exact (pow_eq_one_iff_of_nonneg hx hN).mp hpow

/-- Assemble the unit character norm identity from the unit replacement, the unit power identity, and the real power extraction. -/
theorem LEAF_g_piece_character_unit_norm_eq_one_split
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ)
    (hm : IsUnit (m : ZMod q)) :
    ‖χ (m : ZMod q)‖ = 1 := by
  have hcoe : χ ((hm.unit : (ZMod q)ˣ) : ZMod q) = χ (m : ZMod q) :=
    LEAF_g_piece_character_unit_coe_eq χ m hm
  have hpow : χ ((hm.unit : (ZMod q)ˣ) : ZMod q) ^ Nat.card (ZMod q)ˣ = 1 :=
    LEAF_g_piece_character_unit_pow_eq_one χ m hm
  have hnorm : ‖χ (m : ZMod q)‖ ^ Nat.card (ZMod q)ˣ = 1 := by
    rw [← hcoe, ← norm_pow, hpow, norm_one]
  exact LEAF_g_piece_character_real_pow_eq_one (norm_nonneg (χ (m : ZMod q)))
    (Nat.card_pos (α := (ZMod q)ˣ)).ne' hnorm

end LeanLab.BHP1997.DecompC165d
