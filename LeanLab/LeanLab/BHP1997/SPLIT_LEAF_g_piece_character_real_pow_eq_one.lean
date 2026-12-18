import LeanLab.BHP1997.SPLIT_LEAF_g_piece_character_unit_norm_eq_one

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Nonvanishing step: a real number whose nonzero natural power equals one is nonzero. -/
theorem LEAF_g_piece_character_real_pow_eq_one_ne_zero
    {x : ℝ} {N : ℕ} (hN : N ≠ 0) (hpow : x ^ N = 1) :
    x ≠ 0 := by
  refine (pow_ne_zero_iff hN).mp ?_
  rw [hpow]
  simp

/-- LEAF Upper bound step: a nonnegative real number whose nonzero natural power equals one is at most one. -/
theorem LEAF_g_piece_character_real_pow_eq_one_le_one
    {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (hpow : x ^ N = 1) :
    x ≤ 1 := by
  have hle : x ^ N ≤ 1 := by rw [hpow]; simp
  exact (pow_le_one_iff hN hx).mp hle

/-- LEAF Lower bound step: a positive real number whose nonzero natural power equals one is at least one. -/
theorem LEAF_g_piece_character_real_pow_eq_one_ge_one
    {x : ℝ} {N : ℕ} (hx : 0 < x) (hN : N ≠ 0) (hpow : x ^ N = 1) :
    1 ≤ x := by
  by_contra h
  push_neg at h
  exact absurd hpow (ne_of_lt (pow_lt_one (le_of_lt hx) h (by omega)))

/-- Assemble the real power extraction from the nonvanishing step, the upper bound step and the lower bound step. -/
theorem LEAF_g_piece_character_real_pow_eq_one_split
    {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : N ≠ 0) (hpow : x ^ N = 1) :
    x = 1 := by
  have hxne : x ≠ 0 :=
    LEAF_g_piece_character_real_pow_eq_one_ne_zero hN hpow
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hxne)
  have hle : x ≤ 1 :=
    LEAF_g_piece_character_real_pow_eq_one_le_one hx hN hpow
  have hge : 1 ≤ x :=
    LEAF_g_piece_character_real_pow_eq_one_ge_one hxpos hN hpow
  exact le_antisymm hle hge

end LeanLab.BHP1997.DecompC165d
