import LeanLab.BHP1997.SPLIT_LEAF_g_piece_Dirichlet_series_tail_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF The sifting factor takes only the values zero and one: it is the indicator of the integers whose prime factors are all at least the cutoff. -/
theorem LEAF_g_piece_term_rough_eq_zero_or_one
    (ε Y : ℝ) (m : ℕ) :
    upperG ε Y m = 0 ∨ upperG ε Y m = 1 := by
  unfold upperG upperRough
  split_ifs <;> simp

/-- LEAF Bound a single character value: every value of a complex Dirichlet character has norm at most one. -/
theorem LEAF_g_piece_term_character_norm_le_one
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖χ (m : ZMod q)‖ ≤ 1 := by
  exact DirichletCharacter.norm_le_one χ (m : ZMod q)

/-- LEAF Identify the complex norm of the real coefficient cast: casting a real number to a complex number preserves its norm. -/
theorem LEAF_g_piece_term_real_cast_norm_eq
    (ε x : ℝ) (m : ℕ) :
    ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ =
      ‖upperG ε (x ^ (11 / 20 + ε)) m‖ := by
  exact Complex.norm_real _

/-- LEAF Factor the norm of the product: the norm of the product of the cast coefficient and the character value is the product of their norms. -/
theorem LEAF_g_piece_term_norm_mul_eq
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ =
      ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ * ‖χ (m : ZMod q)‖ := by
  exact norm_mul _ _

/-- LEAF Bound one summand: the product of the coefficient and the character value has norm at most one, combining the zero-one dichotomy of the sifting factor with the two norm bounds. -/
theorem LEAF_g_piece_term_norm_le_one_split
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ 1 := by
  rw [LEAF_g_piece_term_norm_mul_eq ε x χ m, LEAF_g_piece_term_real_cast_norm_eq ε x m]
  have hcoeff : ‖upperG ε (x ^ (11 / 20 + ε)) m‖ ≤ 1 := by
    rcases LEAF_g_piece_term_rough_eq_zero_or_one ε (x ^ (11 / 20 + ε)) m with h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) hcoeff).trans
    (LEAF_g_piece_term_character_norm_le_one χ m)

end LeanLab.BHP1997.DecompC165d
