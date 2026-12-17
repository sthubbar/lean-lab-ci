import LeanLab.BHP1997.SPLIT_LEAF_g_piece_Dirichlet_series

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Bound a single coefficient: the sifting factor takes only the values zero and one, so its norm is at most one. -/
theorem LEAF_g_piece_coeff_norm_le_one
    (ε x : ℝ) (m : ℕ) :
    ‖upperG ε (x ^ (11 / 20 + ε)) m‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  unfold upperG upperRough
  split_ifs <;> norm_num

/-- LEAF Bound a single character value: every value of a complex Dirichlet character has norm at most one. -/
theorem LEAF_g_piece_character_norm_le_one
    {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖χ (m : ZMod q)‖ ≤ 1 := by
  exact DirichletCharacter.norm_le_one χ (m : ZMod q)

/-- LEAF Bound one summand: the product of the coefficient and the character value has norm at most one. -/
theorem LEAF_g_piece_term_norm_le_one
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (LEAF_g_piece_coeff_norm_le_one ε x m)).trans
    (LEAF_g_piece_character_norm_le_one χ m)

/-- LEAF Apply the triangle inequality to the finite sum: the norm of the sum is at most the sum of the norms of its summands. -/
theorem LEAF_g_piece_sum_norm_le_sum_norm
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
      ∑ m ∈ s, ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ := by
  exact norm_sum_le _ _

/-- The finite-sum tail bound is assembled from the termwise norm estimates and the triangle inequality, then the constant sum equals the cardinality. -/
theorem LEAF_g_piece_Dirichlet_series_tail_bound_split
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
      (s.card : ℝ) := by
  calc
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖
        ≤ ∑ m ∈ s, ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ :=
          LEAF_g_piece_sum_norm_le_sum_norm ε x χ s
    _ ≤ ∑ m ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          exact LEAF_g_piece_term_norm_le_one ε x χ m
    _ = (s.card : ℝ) := by simp

end LeanLab.BHP1997.DecompC165d
