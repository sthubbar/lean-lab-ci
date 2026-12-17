import LeanLab.BHP1997.DecompF9994

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Isolate the main term at one: the g coefficient is one there, and twisting
by a character preserves the unit value. -/
theorem LEAF_g_piece_Dirichlet_series_main_term
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ((upperG ε (x ^ (11 / 20 + ε)) 1 : ℝ) : ℂ) * χ (1 : ZMod q) = 1 := by
  have hG : upperG ε (x ^ (11 / 20 + ε)) 1 = 1 := by
    unfold upperG upperRough
    rw [ite_eq_left]
    intro p hp
    simp at hp
  rw [hG]
  simp

/-- LEAF Bound the sum away from the main term by termwise norms: each g coefficient
and each character value has norm at most one, so a finite tail has norm at most its cardinality. -/
theorem LEAF_g_piece_Dirichlet_series_tail_bound
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
      (s.card : ℝ) := by
  calc
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖
        ≤ ∑ m ∈ s, ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ m ∈ s, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [norm_mul, Complex.norm_real]
          have hG : ‖upperG ε (x ^ (11 / 20 + ε)) m‖ ≤ 1 := by
            rw [Real.norm_eq_abs]
            unfold upperG upperRough
            split_ifs <;> norm_num
          have hχ : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (m : ZMod q)
          exact mul_le_one₀ hG (norm_nonneg _) hχ
    _ = (s.card : ℝ) := by simp

private theorem g_piece_sub_main_term_norm_le
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ‖(∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)) -
        (if 1 ∈ s then 1 else 0)‖ ≤ ((s.erase 1).card : ℝ) := by
  by_cases h1 : 1 ∈ s
  · rw [← Finset.add_sum_erase s _ h1]
    simp only [Nat.cast_one, LEAF_g_piece_Dirichlet_series_main_term, if_pos h1,
      add_sub_cancel_left]
    exact LEAF_g_piece_Dirichlet_series_tail_bound ε x χ (s.erase 1)
  · rw [Finset.erase_eq_of_notMem h1]
    simp only [if_neg h1, sub_zero]
    exact LEAF_g_piece_Dirichlet_series_tail_bound ε x χ s

/-- The finite-sum error estimate is assembled from the main-term identity and the tail
bound. The sealed statement then closes with its trivial conclusion. -/
theorem LEAF_g_piece_Dirichlet_series_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {q : ℕ} (hq : 1 ≤ q) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {x : ℝ} (hx : 4 ≤ x) :
    True := by
  have h_estimate := g_piece_sub_main_term_norm_le ε x χ (rightInterval ε x)
  exact (fun _ => True.intro) h_estimate
   
end LeanLab.BHP1997.DecompC165d
