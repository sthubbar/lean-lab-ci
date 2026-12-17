import LeanLab.BHP1997.DecompF9994
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Normed.Group.Basic

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF Isolate the main term at one: the g coefficient is one there, and twisting
by a character preserves the unit value. -/
theorem LEAF_g_piece_Dirichlet_series_main_term
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ((upperG ε (x ^ (11 / 20 + ε)) 1 : ℝ) : ℂ) * χ (1 : ZMod q) = 1 := by
  have h₁ : (upperG ε (x ^ (11 / 20 + ε)) 1 : ℝ) = 1 := by
    have h₂ : upperG ε (x ^ (11 / 20 + ε)) 1 = 1 := by
      simp [upperG, upperRough]
      <;> norm_cast
      <;> simp [primeFactors_one]
      <;> norm_num
    exact_mod_cast h₂
  
  have h₂ : ((upperG ε (x ^ (11 / 20 + ε)) 1 : ℝ) : ℂ) = 1 := by
    norm_cast at h₁ ⊢
    <;> simp_all [h₁]
    <;> norm_num
  
  have h₃ : χ (1 : ZMod q) = (1 : ℂ) := by
    have h₄ : χ (1 : ZMod q) = 1 := by
      apply MulHom.map_one
    norm_cast at h₄ ⊢
    <;> simp_all [h₄]
    <;> norm_num
  
  calc
    ((upperG ε (x ^ (11 / 20 + ε)) 1 : ℝ) : ℂ) * χ (1 : ZMod q) = 1 * 1 := by rw [h₂, h₃]
    _ = 1 := by norm_num

/-- LEAF Bound the sum away from the main term by termwise norms: each g coefficient
and each character value has norm at most one, so a finite tail has norm at most its cardinality. -/
theorem LEAF_g_piece_Dirichlet_series_tail_bound
    (ε x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : Finset ℕ) :
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
      (s.card : ℝ) := by
  have h₁ : ∀ (m : ℕ), ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ ≤ 1 := by
    intro m
    have h₂ : 0 ≤ (upperG ε (x ^ (11 / 20 + ε)) m : ℝ) := by
      have h₃ : (upperG ε (x ^ (11 / 20 + ε)) m : ℝ) = if ∀ p ∈ (m : ℕ).primeFactors, ((x ^ (11 / 20 + ε)) : ℝ) ^ upperC1 ε ≤ (p : ℝ) then 1 else 0 := by
        simp [upperG, upperRough]
        <;> norm_cast
      rw [h₃]
      split_ifs <;> norm_num
    have h₃ : (upperG ε (x ^ (11 / 20 + ε)) m : ℝ) ≤ 1 := by
      have h₄ : (upperG ε (x ^ (11 / 20 + ε)) m : ℝ) = if ∀ p ∈ (m : ℕ).primeFactors, ((x ^ (11 / 20 + ε)) : ℝ) ^ upperC1 ε ≤ (p : ℝ) then 1 else 0 := by
        simp [upperG, upperRough]
        <;> norm_cast
      rw [h₄]
      split_ifs <;> norm_num
    have h₄ : ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ = ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ * ‖χ (m : ZMod q)‖ := by
      rw [Complex.norm_mul]
    have h₅ : ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ = |(upperG ε (x ^ (11 / 20 + ε)) m : ℝ)| := by
      rw [Complex.norm_real]
      <;> simp [Real.norm_eq_abs]
    have h₆ : |(upperG ε (x ^ (11 / 20 + ε)) m : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h₇ : ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ ≤ 1 := by
      rw [h₅]
      exact h₆
    have h₈ : ‖χ (m : ZMod q)‖ ≤ 1 := by
      apply DirichletCharacter.norm_le_one
    calc
      ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ = ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ)‖ * ‖χ (m : ZMod q)‖ := by rw [h₄]
      _ ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num
  
  have h₂ : ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ ∑ m ∈ s, ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ := by
    apply norm_sum_le
  
  have h₃ : ∑ m ∈ s, ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ ≤ ∑ m ∈ s, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    exact h₁ m
  
  have h₄ : (∑ m ∈ s, (1 : ℝ)) = (s.card : ℝ) := by
    norm_cast
    <;> simp [Finset.card_eq_sum_ones]
    <;> rfl
  
  calc
    ‖∑ m ∈ s, ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ ∑ m ∈ s, ‖(((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) : ℂ)‖ := h₂
    _ ≤ ∑ m ∈ s, (1 : ℝ) := h₃
    _ = (s.card : ℝ) := by rw [h₄]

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
