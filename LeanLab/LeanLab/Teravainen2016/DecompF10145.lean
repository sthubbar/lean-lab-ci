import LeanLab.Teravainen2016.SPLIT_lemma71_choice

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- LEAF: The real number e is less than 3. -/
theorem leaf_e_lt_three : Real.exp 1 < (3 : ℝ) := by
  exact Real.exp_one_lt_three

/-- LEAF: The logarithm of 3 is at least 1. -/
theorem leaf_log_three_ge_one : 1 ≤ Real.log (3 : ℝ) := by
  have h3 : Real.exp (Real.log (3 : ℝ)) = 3 := Real.exp_log (by norm_num)
  have h : Real.exp 1 < Real.exp (Real.log (3 : ℝ)) := by rw [h3]; exact leaf_e_lt_three
  have h' := Real.exp_lt_exp.mp h
  linarith

/-- LEAF: The logarithm function is monotone on positive reals. -/
theorem leaf_log_mono {x y : ℝ} (hxy : x ≤ y) (hx : 0 < x) (hy : 0 < y) : Real.log x ≤ Real.log y := by
  exact Real.log_le_log hx hxy

/-- LEAF: For any natural number N ≥ 3, its logarithm is at least log 3. -/
theorem leaf_nat_log_ge_log_three (N : ℕ) (hN : 3 ≤ N) : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := by
  exact leaf_log_mono (by exact_mod_cast hN) (by norm_num) (by positivity)

/-- The assembly: there exists a threshold N₁ such that for all N ≥ N₁, log N ≥ 1. -/
theorem leaf_lemma71_log_ge_one_F10145 : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ Real.log (N : ℝ) := by
  have h₁ : Real.exp 1 < (3 : ℝ) := leaf_e_lt_three
  have h₂ : 1 ≤ Real.log (3 : ℝ) := leaf_log_three_ge_one
  have h₃ : ∀ {x y : ℝ}, x ≤ y → 0 < x → 0 < y → Real.log x ≤ Real.log y := leaf_log_mono
  have h₄ : ∀ (N : ℕ), 3 ≤ N → Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := leaf_nat_log_ge_log_three
  refine' ⟨3, _⟩
  intro N hN
  have h₅ : Real.log (3 : ℝ) ≤ Real.log (N : ℝ) := h₄ N hN
  have h₆ : 1 ≤ Real.log (N : ℝ) := by
    linarith
  exact h₆

end LeanLab.Teravainen2016