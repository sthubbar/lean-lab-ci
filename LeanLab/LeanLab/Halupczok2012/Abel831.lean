import LeanLab.Halupczok2012.Split398aMinor
import Mathlib.Algebra.BigOperators.Module

/-!
The finite partial summation for Perelli and Pintz 1993 page 46 display 12.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Abel831

open Finset Decomp398a Split398aMinor

/-- LEAF. Perelli and Pintz 1993 page 46 display 12. Class EASY.
A uniform bound on the partial sums gives a bound on the phased sum with cost at most
one plus two pi times the window count times the absolute phase frequency. -/
theorem finite_abel_phase (g : ℕ → ℂ) (m n : ℕ) (T η : ℝ) (hT : 0 ≤ T)
    (h : ∀ j ≤ n, ‖∑ k ∈ range j, g (m + k)‖ ≤ T) :
    ‖∑ k ∈ range n, g (m + k) * phase (((m + k : ℕ) : ℝ) * η)‖ ≤
      T * (1 + 2 * Real.pi * (n : ℝ) * |η|) := by
  let f := fun k : ℕ => phase (((m + k : ℕ) : ℝ) * η)
  let u := fun k : ℕ => g (m + k)
  change ‖∑ k ∈ range n, u k * f k‖ ≤ _
  have hab := sum_range_by_parts' u f n
  simp only [smul_eq_mul] at hab
  rw [hab]
  have hg (i : ℕ) : ‖f (i + 1) - f i‖ ≤ 2 * Real.pi * |η| := by
    unfold f
    have he : (((m + (i + 1) : ℕ) : ℝ)) * η = (((m + i : ℕ) : ℝ)) * η + η := by
      push_cast
      ring
    rw [he, phase_add, ← mul_sub_one, norm_mul, norm_phase, one_mul, norm_phase_sub_one]
    calc
      _ ≤ 2 * |Real.pi * η| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
      _ = _ := by rw [abs_mul, abs_of_nonneg Real.pi_pos.le]; ring
  have hs : ‖∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), u j) * (f (i + 1) - f i)‖ ≤
      (n : ℝ) * (T * (2 * Real.pi * |η|)) := by
    calc
      _ ≤ ∑ i ∈ range (n - 1), ‖(∑ j ∈ range (i + 1), u j) * (f (i + 1) - f i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ range (n - 1), T * (2 * Real.pi * |η|) := by
        apply sum_le_sum
        intro i hi
        rw [norm_mul]
        exact mul_le_mul (h _ (by have := mem_range.mp hi; omega)) (hg i) (norm_nonneg _) hT
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul, card_range]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le n 1
  calc
    _ ≤ ‖(∑ i ∈ range n, u i) * f (n - 1)‖ + _ := norm_sub_le _ _
    _ ≤ T + (n : ℝ) * (T * (2 * Real.pi * |η|)) := by
      rw [norm_mul, norm_phase, mul_one]
      exact add_le_add (h n le_rfl) hs
    _ = _ := by ring

end LeanLab.Halupczok2012.Abel831
