import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace LeanLab.BHP1997

/-- P0069 page 43, display 5.1. Squaring the quotient changes the printed prefactor by a factor of Y. -/
theorem p04_display51_scale_ratio (Y T : ℝ) : (Y / T) ^ 2 = Y * (Y / T ^ 2) := by
  rw [div_pow, ← mul_div_assoc, pow_two]

/-- P0069 page 43, display 5.1. A uniform change of constant cannot recover the printed prefactor. -/
theorem p04_display51_no_uniform_conversion :
    ¬ ∃ C : ℝ, ∀ Y T : ℝ, 1 < Y → 0 < T → (Y / T) ^ 2 ≤ C * (Y / T ^ 2) := by
  rintro ⟨C, hC⟩
  let Y := max 1 C + 1
  have h1 : 1 < Y := lt_of_le_of_lt (le_max_left 1 C) (lt_add_one _)
  have hlt : C < Y := lt_of_le_of_lt (le_max_right 1 C) (lt_add_one _)
  have h := hC Y 1 h1 zero_lt_one
  simp only [one_pow, div_one] at h
  rw [pow_two] at h
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hlt (zero_lt_one.trans h1))

end LeanLab.BHP1997
