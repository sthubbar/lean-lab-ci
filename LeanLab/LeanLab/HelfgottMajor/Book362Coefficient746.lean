import LeanLab.HelfgottMajor.BacklundCount746

/-!
The reciprocal height term in Helfgott Part I page 73 display 3.62.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open ZeroCount1623 BookZeroS1127 BookZeroS1127b

/-- The corrected zero count expansion from the Backlund identity and Stirling's bound. -/
theorem book_362_corrected_wired (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T - 1 / (48 * Real.pi * T)| ≤
      0.002 / T ^ 3 / Real.pi := by
  have hpi := Real.pi_pos
  have ht : 0 < T := by linarith
  let m := T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8
  have hm : bookMain 1 T = (m + Real.pi / 8) / Real.pi := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    dsimp [m]
    field_simp
    ring
  have he : bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T - 1 / (48 * Real.pi * T) =
      (rsTheta T - m - 1 / (48 * T)) / Real.pi := by
    rw [backlund_362_wired χ hT hord, hm]
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right (theta_stirling_wired hT) hpi.le

/-- At the heights of the corrected estimate, the reciprocal height coefficient printed in
Helfgott Part I page 73 display 3.62 exceeds its stated error allowance. -/
theorem book_362_printed_term_exceeds_error (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    0.068 / T ^ 3 <
      |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T - 5 / (48 * Real.pi * T)| := by
  have ht : 0 < T := by linarith
  have hsmall : 0.002 / T ^ 3 / Real.pi ≤ 0.002 / T ^ 3 :=
    div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hscale : (0.07 : ℝ) * (48 * Real.pi) < 4 * T ^ 2 := by
    nlinarith [Real.pi_lt_four, sq_nonneg (T - 14)]
  have hb : 0.068 / T ^ 3 + 0.002 / T ^ 3 / Real.pi < 4 / (48 * Real.pi * T) := by
    calc
      _ ≤ 0.068 / T ^ 3 + 0.002 / T ^ 3 := add_le_add le_rfl hsmall
      _ = 0.07 / T ^ 3 := by rw [← add_div]; norm_num
      _ < _ := by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
        nlinarith only [mul_lt_mul_of_pos_right hscale ht]
  have hcorrect := (abs_le.mp (book_362_corrected_wired χ hT hord)).2
  rw [show (5 : ℝ) / (48 * Real.pi * T) = 1 / (48 * Real.pi * T) + 4 / (48 * Real.pi * T) by
    ring]
  refine lt_of_lt_of_le ?_ (neg_le_abs _)
  linarith

end LeanLab.HelfgottMajor.Backlund746
