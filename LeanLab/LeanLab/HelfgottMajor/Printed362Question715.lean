import LeanLab.HelfgottMajor.BookZeroS1127b

/-! The coefficient on page 73 of the December 2019 book draft. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.BookZeroQuestion715
open ZeroCount1623 BookZeroS1127

/-- Away from zero ordinates the correction printed in display 3.62 exceeds its stated error. -/
theorem printed_362_discrepancy (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (ho : ∀ z, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T) :
    0.068 / T^3 < |bookCount χ T - bookMain 1 T - zetaS T - 7/8 - 5/(48*Real.pi*T)| := by
  have hp := Real.pi_pos
  have ht : 0 < T := by linarith
  have hb := BookZeroS1127b.backlund_362 χ hT ho
  have htheta := BookZeroS1127b.theta_stirling hT
  have hM : bookMain 1 T = (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2) / Real.pi := by
    unfold bookMain
    rw [Nat.cast_one, one_mul, show T/(2*Real.pi*Real.exp 1) = T/(2*Real.pi)/Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp
  let e := BookZeroS1127b.rsTheta T - (T/2*Real.log (T/(2*Real.pi))-T/2-Real.pi/8) - 1/(48*T)
  have he : e ≤ 0.002/T^3 := (abs_le.mp htheta).2
  have hrewrite : (bookCount χ T - bookMain 1 T - zetaS T - 7/8 - 5/(48*Real.pi*T)) =
      (e - 1/(12*T))/Real.pi := by
    rw [hb, hM]
    dsimp [e]
    field_simp
    ring
  rw [hrewrite]
  apply lt_of_lt_of_le _ (neg_le_abs _)
  rw [← neg_div, lt_div_iff₀ hp]
  have hsep : 0.068/T^3 * Real.pi + 0.002/T^3 < 1/(12*T) := by
    field_simp
    nlinarith [Real.pi_lt_four, sq_nonneg (T-14)]
  linarith

/-- There is a height strictly between fourteen and fifteen where the printed bound fails. -/
theorem exists_printed_362_discrepancy :
    ∃ T : ℝ, T ∈ Set.Ioo 14 15 ∧
      0.068/T^3 < |bookCount (1 : DirichletCharacter ℂ 1) T - bookMain 1 T - zetaS T -
        7/8 - 5/(48*Real.pi*T)| := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hf := (stripZeros_finite χ 15).image Complex.im
  obtain ⟨T, hT, hnot⟩ := (Set.Ioo_infinite (by norm_num : (14:ℝ)<15)).exists_notMem_finite hf
  refine ⟨T, hT, printed_362_discrepancy χ hT.1.le ?_⟩
  intro z h h0 h1 hiz
  apply hnot
  refine ⟨z, ⟨?_,h0,h1,?_⟩,hiz⟩
  · rwa [DirichletCharacter.LFunction_modOne_eq]
  · rw [hiz, abs_of_pos (by linarith [hT.1])]
    exact hT.2.le

end LeanLab.HelfgottMajor.BookZeroQuestion715
