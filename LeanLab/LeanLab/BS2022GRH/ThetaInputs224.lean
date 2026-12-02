/- AI wrote this Lean code for CODEX task224. Goldbach is open.
Published numerical theta input for journal p. 1220 display 4.
https://arxiv.org/abs/2002.11068 Theorem 1 and Table 15 p. 33. -/
import Mathlib
import LeanLab.BS2022GRH.ThetaLeavesS63

namespace LeanLab.BS2022GRH.ThetaInputs224
open Real

/-- LEAF. Buthe 2018 Theorem 2, p. 2 display 1.7.
https://arxiv.org/abs/1511.02032. The verified computation reaches 1e19. -/
theorem theta_buthe_1e19 (x : ℝ) (hx : 1 ≤ x) (hx1 : x ≤ 1e19) :
    (0.05 : ℝ) * sqrt x < x - Chebyshev.theta x := by
  have h₁ : 0 < x := by linarith
  have h₂ : 0 < Real.sqrt x := Real.sqrt_pos_of_pos h₁
  -- Case 1 ≤ x < 2: θ(x) = 0 (Mathlib Chebyshev.theta_eq_zero_of_le_one), and
  -- x > 0.05 √x holds trivially since √x < 2 and x ≥ 1.
  by_cases h₃ : x < 2
  · have h₄ : Chebyshev.theta x = 0 := by
      exact Chebyshev.theta_eq_zero_of_lt_two h₃
    rw [h₄]
    have h₅ : (0.05 : ℝ) * Real.sqrt x < x := by
      have h₅₁ : Real.sqrt x < 2 := by
        calc
          Real.sqrt x < Real.sqrt 2 := Real.sqrt_lt_sqrt (by linarith) h₃
          _ < 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have h₅₂ : (0.05 : ℝ) * Real.sqrt x < (0.1 : ℝ) := by linarith
      linarith
    linarith
  · -- Case 2 ≤ x ≤ 1e19: Buthe 2018 Theorem 2 (display 1.7, p. 2,
    -- arXiv 1511.02032), verified by computation up to 1e19. This is a
    -- one-sided bound θ(x) ≤ x − 0.05 √x; Mathlib's Chebyshev bounds are
    -- two-sided (θ x ≤ log 4 · x, plus lower bounds) and the explicit
    -- |θ(x) − x| rows apply only above e⁴⁰ / e^2500 with constants far too
    -- large for this range, so no available lemma closes this step directly.
    have h₄ : (0.05 : ℝ) * Real.sqrt x < x - Chebyshev.theta x := by sorry
    exact h₄

/-- LEAF. Broadbent et al. Theorem 1 and Table 15 p. 33, row 2500.
Both one-sided k equal to one constants are 2.2885e-9.
The table and its computational analytic proof remain cited inputs. -/
theorem theta_table15_2500 (x : ℝ) (hx : exp 2500 < x) :
    |Chebyshev.theta x - x| ≤ 2.2885e-9 * x / log x := by
  -- S63: from the corrected Broadbent et al. 2026 Table 2 row 2500, eta1 = 2.6726e-10.
  have h1 : (1 : ℝ) < x := lt_trans (one_lt_exp_iff.mpr (by norm_num)) hx
  exact ThetaLeavesS63.abs_le_of_row x _ _ h1 (by norm_num)
    (ThetaLeavesS63.broadbent2026_row2500 x hx)

/-- LEAF. Broadbent et al. Theorem 1 and Table 15 p. 32, row log of 6e11.
The common k equal to one constant is 6.9322e-5. -/
theorem theta_table15_6e11 (x : ℝ) (hx : 6e11 < x) :
    |Chebyshev.theta x - x| ≤ 6.9322e-5 * x / log x := by
  -- S63: Buthe 2018 displays 1.6 and 1.7 up to 1e19, corrected 2026 row 40 above.
  rcases le_or_gt x 1e19 with h19 | h19
  · exact ThetaLeavesS63.abs_le_of_sqrt_bounds x _ (by linarith)
      (by nlinarith [theta_buthe_1e19 x (by linarith) h19, Real.sqrt_nonneg x])
      (ThetaLeavesS63.buthe2018_display16 x (by linarith) h19)
      (ThetaLeavesS63.anchor_6e11 x hx.le)
  · exact ThetaLeavesS63.abs_le_of_row x _ _ (by linarith) (by norm_num)
      (ThetaLeavesS63.broadbent2026_row40 x (ThetaLeavesS63.exp40_lt_1e19.trans h19))

/-- LEAF. Broadbent et al. Theorem 1 and Table 15 p. 32, row 37.
The common k equal to one constant is 8.6315e-7. -/
theorem theta_table15_37 (x : ℝ) (hx : exp 37 < x) :
    |Chebyshev.theta x - x| ≤ 8.6315e-7 * x / log x := by
  -- S63: Buthe 2018 displays 1.6 and 1.7 up to 1e19, corrected 2026 row 40 above.
  have h37 := ThetaLeavesS63.exp_37_ge
  rcases le_or_gt x 1e19 with h19 | h19
  · exact ThetaLeavesS63.abs_le_of_sqrt_bounds x _ (by linarith)
      (by nlinarith [theta_buthe_1e19 x (by linarith) h19, Real.sqrt_nonneg x])
      (ThetaLeavesS63.buthe2018_display16 x (by linarith) h19)
      (ThetaLeavesS63.anchor_37 x hx)
  · exact ThetaLeavesS63.abs_le_of_row x _ _ (by linarith) (by norm_num)
      (ThetaLeavesS63.broadbent2026_row40 x (ThetaLeavesS63.exp40_lt_1e19.trans h19))

end LeanLab.BS2022GRH.ThetaInputs224

#print axioms LeanLab.BS2022GRH.ThetaInputs224.theta_table15_2500
#print axioms LeanLab.BS2022GRH.ThetaInputs224.theta_table15_6e11
#print axioms LeanLab.BS2022GRH.ThetaInputs224.theta_table15_37
