/-
Kumchev and Liu 2007, P0088. The first term of display 28 on the low theta2 slice,
the endpoint eps = 5/6 of the range of eps that SPLIT_low_theta_termA.lean does not reach.

SPLIT_low_theta_termA.lean proves page 7 display 27 for blocks of the low slice
when 0 < eps < 5/6, by the proof of BlockSplit628.block_inner_model_tail. That proof
needs Y P^2 <= X in the window bound, with Y = X^(7/12+eps/2) and P a power of
log X, which fails at eps = 5/6 where Y = X and the window is the whole interval
from 0 to X. The endpoint is the single LEAF below. The combining theorem has the
exact statement of Task768e.leaf_termA_low_theta.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termA

namespace LeanLab.KumchevLiu2007.Task768f

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 7 display 27 for the first term of display 28 against S2(n, P) I(n),
low theta2 slice, at the endpoint eps = 5/6 of the window exponent, where Y = X. Class MEDIUM.
CITED. Same proof as Task768a.termA_low_theta; the window bound inner_window_bound there
needs Y P^2 <= X and must be redone for a window that is the whole interval up to X.
QUESTION, not a finding: whether the statement itself holds at eps = 5/6 has not been
checked. -/
theorem leaf_termA_low_theta_edge :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, ε = 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

/-- P0088 page 7 display 27, first term of display 28, low theta2 slice, every eps in
(0, 5/6]. The statement of Task768e.leaf_termA_low_theta, from Task768a.termA_low_theta for
eps < 5/6 and the endpoint LEAF above. -/
theorem termA_low_theta_full :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  rcases lt_or_eq_of_le hε' with h | h
  · exact Task768a.termA_low_theta B hB ε hε h η hη
  · exact leaf_termA_low_theta_edge B hB ε h η hη

end LeanLab.KumchevLiu2007.Task768f

#print axioms LeanLab.KumchevLiu2007.Task768f.termA_low_theta_full
