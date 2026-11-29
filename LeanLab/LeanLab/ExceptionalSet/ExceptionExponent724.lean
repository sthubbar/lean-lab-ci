/-
P0029, Bhowmik and Grimmelt, arXiv 2607.27282v2, pages 30 to 32.
The exceptional set bound in Proposition 8.1 has a positive exponent loss.
This scalar obstruction concerns comparison of bounds alone.
It does not refute the sealed analytic leaf or the paper.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LeanLab.ExceptionalSet.Task724

/-- A bound with a positive exponent loss and constant at least one cannot
be eventually bounded by the normalized power with exponent three fifths. -/
theorem exception_bound_not_eventually_normalized (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) :
    ¬ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      K * X ^ ((3 / 5 : ℝ) + ε) ≤ X ^ (3 / 5 : ℝ) := by
  rintro ⟨X₀, hbound⟩
  let X : ℝ := max X₀ 2
  have hX : 1 < X := lt_of_lt_of_le (by norm_num) (le_max_right X₀ 2)
  have hpow : X ^ (3 / 5 : ℝ) < X ^ ((3 / 5 : ℝ) + ε) :=
    Real.rpow_lt_rpow_of_exponent_lt hX (by linarith)
  have hmul : X ^ ((3 / 5 : ℝ) + ε) ≤ K * X ^ ((3 / 5 : ℝ) + ε) :=
    le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) hK
  exact (not_lt_of_ge (hbound X (le_max_left X₀ 2))) (hpow.trans_le hmul)

end LeanLab.ExceptionalSet.Task724

#print axioms LeanLab.ExceptionalSet.Task724.exception_bound_not_eventually_normalized
