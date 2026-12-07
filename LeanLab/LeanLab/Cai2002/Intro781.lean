/-
Cai 2002 page 597, the quantitative Chen theorem cited in the introduction.
Sources https://doi.org/10.1007/s101140200168 and https://doi.org/10.1360/ya1973-16-2-157
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Statements
import LeanLab.AlmostPrimeSums.Chen1973Own

namespace LeanLab.Cai2002

/-- Cai page 597, the quantitative bound for display 1.1.
CONDITIONAL ON Chen 1973 Theorem I. -/
theorem cai_intro_chens_bound781
    (hChen : LeanLab.AlmostPrimeSums.Chen1973Own.ChenTheoremI) :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      0.67 * C N * (N : ℝ) / Real.log N ^ 2 ≤
        LeanLab.AlmostPrimeSums.Chen1973Own.chenP N := by
  have hC (N : ℕ) : LeanLab.ChenDoubleSieve.CN N = C N := by
    unfold LeanLab.ChenDoubleSieve.CN LeanLab.ChenDoubleSieve.oddFactor C
    exact mul_comm _ _
  simpa only [LeanLab.AlmostPrimeSums.Chen1973Own.ChenTheoremI,
    LeanLab.ChenDoubleSieve.Θ, hC, mul_div_assoc, mul_assoc] using hChen

end LeanLab.Cai2002
