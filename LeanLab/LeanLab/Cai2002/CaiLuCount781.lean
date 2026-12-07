/-
Cai 2002 page 597, the Cai and Lu improvement cited in the introduction.
Sources https://doi.org/10.1007/s101140200168 and https://doi.org/10.1007/978-1-4757-3621-2_6
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Statements
import LeanLab.AlmostPrimeSums.Chen1973Own

noncomputable section
namespace LeanLab.Cai2002

/-- The bound cited on Cai page 597 after display 1.1. Cai and Lu page 99
state the same constant and count. This is a cited input. -/
def cai_intro_cai_lu_bound781 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
    0.8285 * C N * (N : ℝ) / Real.log N ^ 2 ≤
      LeanLab.AlmostPrimeSums.Chen1973Own.chenP N

end LeanLab.Cai2002
