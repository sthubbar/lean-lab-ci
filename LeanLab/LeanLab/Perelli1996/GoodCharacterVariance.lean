import LeanLab.Perelli1996.GoodCharacterBlocks
import LeanLab.Perelli1996.CharacterWindowSummation

/-!
The discrete mean square over good characters in Perelli 1996 equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Perelli1996.GoodCharacterVariance
open Finset Real Filter Polynomial
open LeanLab.Perelli1996.Decomp88
open LeanLab.Perelli1996.Char1122
open LeanLab.PNTPort
open scoped ArithmeticFunction.vonMangoldt

open scoped Classical

/-- Page 485 equation 25. Sum the interior dyadic estimates, account for
the ends of the truncated sum, and extend the length band by subdivision.
CONDITIONAL ON the density estimate in equation 21. -/
theorem good_variance_eventually (C d c ε B : ℝ)
    (hC : 0 < C) (hd : 0 < d) (hc : 0 < c) (hε : 0 < ε) (hε' : ε ≤ 2 / 3)
    (hB : 5 * (d + 6) ≤ B) (hDensity : DensityInput C d) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ Q : ℝ, N ^ (1 / 6 + ε / 3) ≤ Q →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ N ^ (1 / 2 : ℝ) →
      ∀ L : ℕ, (q : ℝ) * Q / 4 ≤ L → (L : ℝ) ≤ (q : ℝ) * Q / 2 →
        (q : ℝ) / q.totient * ∑ χ : DirichletCharacter ℂ q,
          (if goodCharacter B ε N χ then
            (4 * Real.pi ^ 2 / ((q : ℝ) * Q) ^ 2) *
              ∑ m ∈ range (⌊c * N⌋₊ + 1 + L),
                ‖Gallagher.win (fun n => (Λ n : ℂ) * χ n - (if χ = 1 then 1 else 0))
                  (⌊c * N⌋₊ + 1) L m‖ ^ 2
          else 0) ≤ K * N * Real.log N ^ (-B) := by
  have hJ : 1 ≤ c + 1 := by linarith
  exact CharacterWindowSummation.good_variance_eventually_of_dyadic_bound c ε B hc hε hε'
    (by linarith)
    (GoodCharacterBlocks.good_window_block_bound C d (c + 1) ε B hC hd hJ hε hε' hB hDensity)

end LeanLab.Perelli1996.GoodCharacterVariance