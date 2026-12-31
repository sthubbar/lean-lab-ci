import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.KumchevLiu2007.Kernel634Base
import Mathlib.NumberTheory.Chebyshev

/-!
Leaf file for the honest reopen of `psc_leaf_siegel_walfisz_short` in `LeanLab/LeanLab/KumchevLiu2007/PrimeShortIntervalCharacter_Leaves.lean`.
The proof that branch claude/lrefresh-honest-reopen-circular-1231 removed rested on the
unproved parent `prime_short_interval_character (refuted in SPLIT_prime_short_interval_character.lean)`; the statement is restored as an open LEAF here and
the existing theorem delegates to this leaf.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Real Complex LeanLab.KumchevLiu2007
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, Section 4 first paragraph, the short interval form of
the Siegel Walfisz theorem, von Mangoldt weighted, for hypothesis A1.2 of page 5
with a nonprincipal character of modulus at most `log X ^ B`.
Class HARD. -/
theorem psc_leaf_siegel_walfisz_short_leaf (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hε1 : ε ≤ 11 / 36) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ u v : ℝ,
        X - windowY X ε ≤ u → u ≤ v → v ≤ X →
        ‖∑ m ∈ (primeWindow X (windowY X ε)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v),
            ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m‖ ≤
          C * windowY X ε * (Real.log X ^ B) ^ (-5 : ℤ) := by
  sorry

end LeanLab.KumchevLiu2007.Task556a
