/-
Jia 1996 Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the
page 260 exceptional set argument, and Lemma 27 pages 280 to 282.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The single analytic leaf below is the branch split of Decomp564c.prime_to_rough12.
The assembly in Decomp564c proves prime_to_rough12 from it.
-/
import LeanLab.Languasco2004.Decomp564b
import LeanLab.Languasco2004.Numeric564
import LeanLab.Languasco2004.Feed564cRough

namespace LeanLab.Languasco2004.Decomp564cLeaves
open Finset Real Decomp279a GroupSplit548 Model564 RemainderData564 Numeric564
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the
page 260 exceptional set argument, and Lemma 27 pages 280 to 282: outside an
exceptional set regions 53 and 66 satisfy the prime to arithmetic B model comparison
with arbitrary positive tolerance. HARD -/
theorem prime_to_rough12_leaf (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        primeModel labels12 N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel labels12 (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  sorry

#print axioms prime_to_rough12_leaf
end
end LeanLab.Languasco2004.Decomp564cLeaves
