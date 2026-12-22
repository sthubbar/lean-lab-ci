/-
Jia 1996 page 284 display 62, with the page 278 linear sieve comparison.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp578a.triple_sieve_transfer into one LEAF.
The leaf remains OPEN.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp565c

namespace LeanLab.Languasco2004.Feed578aTriple
open Finset Real Decomp279a Decomp316a Source565
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia page 284 display 62, with the page 278 linear sieve comparison, HARD.
For small epsilon and large N, outside at most C windowLength N epsilon over log N to B
values of n in the window, the triple low cutoff count at threshold 0.00000005 times the
scale is bounded by C windowLength N epsilon over log N to B. This estimates only the
triple low cutoff count, matching Decomp578a.triple_sieve_transfer. -/
theorem triple_sieve_transfer_display62 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        0.00000005 * scale N (localization N ε) n <
          |tripleMass false true N (localization N ε) n ((localization N ε) ^ (16 / 135 : ℝ)) ((localization N ε) ^ delta ε) -
            singular n / log N * tripleMass true true N (localization N ε) n ((localization N ε) ^ (16 / 135 : ℝ)) ((localization N ε) ^ delta ε)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  sorry

#print axioms triple_sieve_transfer_display62
end
end LeanLab.Languasco2004.Feed578aTriple
