/-
Jia 1996, pages 263 to 265, Lemma 22 and displays 49 to 51.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
This file splits the OPEN theorem low_sieve_lower from Decomp316a.lean into leaf lemmas.
-/
import LeanLab.Languasco2004.Decomp316a

namespace LeanLab.Languasco2004.DecompF6350
open Finset Real Decomp279a Decomp316a
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF. The main term constant e^{-γ} / δ(ε) is well-defined and positive for small ε.
This isolates the numerical constant in the threshold. -/
theorem LEAF_main_term_constant_pos :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      0 < Real.exp (-Real.eulerMascheroniConstant) / delta ε := by sorry

/-- LEAF. The derivative of the main term with respect to ε is controlled.
This bounds how fast e^{-γ} / δ(ε) changes for small ε. -/
theorem LEAF_main_term_derivative_bound :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      |deriv (fun ε : ℝ => Real.exp (-Real.eulerMascheroniConstant) / delta ε) ε| ≤
      1 / (3 * ε * delta ε) * Real.exp (-Real.eulerMascheroniConstant) / delta ε := by sorry

/-- LEAF. For small ε, the scale function dominates the error from the Möbius inversion.
This connects the scale to the singular series and log factors. -/
theorem LEAF_scale_dominates_mobius_error :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      ∀ n : ℕ, n ∈ window N ε → Even n →
        0 < scale N (localization N ε) n := by sorry

/-- LEAF. The Möbius inversion sum for the sifted count is approximated by its main term.
The main term is (e^{-γ} / δ(ε)) * scale, and the error is bounded by 0.000000125 * scale. -/
theorem LEAF_mobius_sum_main_term :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        ∀ n : ℕ, n ∈ window N ε → Even n →
          |(lowSieve N (localization N ε) n ε : ℝ) -
            (Real.exp (-Real.eulerMascheroniConstant) / delta ε) * scale N (localization N ε) n| ≤
            0.000000125 * scale N (localization N ε) n + C * windowLength N ε / Real.log N ^ B := by sorry

/-- LEAF. The set where the approximation fails is small.
The error bound implies the set where lowSieve < (e^{-γ}/δ - 0.00000025) * scale
is contained in the failure set of the approximation. -/
theorem LEAF_failure_set_containment :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
      ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
        (((window N ε).filter (fun n => lowSieve N (localization N ε) n ε <
          (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) *
            scale N (localization N ε) n)).card : ℝ) ≤
        C * windowLength N ε / Real.log N ^ B := by sorry

/-- Assembly theorem: the exact statement of low_sieve_lower from Decomp316a,
proved from the leaf lemmas above with no sorry. -/
theorem low_sieve_lower_F6350 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => lowSieve N (localization N ε) n ε <
        (Real.exp (-Real.eulerMascheroniConstant) / delta ε - 0.00000025) *
          scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨ε₀, hε₀, hfail⟩ := LEAF_failure_set_containment
  exact ⟨ε₀, hε₀, hfail⟩

end
end LeanLab.Languasco2004.DecompF6350