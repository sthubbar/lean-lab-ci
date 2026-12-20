/-
Jia 1996 Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the
page 260 exceptional set argument, row split for regions 53 and 66 of labels12.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The two row leaves below are the branch split of Feed564cPrime.region_transfer12.
The assembly in Feed564cPrime proves region_transfer12 from them.
-/
import LeanLab.Languasco2004.Feed564bPrime

namespace LeanLab.Languasco2004.Feed564cPrimeLeaves
open Finset Real Decomp279a Decomp316c Model564 Feed564bPrime
noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: Jia Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the
page 260 exceptional set argument, applied to source region D_53: outside an exceptional
set the prime sum S of A_pq and q over D_53 is at least the singular factor over
log N times the arithmetic B model of D_53, minus delta times the main term. HARD -/
theorem region_transfer12_row53 (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε B : ℝ, 0 < ε → ε < 1 / 4 → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        pairModel {53} N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel {53} (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  sorry

/-- LEAF: Jia Lemma 12 pages 233 to 235 with Lemma 18 display 32 on page 253 and the
page 260 exceptional set argument, applied to source region D_66: outside an exceptional
set the prime sum S of A_pq and q over D_66 is at least the singular factor over
log N times the arithmetic B model of D_66, minus delta times the main term. HARD -/
theorem region_transfer12_row66 (δ : ℝ) (hδ : 0 < δ) :
    ∀ ε B : ℝ, 0 < ε → ε < 1 / 4 → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        pairModel {66} N (localization N ε) n + δ * scale N (localization N ε) n <
          singular n / Real.log N * roughModel {66} (localization N ε))).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  sorry

#print axioms region_transfer12_row53
#print axioms region_transfer12_row66
end
end LeanLab.Languasco2004.Feed564cPrimeLeaves
