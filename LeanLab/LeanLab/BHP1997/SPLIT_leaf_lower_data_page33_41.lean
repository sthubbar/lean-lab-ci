/-
Split of leaf_lower_data_page33_41 of Decomp312aCut1210.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312aCut1210

namespace LeanLab.BHP1997.Decomp312aCut1210
open Classical Filter DecompC165b Decomp312c Decomp312a
open LeanLab.BHP1997.MinorantDefs1208 LeanLab.BHP1997.Regions1209

/-- LEAF 1. The reference density estimate for the concrete empty-discard data
with zero lower cutoff, empty fourfold and sixfold discarded regions, arbitrary
sixfold cutoff data taken to be zero, and truncation exponent one twelfth:
the tapered outer-truncated family has reference density one. -/
theorem leaf_lower_data_page33_41_density :
    ReferenceDensity 1
      (lowerAux ⟨(0 : ℝ), fun _ => False, fun _ => False, fun _ _ => (0 : ℝ), (1 / 12 : ℝ)⟩) := by
  sorry

/-- LEAF 2. The uniform mean value estimate at display 4.1 for the same concrete
empty-discard data with truncation exponent one twelfth: there is one positive
threshold such that every positive epsilon below it satisfies MeanValue41. -/
theorem leaf_lower_data_page33_41_mean_value (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      MeanValue41 ε
        (lowerAux ⟨(0 : ℝ), fun _ => False, fun _ => False, fun _ _ => (0 : ℝ), (1 / 12 : ℝ)⟩) := by
  sorry

/-- Assembly: the page 33 and 41 data supply follows from the reference density
estimate and the mean value estimate at the concrete empty-discard data. -/
theorem leaf_lower_data_page33_41_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ d : LowerData1210, PrintedData1210 d ∧
        ∃ u0 : ℝ, 0.9953 < u0 ∧ u0 ≤ 1 ∧
          ReferenceDensity u0 (lowerAux d) ∧ MeanValue41 ε (lowerAux d) := by
  obtain ⟨η, hη, hmv⟩ := leaf_lower_data_page33_41_mean_value h4
  obtain hden := leaf_lower_data_page33_41_density
  refine ⟨η, hη, fun ε hε hεη => ?_⟩
  refine ⟨⟨(0 : ℝ), fun _ => False, fun _ => False, fun _ _ => (0 : ℝ), (1 / 12 : ℝ)⟩, ?_,
    (1 : ℝ), by norm_num, by norm_num, hden, hmv ε hε hεη⟩
  constructor
  · intro a ha
    exact False.elim (by simpa using ha)
  · norm_num

end LeanLab.BHP1997.Decomp312aCut1210
