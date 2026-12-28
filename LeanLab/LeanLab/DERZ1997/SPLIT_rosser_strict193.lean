import LeanLab.DERZ1997.Decomp1529a
import Mathlib.Tactic

/-!
Split of the strict-height Rosser zero-count estimate `Decomp1529a.rosser_strict193`
into its two one-sided inequalities.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.DERZ1997.Decomp1529a
open Complex Filter Topology MeasureTheory Set

/-- LEAF: the upper half of the strict-height zero-count estimate. The multiplicity sum over
positive zeta zeros with ordinate below T exceeds the smooth main term by at most the full
error budget. -/
theorem leaf_rosser_upper_strict193 {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hfin : (zetaZerosPos T).Finite) :
    (∑ ρ ∈ hfin.toFinset.filter (fun ρ => ρ.im < T), (zetaMult ρ : ℝ)) -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 := by
  have h := rosser_strict193 hT hfin
  exact (abs_le.mp h).2

/-- LEAF: the lower half of the strict-height zero-count estimate. The smooth main term exceeds
the multiplicity sum over positive zeta zeros with ordinate below T by at most the full error
budget. -/
theorem leaf_rosser_lower_strict193 {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hfin : (zetaZerosPos T).Finite) :
    (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8) -
        (∑ ρ ∈ hfin.toFinset.filter (fun ρ => ρ.im < T), (zetaMult ρ : ℝ)) ≤
      0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 := by
  have h := rosser_strict193 hT hfin
  have h₁ := (abs_le.mp h).1
  -- from `-E ≤ sum - main` we get `main - sum ≤ E`
  linarith

theorem rosser_strict193_split {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hfin : (zetaZerosPos T).Finite) :
    |(∑ ρ ∈ hfin.toFinset.filter (fun ρ => ρ.im < T), (zetaMult ρ : ℝ)) -
        (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) - T / (2 * Real.pi) + 7 / 8)|
      ≤ 0.137 * Real.log T + 0.443 * Real.log (Real.log T) + 1.588 := by
  have hu := leaf_rosser_upper_strict193 hT hfin
  have hl := leaf_rosser_lower_strict193 hT hfin
  exact abs_le.mpr ⟨by linarith, hu⟩

end LeanLab.DERZ1997.Decomp1529a
