import LeanLab.HelfgottMajor.BookZeroTrudgian757
import LeanLab.HelfgottMajor.S16LargeCount
import LeanLab.HelfgottMajor.UpperWeightedTail748

/-!
The one sided zeta specialization of Helfgott Part IV page 431, Lemma 16.9.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroWindow757
open BookZeroS1127

/-- The one sided zeta bound with its endpoint term.
CONDITIONAL ON Ismail Theorem 1.1 for Table 1 row 2. -/
theorem zeta_weighted_tail_of_ismail
    (hS : ∀ t : ℝ, Real.exp 1 ≤ t →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.134791 * Real.log t + 0.159606 * Real.log (Real.log t) + 1.505817) :
    type_of% @S16LargeCount.lemma_16_9_one_sided_zeta := by
  intro χ T hT f hanti hnn hint
  exact upper_weighted_tail_of_zeta_count χ hT
    (fun t ht => zeta_362_363_first_of_ismail hS χ (by linarith)) f hanti hnn hint

end LeanLab.HelfgottMajor.BookZeroWindow757
