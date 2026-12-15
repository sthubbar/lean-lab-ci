/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.BlockMajorModels628
import LeanLab.KumchevLiu2007.SPLIT_prime_short_interval_character

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 6 displays 25 and 26.
Bound the integral of the prime discrepancy times the square model on the
inner major arcs. The short interval principal and nonprincipal prime
character estimates enter only in this prime discrepancy.
OPEN. lclose 2026-12-14: the former body derived False from the sorry of the
FALSE statement Task556a.prime_short_interval_character and its refutation
prime_short_interval_character_universal_fails; that is not a proof and is
removed. Live route: Prep1121KLMajor.bound26 gives display 26 from the
corrected hypothesis Prep1121KLMajor.A12Corr, chi on the weight only, proved
as Split1122A12Corr.a12Corr from the LEAF thetaChi_short. -/
theorem block_inner_prime_correction :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  sorry

end LeanLab.KumchevLiu2007.BlockSplit628
