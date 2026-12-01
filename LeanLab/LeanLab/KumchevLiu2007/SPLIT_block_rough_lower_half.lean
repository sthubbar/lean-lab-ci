/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.Split1122KLFirstRoughHalves

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- REDUCED by this chat to the in-tree split S43 0149 of burst-20261122: this
statement is identical, term for term, to
`Split1122KLFirstRoughHalves.block_rough_left_half`, which that file proves by
`block_rough_left_half_of_lemma34` then `lemma34_unit_coefficient` then
`Prep1122KLLemma34Cases.lemma34_unit_of_cases`, with no sorry of its own.
Formerly a leaf, class MEDIUM. P0088 page 11 Lemma 3.4 and page 15 display 52:
the first sum with coefficient supported at one and a cutoff above two, taken
with x = Y / 4 on the interval from Y / 4 to Y / 2, retaining the square window
at the upper end. The inherited input is the three case leaves of
`Prep1122KLLemma34Cases` (cased by the size of D), which are Lemma 3.1, Lemma 3.2
and Lemma 3.3 of Kumchev's reference 14, cited left with the proof omitted in the
paper, so the axioms of this leaf carry `sorryAx` through that chain. -/
theorem block_rough_lower_half (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in windowY X ε / 4..windowY X ε / 2,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A :=
  Split1122KLFirstRoughHalves.block_rough_left_half A hA

end LeanLab.KumchevLiu2007.BlockSplit628
