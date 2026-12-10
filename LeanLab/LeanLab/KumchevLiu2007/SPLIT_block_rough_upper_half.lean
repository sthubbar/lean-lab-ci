/-
Kumchev and Liu 2007, arXiv 0801.0130, P0088 page 11 Lemma 3.4 and page 15 display 52.
DQ Q13, lean 20261210T1126Z-17963-lean: the proof now uses block_rough_upper_half_corrected,
the chain through upper_half_type_one_corrected, in place of the false leaf upper_half_type_one.
The statement is unchanged. NOT BUILT.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_window_integral_le
import LeanLab.KumchevLiu2007.SPLIT_block_rough_upper_half_corrected
import LeanLab.KumchevLiu2007.SPLIT_upper_half_window_parameters

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 and page 15 display 52.
This is the first sum with coefficient supported at one and a cutoff above two.
Use x = Y / 2 and the interval from Y / 2 to Y minus H. The square window is retained.
Proved from block_rough_upper_half_corrected, the same statement, so it no longer rests on the false
upper_half_type_one: the hypotheses z at least 2 and z at most y over the square root of x over log x
to the 2 B give y at least the square root of x times log x to the B, the range of
upper_half_type_one_corrected. CONDITIONAL ON type_one_offdiagonal and upper_half_type_two. -/
theorem block_rough_upper_half (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact block_rough_upper_half_corrected A hA

end LeanLab.KumchevLiu2007.BlockSplit628
