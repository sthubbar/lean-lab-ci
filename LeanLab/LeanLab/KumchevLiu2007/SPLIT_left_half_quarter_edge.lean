import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_quarters
/-
Kumchev and Liu 2007, P0088, page 5 hypothesis (A2.3) and page 15, the edge of the
window. The sum of (A2.3) runs over m in I2 = [Y^(1/2)/2, Y^(1/2)) of display (5), so for
t within H/4 of Y the window t < m^2 <= t + H/4 is cut at m^2 < Y. Page 15 applies
Lemma 3.4 of page 11 with x = Y, y = H and does not treat this cut; the LEAF below is the
cut piece over [Y - H/4, Y]. burst-20261212 S1. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 5 hypothesis (A2.3) with the sum over m in I2 of display (5), on the
edge t in [Y - H/4, Y] where the square window m^2 < Y cuts the short sum, with y = H/4,
Y/4 < H < Y. The paper's page 15 argument applies page 11 Lemma 3.4, whose proof on pages 11
and 12 runs through display 42 with g_t the indicator of (t^(1/2), (t + y)^(1/2)]; here g_t is
the indicator of (t^(1/2), min ((t + y)^(1/2), Y^(1/2))). The trivial count gives only
H^2 without the log saving, so cancellation in the cut sum is needed. Class HARD. -/
theorem quarter_piece_edge (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε / 4 < H → H < windowY X ε →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ s in (windowY X ε - H / 4)..(windowY X ε),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => s < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ s + H / 4),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  sorry

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit
