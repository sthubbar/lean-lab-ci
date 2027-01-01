/-
Split of the middle block length regime for the termB residue mean square.

The regime sqrt Y P^4 <= H < Y^(3/4) P^(-4) is divided at H = Y^(2/3).
The two pieces are separate mean square estimates on subranges of the block
length, and the assembly combines them by a case split on H.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_P11_termB_residue_mean_square

namespace LeanLab.KumchevLiu2007.P11

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628 Task768e
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Mean square estimate on the lower part of the middle block length
regime, where sqrt Y P^4 <= H and H < Y^(2/3). This is the piece below the
dividing scale in the intermediate regime. -/
theorem leaf_P11_termB_residue_middle_lower_scale_k7q2 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 : ℝ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: Mean square estimate on the upper part of the middle block length
regime, where Y^(2/3) <= H and H < Y^(3/4) P^(-4). This is the piece above
the dividing scale in the intermediate regime. -/
theorem leaf_P11_termB_residue_middle_upper_scale_k7q2 (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          windowY X ε ^ (2 / 3 : ℝ) ≤ H →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly of the middle block length mean square estimate from the two
subrange estimates, by a case split on H at Y^(2/3). -/
theorem leaf_P11_termB_residue_middle_scale_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H →
          H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, h1⟩ := leaf_P11_termB_residue_middle_lower_scale_k7q2 A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_P11_termB_residue_middle_upper_scale_k7q2 A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, ?_⟩
  intro B hB ε hlo hhi
  have hB1' : B1 ≤ B := (le_max_left B1 B2).trans hB
  have hB2' : B2 ≤ B := (le_max_right B1 B2).trans hB
  obtain ⟨η1, hη1, C1, X1, hC1, hX1, h1⟩ := h1 B hB1' ε hlo hhi
  obtain ⟨η2, hη2, C2, X2, hC2, hX2, h2⟩ := h2 B hB2' ε hlo hhi
  refine ⟨min η1 η2, lt_min hη1 hη2, max C1 C2, max X1 X2,
    lt_max_of_lt_left hC1, le_trans hX1 (le_max_left X1 X2), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hsqrt hmid
  have hX1' : X1 ≤ X := (le_max_left X1 X2).trans hX
  have hX2' : X2 ≤ X := (le_max_right X1 X2).trans hX
  have hXpos : 0 < X := by linarith [hX1, le_trans hX1 hX1']
  have hX1r : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1r (by linarith)
  have hYpos : 0 < windowY X ε := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hθ1 : H < windowY X ε ^ (2 / 3 + η1) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
      (by linarith [min_le_left η1 η2]))
  have hθ2 : H < windowY X ε ^ (2 / 3 + η2) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1
      (by linarith [min_le_right η1 η2]))
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hXpos (1 - ε)).trans hlow
  have hcoef : 0 ≤ H * windowY X ε / Real.log X ^ (3 * A) := by
    have hden : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
    positivity
  have hscale : ∀ Ci : ℝ, Ci ≤ max C1 C2 →
      Ci * H * windowY X ε / Real.log X ^ (3 * A) ≤
        max C1 C2 * H * windowY X ε / Real.log X ^ (3 * A) := by
    intro Ci hCi
    calc Ci * H * windowY X ε / Real.log X ^ (3 * A)
        = Ci * (H * windowY X ε / Real.log X ^ (3 * A)) := by ring
      _ ≤ max C1 C2 * (H * windowY X ε / Real.log X ^ (3 * A)) :=
          mul_le_mul_of_nonneg_right hCi hcoef
      _ = max C1 C2 * H * windowY X ε / Real.log X ^ (3 * A) := by ring
  by_cases hsplit : H < windowY X ε ^ (2 / 3 : ℝ)
  · exact (h1 X H hX1' hlow hHX hHY hH718 hshort hθ1 hsqrt hmid hsplit).trans
      (hscale C1 (le_max_left C1 C2))
  · have hge : windowY X ε ^ (2 / 3 : ℝ) ≤ H := not_lt.mp hsplit
    exact (h2 X H hX2' hlow hHX hHY hH718 hshort hθ2 hsqrt hmid hge).trans
      (hscale C2 (le_max_right C1 C2))

end LeanLab.KumchevLiu2007.P11
