/-
KumchevLiu2007: split of the termB residue mean square leaf on the
shorter residue below the written theta2 range, display 20.

The mean square bound on the residue range is split at two scales of the
block length H: below the square root scale times the fourth power of the
logarithmic model parameter, where the Cauchy route of display 16 gives no
saving; between that scale and the three quarters scale times the inverse
fourth power of the log parameter; and above that three quarters scale. Each piece is an estimate strictly weaker than the whole range
and the assembly combines the three pieces by a case split on H.
-/
import LeanLab.KumchevLiu2007.SPLIT_P11_lowH_major

namespace LeanLab.KumchevLiu2007.P11

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a BlockSplit628 Task768e
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: display 20 mean square on the residue range when the block length H
is below the square root scale times the fourth power of the logarithmic model
parameter. This is the lower regime where the Cauchy route of display 16 has
no saving. -/
theorem leaf_P11_termB_residue_below_sqrt_scale (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: display 20 mean square on the residue range when the block length H
is at least the square root scale times the fourth power of the logarithmic
model parameter and below the three quarters scale times the inverse fourth power of the
log parameter. This is the intermediate regime above the Cauchy failing
scale and below the three quarters scale. -/
theorem leaf_P11_termB_residue_middle_scale (A : ℝ) (hA : 2 ≤ A) :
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
  sorry

/-- LEAF: display 20 mean square on the residue range when the block length H
is at least the three quarters scale times the inverse fourth power of the
log parameter. This is the upper regime where the block length reaches that
adjusted scale. -/
theorem leaf_P11_termB_residue_above_theta_scale (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly of the termB residue mean square from the three block length
regimes below, between and above the two scales, by a case split on H. -/
theorem leaf_P11_termB_residue_mean_square_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, h1⟩ := leaf_P11_termB_residue_below_sqrt_scale A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_P11_termB_residue_middle_scale A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_P11_termB_residue_above_theta_scale A hA
  refine ⟨max (max B1 B2) B3,
    lt_of_lt_of_le hB1 (le_trans (le_max_left B1 B2) (le_max_left (max B1 B2) B3)), ?_⟩
  intro B hB ε hlo hhi
  have hB1' : B1 ≤ B :=
    le_trans (le_trans (le_max_left B1 B2) (le_max_left (max B1 B2) B3)) hB
  have hB2' : B2 ≤ B :=
    le_trans (le_trans (le_max_right B1 B2) (le_max_left (max B1 B2) B3)) hB
  have hB3' : B3 ≤ B := le_trans (le_max_right (max B1 B2) B3) hB
  obtain ⟨η1, hη1, C1, X1, hC1, hX1, h1⟩ := h1 B hB1' ε hlo hhi
  obtain ⟨η2, hη2, C2, X2, hC2, hX2, h2⟩ := h2 B hB2' ε hlo hhi
  obtain ⟨η3, hη3, C3, X3, hC3, hX3, h3⟩ := h3 B hB3' ε hlo hhi
  refine ⟨min (min η1 η2) η3,
    lt_min (lt_min hη1 hη2) hη3,
    max (max C1 C2) C3,
    max (max X1 X2) X3,
    lt_of_lt_of_le hC1 (le_trans (le_max_left C1 C2) (le_max_left (max C1 C2) C3)),
    le_trans hX1 (le_trans (le_max_left X1 X2) (le_max_left (max X1 X2) X3)), ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ
  have hx1 : X1 ≤ X :=
    le_trans (le_trans (le_max_left X1 X2) (le_max_left (max X1 X2) X3)) hX
  have hx2 : X2 ≤ X :=
    le_trans (le_trans (le_max_right X1 X2) (le_max_left (max X1 X2) X3)) hX
  have hx3 : X3 ≤ X := le_trans (le_max_right (max X1 X2) X3) hX
  have hC1le : C1 ≤ max (max C1 C2) C3 :=
    le_trans (le_max_left C1 C2) (le_max_left (max C1 C2) C3)
  have hC2le : C2 ≤ max (max C1 C2) C3 :=
    le_trans (le_max_right C1 C2) (le_max_left (max C1 C2) C3)
  have hC3le : C3 ≤ max (max C1 C2) C3 := le_max_right (max C1 C2) C3
  have hXge2 : 2 ≤ X := le_trans hX1 (le_trans (le_max_left X1 X2) (le_trans (le_max_left (max X1 X2) X3) hX))
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1' (by linarith)
  have hHpos : 0 < H := (Real.rpow_pos_of_pos hXpos (1 - ε)).trans hlow
  have hYpos : 0 < windowY X ε := by linarith
  have hden : 0 < Real.log X ^ (3 * A) := Real.rpow_pos_of_pos hLpos _
  have hcoef : 0 ≤ H * windowY X ε / Real.log X ^ (3 * A) := by positivity
  have hη1le : min (min η1 η2) η3 ≤ η1 :=
    le_trans (min_le_left (min η1 η2) η3) (min_le_left η1 η2)
  have hη2le : min (min η1 η2) η3 ≤ η2 :=
    le_trans (min_le_left (min η1 η2) η3) (min_le_right η1 η2)
  have hη3le : min (min η1 η2) η3 ≤ η3 := min_le_right (min η1 η2) η3
  have hθ1 : H < windowY X ε ^ (2 / 3 + η1) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hθ2 : H < windowY X ε ^ (2 / 3 + η2) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hθ3 : H < windowY X ε ^ (2 / 3 + η3) :=
    hθ.trans_le (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
  have hscale : ∀ Ci : ℝ, Ci ≤ max (max C1 C2) C3 →
      Ci * H * windowY X ε / Real.log X ^ (3 * A) ≤
        max (max C1 C2) C3 * H * windowY X ε / Real.log X ^ (3 * A) := by
    intro Ci hCi
    calc Ci * H * windowY X ε / Real.log X ^ (3 * A)
        = Ci * (H * windowY X ε / Real.log X ^ (3 * A)) := by ring
      _ ≤ max (max C1 C2) C3 * (H * windowY X ε / Real.log X ^ (3 * A)) :=
          mul_le_mul_of_nonneg_right hCi hcoef
      _ = max (max C1 C2) C3 * H * windowY X ε / Real.log X ^ (3 * A) := by ring
  by_cases hbelow : H < Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ)
  · exact (h1 X H hx1 hlow hHX hHY hH718 hshort hθ1 hbelow).trans (hscale C1 hC1le)
  · have hRle : Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (4 : ℕ) ≤ H :=
      not_lt.mp hbelow
    by_cases hmid : H < windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ)
    · exact (h2 X H hx2 hlow hHX hHY hH718 hshort hθ2 hRle hmid).trans (hscale C2 hC2le)
    · have hMle : windowY X ε ^ (3 / 4 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H :=
        not_lt.mp hmid
      exact (h3 X H hx3 hlow hHX hHY hH718 hshort hθ3 hMle).trans (hscale C3 hC3le)

end LeanLab.KumchevLiu2007.P11

#print axioms LeanLab.KumchevLiu2007.P11.leaf_P11_termB_residue_mean_square_split
