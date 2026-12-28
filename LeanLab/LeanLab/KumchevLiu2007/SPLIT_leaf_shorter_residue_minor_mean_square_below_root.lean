/-
Kumchev and Liu 2007, shorter residue minor arc mean square below the root
scale, leaf_shorter_residue_minor_mean_square_below_root.
The mean square on the range H below the square root window times the
logarithm power is split into three block length regimes: below the square
root window, between the square root window and one logarithm factor above it,
and from that one logarithm factor up to the logarithm power boundary. The
assembly combines the three regimes by a case split on H.
-/
import LeanLab.KumchevLiu2007.SPLIT_P12_lowH_minor

namespace LeanLab.KumchevLiu2007.Task768rP12

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: block length below the square root window scale. The minor arc mean
square inequality on the sub-range where H is strictly below the square root
of the window. This is the lower regime of the case split on H. -/
theorem leaf_shorter_residue_minor_mean_square_below_root_sub_sqrt (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) →
          H < Real.sqrt (windowY X ε) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- LEAF: block length between the square root window scale and one logarithm
factor above it. The minor arc mean square inequality on the sub-range where
the block length is at least the square root of the window and below the
square root of the window times one logarithm factor. This is the middle
regime of the case split on H. -/
theorem leaf_shorter_residue_minor_mean_square_below_root_sqrt_to_log (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) →
          Real.sqrt (windowY X ε) ≤ H →
          H < Real.sqrt (windowY X ε) * Real.log X →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B0, hB0, h⟩ := leaf_shorter_residue_minor_mean_square_below_root A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨η, hη, C, X0, hC, hX0, h⟩ := h B hB ε hlo hhi
  refine ⟨η, hη, C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hHX hHY hH718 hshort hθ hupper hroot hlog
  exact h X H hX hlow hHX hHY hH718 hshort hθ hupper

/-- LEAF: block length from one logarithm factor above the square root window
scale up to the logarithm power boundary. The minor arc mean square inequality
on the sub-range where the block length is at least the square root of the
window times one logarithm factor. This is the upper regime of the case split
on H. -/
theorem leaf_shorter_residue_minor_mean_square_below_root_log_to_power (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) →
          Real.sqrt (windowY X ε) * Real.log X ≤ H →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  sorry

/-- Assembly of leaf_shorter_residue_minor_mean_square_below_root from the
three block length regimes below the root logarithm power, by a case split on
the block length H. No sorry. -/
theorem leaf_shorter_residue_minor_mean_square_below_root_split (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 24 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          H < Real.sqrt (windowY X ε) * Real.log X ^ (3 * A) →
          (∑ n ∈ intervalNumbers X H,
            ‖minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  obtain ⟨B1, hB1, h1⟩ := leaf_shorter_residue_minor_mean_square_below_root_sub_sqrt A hA
  obtain ⟨B2, hB2, h2⟩ := leaf_shorter_residue_minor_mean_square_below_root_sqrt_to_log A hA
  obtain ⟨B3, hB3, h3⟩ := leaf_shorter_residue_minor_mean_square_below_root_log_to_power A hA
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
  intro X H hX hlow hHX hHY hH718 hshort hθ hupper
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
  have hXge2 : 2 ≤ X :=
    le_trans hX1 (le_trans (le_max_left X1 X2) (le_trans (le_max_left (max X1 X2) X3) hX))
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
  by_cases hbelow : H < Real.sqrt (windowY X ε)
  · exact (h1 X H hx1 hlow hHX hHY hH718 hshort hθ1 hupper hbelow).trans (hscale C1 hC1le)
  · have hrootle : Real.sqrt (windowY X ε) ≤ H := not_lt.mp hbelow
    by_cases hmid : H < Real.sqrt (windowY X ε) * Real.log X
    · exact (h2 X H hx2 hlow hHX hHY hH718 hshort hθ2 hupper hrootle hmid).trans
        (hscale C2 hC2le)
    · have hlogle : Real.sqrt (windowY X ε) * Real.log X ≤ H := not_lt.mp hmid
      exact (h3 X H hx3 hlow hHX hHY hH718 hshort hθ3 hupper hlogle).trans
        (hscale C3 hC3le)

end LeanLab.KumchevLiu2007.Task768rP12
