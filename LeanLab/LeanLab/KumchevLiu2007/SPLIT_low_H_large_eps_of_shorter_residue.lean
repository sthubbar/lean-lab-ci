/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.SPLIT_low_H_count_with_log_slack
import LeanLab.KumchevLiu2007.SPLIT_eventually_shortest_block_fits

namespace LeanLab.KumchevLiu2007.Task768

open Real Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 16 display 53. The sealed low H count
follows from the residue below the shortest block divided by four A
powers of log X.
CONDITIONAL ON the corrected block estimates and the unwritten residue
hshort. The latter has all the sealed length restrictions. -/
theorem low_H_large_eps_of_shorter_residue
    (hblock : type_of% @Task628.weighted_block_mean_square) (A : ℝ) (hA : 0 < A)
    (hshort :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 36 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      11 / 36 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
        H < X ^ (7 / 18 + ε) →
        (cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-A) < err53 X ε B n) X H : ℝ) ≤
          C * H / Real.log X ^ A := by
  obtain ⟨B1, hB1, hw⟩ := low_H_count_with_log_slack hblock hA hA.le
  obtain ⟨B2, hB2, hr⟩ := hshort
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hlo hhi
  obtain ⟨C1, X1, hC1, hX1, hw⟩ := hw B ((le_max_left _ _).trans hB) ε (by linarith)
  obtain ⟨C2, X2, hC2, hX2, hr⟩ := hr B ((le_max_right _ _).trans hB) ε hlo hhi
  obtain ⟨X3, hfit⟩ := Filter.eventually_atTop.mp (eventually_shortest_block_fits (B + A) ε)
  refine ⟨max C1 C2, max (max X1 X2) X3, hC1.trans_le (le_max_left _ _),
    hX1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X H hX hlow hHX hHY hhigh
  have hx1 := ((le_max_left X1 X2).trans (le_max_left _ X3)).trans hX
  have hx2 := ((le_max_right X1 X2).trans (le_max_left _ X3)).trans hX
  have hXpos : 1 < X := by linarith
  have hH := (Real.rpow_pos_of_pos (zero_lt_one.trans hXpos) _).trans hlow
  have hL := (Real.rpow_pos_of_pos (Real.log_pos hXpos) A).le
  by_cases h : X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) ≤ H
  · have hJ := hfit X ((le_max_right _ _).trans hX) (h.trans hHY)
    exact (hw X H hx1 hJ h hHY).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hL)
  · exact (hr X H hx2 hlow hHX hHY hhigh (lt_of_not_ge h)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le) hL)

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_large_eps_of_shorter_residue
