/-
P0088 page 7 hypothesis A2.3 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.RoughFirstRelative788
import LeanLab.KumchevLiu2007.RoughSecondRelative788
import LeanLab.KumchevLiu2007.DQRoughBlockBulkDecisions

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators

/-- P0088 page 7 hypothesis A2.3 and page 15 display 52. The two rough
sums establish the minor arc estimate on the relative clipped range. -/
theorem rough_a23_hyp_relative_clean : DQRoughBlockBulk.RoughA23Hyp := by
  intro A hA
  obtain ⟨B1, hB1, h1⟩ := lemma34_first_sum_F2085_clean A hA
  obtain ⟨B2, hB2, h2⟩ := lemma34_second_sum_F2085_clean A hA
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, fun B hB ε hε hε' η hη => ?_⟩
  have hBpos : 0 < B := (lt_max_of_lt_left hB1).trans_le hB
  obtain ⟨C1, X1, hC1, hX1, k1⟩ := h1 B ((le_max_left _ _).trans hB) ε hε hε' η hη
  obtain ⟨C2, X2, hC2, hX2, k2⟩ := h2 B ((le_max_right _ _).trans hB) ε hε hε' η hη
  obtain ⟨X3, hX3, k3⟩ := F2085.display52_identity_eta B ε η hBpos hε hη.le
  obtain ⟨X4, hX4, k4⟩ := F2085.logPower_le_H_F2085 B ε η hε hη
  refine ⟨2 * C1 + 2 * C2, max X1 (max X2 (max X3 X4)), by positivity,
    hX1.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHX α hα
  have hXa : X1 ≤ X := (le_max_left _ _).trans hX
  have hXb : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hXc : X3 ≤ X :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hXd : X4 ≤ X :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX2' : 2 ≤ X := hX1.trans hXa
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY : 0 < windowY X ε := by
    unfold windowY
    exact Real.rpow_pos_of_pos (by linarith) _
  have hq : 0 ≤ H ^ 2 / Real.log X ^ A := by positivity
  obtain ⟨q, a, hcop, hqP, hqQ, hclose⟩ :=
    Eq33RouteD.minor_arc_dirichlet (Real.rpow_pos_of_pos hL B) (k4 X H hXd hH) hα
  have e1 := k1 X H hXa hH hHX α q a hcop hqP hqQ hclose
  have e2 := k2 X H hXb hH hHX α q a hcop hqP hqQ hclose
  unfold roughShortSum
  by_cases hz : windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤
      windowY X ε ^ (1 / 6 + η / 2)
  · refine (e1 _ hz).trans ?_
    have hr : C1 * H ^ 2 / Real.log X ^ A = C1 * (H ^ 2 / Real.log X ^ A) := by ring
    have hr' : (2 * C1 + 2 * C2) * H ^ 2 / Real.log X ^ A =
        (2 * C1 + 2 * C2) * (H ^ 2 / Real.log X ^ A) := by ring
    rw [hr, hr']
    exact mul_le_mul_of_nonneg_right (by linarith) hq
  · have hid := k3 X hXc (not_le.mp hz).le
    refine (Eq33RouteD.short_sum_sub_mean_square_le (squareWindow (windowY X ε)) _ _ _
      (fun m : ℕ => (fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
      H _ _ _ _ (by linarith) hid (e1 _ le_rfl) e2).trans ?_
    apply le_of_eq
    ring

end LeanLab.KumchevLiu2007.BlockSplit628
