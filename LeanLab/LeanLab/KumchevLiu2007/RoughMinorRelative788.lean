/-
P0088 page 7 hypothesis A2.3 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.RoughFirstRelative788
import LeanLab.KumchevLiu2007.RoughSecondRelative788
import LeanLab.KumchevLiu2007.DQRoughBlockBulkDecisions
import LeanLab.KumchevLiu2007.SPLIT_leaf_first_sum_F2085
import LeanLab.KumchevLiu2007.SPLIT_leaf_second_sum_F2085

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

namespace LeanLab.KumchevLiu2007.F2085

open Real Complex MeasureTheory Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. P0088 page 7 hypothesis A2.3 for the rough weight lambda_0,
as established on page 15 after display 52 by Lemma 3.4 of page 11.
For every positive A there are B0, and for B above B0, epsilon positive,
eta positive, constants C and threshold X0 such that for X above X0,
windowY X epsilon to the power 2/3 plus eta at most H at most windowY X epsilon
over log X to the A, and alpha outside the major arcs, the integral of the
squared norm of the rough short sum over the block from windowY/4 to windowY
is at most C times H squared over log X to the A. This is the analytic heart
of the paper's Lemma 3.4 applied to the two sums of display 52. -/
theorem rough_a23_hyp_F2085 : ∀ A : ℝ, 0 < A → ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
    ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε / Real.log X ^ A →
        ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
        (∫ t in (windowY X ε / 4)..windowY X ε,
          ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact BlockSplit628.rough_a23_hyp_relative_clean

/-- Assembly. The exact statement of `F2085.rough_a23_hyp_F2085`, from the two
leaves above, with no sorry of its own. Off the major arcs Dirichlet's theorem
gives display 41; if z0 is at most z1 the first leaf applies with z = z0,
otherwise display 52 and the difference bound combine the two leaves. -/
theorem rough_a23_hyp_F2085_split : ∀ A : ℝ, 0 < A → ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
    ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) ≤ H → H ≤ windowY X ε / Real.log X ^ A →
        ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
        (∫ t in (windowY X ε / 4)..windowY X ε,
          ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  exact rough_a23_hyp_F2085

/-- The split statement is character for character the sealed leaf. -/
example : type_of% @rough_a23_hyp_F2085 := rough_a23_hyp_F2085_split

/-- Assembly. The exact statement of Task628.rough_block_bulk, proved from
the three leaves above with no sorry of its own. The proof picks B0 large
enough so that 4B is at least A plus 2, handles the epsilon at most 7/18
case via the analytic leaf and the two margin leaves, and the case epsilon
above 7/18 is vacuous because the block range is empty. -/
theorem rough_block_bulk_F2085 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
        (∫ t in (windowY X ε / 4)..windowY X ε,
          ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ (A + 2) := by
  have hA2 : 0 < A + 2 := by linarith
  obtain ⟨B0, hB0, hb⟩ := rough_a23_hyp_F2085 (A + 2) hA2
  refine ⟨max B0 ((A + 2) / 4), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε
  have hAB : A + 2 ≤ 4 * B := by
    have := le_trans (le_max_right B0 ((A + 2) / 4)) hB
    linarith
  by_cases hε7 : ε ≤ 7 / 18
  · obtain ⟨C, X0, hC, hX0, hk⟩ :=
      hb B ((le_max_left _ _).trans hB) ε hε hε7 (ε / 4) (by positivity)
    obtain ⟨X1, hX1, hm⟩ := lower_margin_F2085 B ε hε hε7
    refine ⟨C, max X0 X1, hC, hX0.trans (le_max_left _ _), ?_⟩
    intro X H hX hlo hhi α hα
    have hx0 : X0 ≤ X := (le_max_left _ _).trans hX
    have hx1 : X1 ≤ X := (le_max_right _ _).trans hX
    have hX3 : 3 ≤ X := hX1.trans hx1
    have hY : 0 ≤ windowY X ε := (Real.rpow_pos_of_pos (by linarith) _).le
    have hupper : H ≤ windowY X ε / Real.log X ^ (A + 2) :=
      hhi.trans (upper_margin_F2085 hX3 hY hAB)
    have hlower : windowY X ε ^ (2 / 3 + ε / 4) ≤ H := (hm X hx1).trans hlo
    exact hk X H hx0 hlower hupper α hα
  · refine ⟨1, 3, one_pos, by norm_num, ?_⟩
    intro X H hX hlo hhi α hα
    exfalso
    have hX1 : 1 < X := by linarith
    have hL : 0 < Real.log X := Real.log_pos hX1
    have hk : 0 < (Real.log X ^ B) ^ (-4 : ℤ) := zpow_pos (Real.rpow_pos_of_pos hL B) _
    have hlt : windowY X ε < X ^ (7 / 18 + ε) := by
      unfold windowY
      exact Real.rpow_lt_rpow_of_exponent_lt hX1 (by linarith)
    have := mul_lt_mul_of_pos_right hlt hk
    linarith

/-- The split statement is character for character the parent leaf. -/
example : type_of% @leaf_first_sum_F2085 := leaf_first_sum_F2085_split

/-- The split statement is character for character the parent leaf. -/
example : type_of% @leaf_second_sum_F2085 := leaf_second_sum_F2085_split

end LeanLab.KumchevLiu2007.F2085
