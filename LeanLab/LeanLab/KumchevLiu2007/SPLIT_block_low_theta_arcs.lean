/-
Kumchev and Liu 2007, P0088. The low theta2 block LEAF
Task768b.leaf_block_mean_square_low_theta, page 8 Proposition 1 display 33
on blocks of length from Y ^ (2/3 + eta) P ^ (-4) to below
X ^ (7/18 + eps) P ^ (-4), split as the proof of Proposition 1 on pages 7
and 8 splits it: the major arc display 28 and the minor arc hypothesis A2.3,
checked on page 15 by Lemma 3.4 for theta2 at least 2/3 plus epsilon.
The assembly is the proof of Task628.weighted_block_mean_square with the
block length bounds of the low slice.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs_leaves
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768c

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. P0088 page 7 display 28 on the low theta2 block. Class HARD.
The short interval character inputs A1.2 and A2.2 are cited on page 15
with theta1 and theta2 above seven twelfths. The conditional major arc
reduction in Task800 uses the square mean square before display 20 and
the prime correction in display 26.
CONDITIONAL ON the four cited open term estimates
Task768e.leaf_termA_low_theta through Task768e.leaf_termD_low_theta.
The proved low block assembly uses the positive length decomposition.
It does not use the refuted Task556a.prime_short_interval_character or its
refutation to derive False. The corrected character inputs for a finer
route are Prep1121KLMajor.A12Corr and A22Corr. -/
theorem leaf_major_arc_block_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ n : ℕ, ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
            C * windowY X ε / Real.log X ^ A := by
  exact Task768e.major_arc_block_low_theta_of_terms A hA

/-- P0088 pages 7, 8 and 15, hypothesis A2.3 and display 52.
The independent auxiliary cutoff satisfies the power margin in Lemma 3.4.
The two rough energies and the initial interval give the sealed estimate. -/
theorem leaf_rough_block_energy_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          ((∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) +
            ∫ t in (windowY X ε / 4)..windowY X ε,
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ (A + 2) := by
  exact Task800.rough_block_energy_low_theta_from_display52 A hA

/-- Page 4 parameters: Y ^ (2/3 + eta) is X ^ (7/18 + eps') with
eps' = eps/3 + eta (7/12 + eps/2). -/
theorem windowY_theta_eq (X ε η : ℝ) (hX : 0 ≤ X) :
    windowY X ε ^ (2 / 3 + η) = X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
  unfold windowY
  rw [← Real.rpow_mul hX]
  congr 1
  ring

/-- Pages 4 and 6 in the low slice: eventually every admissible block has
length at least 2, and Y is between 1 and X when eps is at most 5/6. -/
theorem low_block_parameters (B ε η : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hε56 : ε ≤ 5 / 6)
    (hη : 0 < η) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      2 ≤ H ∧ 1 ≤ windowY X ε ∧ windowY X ε ≤ X ∧ H ≤ X := by
  have hε' : 0 < ε / 3 + η * (7 / 12 + ε / 2) := by positivity
  obtain ⟨X0, hX0, hl⟩ := block_length_eventually B (ε / 3 + η * (7 / 12 + ε / 2)) hε'
  refine ⟨X0, hX0, ?_⟩
  intro X H hX hlo hhi
  have hX3 : 3 ≤ X := hX0.trans hX
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB
  have hp : 0 < (Real.log X ^ B) ^ (-4 : ℤ) := zpow_pos (by linarith) _
  have hp1 : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP1 (by norm_num))
  have hH2 : 2 ≤ H := hl X H hX (by rwa [← windowY_theta_eq X ε η hXpos.le])
  have hY1 : 1 ≤ windowY X ε := by
    unfold windowY
    exact Real.one_le_rpow hX1 (by linarith)
  have hYX : windowY X ε ≤ X := by
    unfold windowY
    calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one X
  have hHY : H ≤ windowY X ε := by
    have : windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) ≤ windowY X ε * 1 :=
      mul_le_mul_of_nonneg_left hp1 (by linarith)
    linarith
  exact ⟨hH2, hY1, hYX, hHY.trans hYX⟩

/-- P0088 page 8 display 33 on the blocks of the low theta2 slice, from the
major arc LEAF and the A2.3 LEAF above, by the proof of
Task628.weighted_block_mean_square. Exact twin of
Task768b.leaf_block_mean_square_low_theta. CONDITIONAL ON the four cited
open Task768e term estimates through leaf_major_arc_block_low_theta. -/
theorem block_mean_square_low_theta_of_arcs (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X X' H : ℝ,
          X0 ≤ X → X ≤ X' → X' ≤ X + windowY X ε →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          (∑ n ∈ intervalNumbers X' H, err53 X ε B n ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ A := by
  obtain ⟨B1, hB1, hm⟩ := leaf_major_arc_block_low_theta A hA
  obtain ⟨B2, hB2, he⟩ := leaf_rough_block_energy_low_theta A hA
  refine ⟨max B1 B2, hB1.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε56 η hη
  have hBpos : 0 < B := hB1.trans_le ((le_max_left _ _).trans hB)
  obtain ⟨C1, X1, hC1, hX1, hm⟩ := hm B ((le_max_left _ _).trans hB) ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, hX2, he⟩ := he B ((le_max_right _ _).trans hB) ε hε hε56 η hη
  obtain ⟨X3, hX3, hl⟩ := low_block_parameters B ε η hBpos.le hε hε56 hη
  refine ⟨4 * C1 + 128 * π ^ 2 * C2, max (max X1 X2) X3, by positivity,
    hX1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro X X' H hX hXX' _hX' hlo hmid hhi
  have hx1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hx2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hx3 : X3 ≤ X := (le_max_right _ _).trans hX
  have hX3' : 3 ≤ X := hX3.trans hx3
  have hX'0 : 0 ≤ X' := by linarith
  obtain ⟨hH2, hY1, hYX, hHX⟩ := hl X H hx3 hlo hhi
  have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hc : ((intervalNumbers X' H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hX'0]
    exact Task506aTask271a.interval_card_le hX'0 (by linarith)
  have hmajor : (∑ n ∈ intervalNumbers X' H,
      ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
        2 * C1 * H * windowY X ε / Real.log X ^ A := by
    calc
      _ ≤ ∑ _n ∈ intervalNumbers X' H, C1 * windowY X ε / Real.log X ^ A :=
        Finset.sum_le_sum fun n _ => hm X H hx1 hlo hmid hhi n
      _ = ((intervalNumbers X' H).card : ℝ) *
          (C1 * windowY X ε / Real.log X ^ A) := by simp
      _ ≤ (2 * H) * (C1 * windowY X ε / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have hminor := minor_block_of_complete_energy hX3' hX'0 (by linarith) hY1 hH2 hHX
    hC2.le (he X H hx2 hlo hmid hhi)
  have hs := Task506aTask129b.mean_square_add (intervalNumbers X' H)
    (majorError X (windowY X ε) H (Real.log X ^ B))
    (minorCoefficient X (windowY X ε) H (Real.log X ^ B))
  have herr : ∀ n, err53 X ε B n =
      ‖majorError X (windowY X ε) H (Real.log X ^ B) n +
        minorCoefficient X (windowY X ε) H (Real.log X ^ B) n‖ := by
    intro n
    unfold err53
    rw [Task556b.error_eq_major_add_minor X ε B H n]
  simp_rw [herr]
  calc _ ≤ _ := hs
    _ ≤ 2 * (2 * C1 * H * windowY X ε / Real.log X ^ A) +
        2 * (64 * π ^ 2 * C2 * H * windowY X ε / Real.log X ^ A) := by
      linarith
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768c

#print axioms LeanLab.KumchevLiu2007.Task768c.windowY_theta_eq
#print axioms LeanLab.KumchevLiu2007.Task768c.leaf_major_arc_block_low_theta
#print axioms LeanLab.KumchevLiu2007.Task768c.low_block_parameters
#print axioms LeanLab.KumchevLiu2007.Task768c.block_mean_square_low_theta_of_arcs
