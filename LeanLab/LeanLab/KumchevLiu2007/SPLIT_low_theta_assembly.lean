/-
Kumchev and Liu 2007, P0088. The low theta2 major arc block bound of page 7 display 28
squared, assembled from the split files of the four terms.

Task768e.major_arc_block_low_theta_of_terms assembles display 28 from the four term LEAFs
of SPLIT_major_arc_low_theta_terms.lean. This file repeats that assembly with the term
bounds taken from the split files: termA from SPLIT_low_theta_termA and
SPLIT_low_theta_termA_edge, termB from SPLIT_low_theta_termB, termC from
SPLIT_low_theta_termC and termD from SPLIT_low_theta_termD. It has no sorry of its own.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termA_edge
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termB
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termC
import LeanLab.KumchevLiu2007.SPLIT_low_theta_termD

namespace LeanLab.KumchevLiu2007.Task768g

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 7 display 28 squared on the blocks of the low theta2 slice,
from the four term theorems of the split files, by the proof of Task628.major_arc_block.
Same statement as Task768e.major_arc_block_low_theta_of_terms, and it depends only on the
LEAFs left in the split files and not on the four original term LEAFs. -/
theorem major_arc_block_low_theta_of_split (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ n : ℕ, ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
            C * windowY X ε / Real.log X ^ A := by
  refine ⟨2 * A + 1, by linarith, ?_⟩
  intro B hB ε hε hε56 η hη
  have hBpos : 0 < B := by linarith
  obtain ⟨C1, X1, hC1, h27⟩ := Task768f.termA_low_theta_full B hBpos ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, h20⟩ := Task768b.termB_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C3, X3, hC3, h24⟩ := Task768k.termC_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C4, X4, hC4, h26⟩ := Task768d.termD_low_theta B hBpos ε hε hε56 η hη
  set K := C1 + C2 + C3 + C4 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K ^ 2, max (max X1 (max X2 X3)) (max X4 3), by positivity,
    le_trans (by norm_num) (le_max_right _ _ |>.trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hmid hhi n
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX3 : X3 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX4 : X4 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX5 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  set Y := windowY X ε with hY
  set L := Real.log X with hLdef
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX5
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYnn : 0 ≤ Y := hYpos.le
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hYpos _)
    (zpow_pos (Real.rpow_pos_of_pos hLpos _) _)) hlo
  set E := ‖majorError X Y H (L ^ B) n‖ with hE
  set R := (L ^ B) ^ (-(1 / 4 : ℝ)) with hR
  have hsplit : majorError X Y H (L ^ B) n =
      (termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)) +
        termB X Y H (L ^ B) n + termC X Y H (L ^ B) n + termD X Y H (L ^ B) n := by
    exact Task768e.major_error_decomposition_pos hX5 hBpos hHpos hhi n
  have hbound : E ≤ K * Real.sqrt Y * R := by
    rw [hE, hsplit]
    have a1 := h27 X H hX1 hlo hmid hhi n
    have a2 := h20 X H hX2 hlo hmid hhi n
    have a3 := h24 X H hX3 hlo hmid hhi n
    have a4 := (inner_prime_correction_norm_le X Y H (L ^ B) n).trans
      (h26 X H hX4 hlo hmid hhi)
    calc _ ≤ ‖termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)‖ +
          ‖termB X Y H (L ^ B) n‖ + ‖termC X Y H (L ^ B) n‖ + ‖termD X Y H (L ^ B) n‖ :=
            norm_add₄_le
      _ ≤ C1 * Real.sqrt Y * R + C2 * Real.sqrt Y * R + C3 * Real.sqrt Y * R +
          C4 * Real.sqrt Y * R := by gcongr
      _ = K * Real.sqrt Y * R := by rw [hK]; ring
  have hRsq : R ^ 2 ≤ L ^ (-A) := by
    have h1 : R = L ^ (B * (-(1 / 4 : ℝ))) := by rw [hR, ← Real.rpow_mul hLpos.le]
    have h2 : R ^ 2 = L ^ (-(B / 2)) := by
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hEnn : 0 ≤ E := norm_nonneg _
  calc E ^ 2 ≤ (K * Real.sqrt Y * R) ^ 2 := pow_le_pow_left₀ hEnn hbound 2
    _ = K ^ 2 * Y * R ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hYnn]
    _ ≤ K ^ 2 * Y * L ^ (-A) := by gcongr
    _ = K ^ 2 * Y / L ^ A := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

end LeanLab.KumchevLiu2007.Task768g

#print axioms LeanLab.KumchevLiu2007.Task768g.major_arc_block_low_theta_of_split
