/-
Kumchev and Liu 2007, P0088. The low theta2 A2.3 LEAF
Task768c.leaf_rough_block_energy_low_theta split as Task628.rough_block_energy
splits: the initial interval from Y/4 - H to Y/4, proved by the trivial bound
of BlockInputs628.block_initial_energy once the block is longer than the
square root of Y, and the bulk integral from Y/4 to Y, which is hypothesis
A2.3 of page 7 as the paper writes it, verified on page 15 by Lemma 3.4.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Block628
import LeanLab.KumchevLiu2007.SPLIT_rough_bulk_low_theta_buchstab

namespace LeanLab.KumchevLiu2007.Task768d

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Task628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 7 hypothesis A2.3, the integral from Y/4 to Y, for lambda0 on the low theta2 slice. Class HARD.
CITED. Page 15 display 52 and Lemma 3.4 with x = Y, y = H, z = z1 =
Y ^ (1/6 + eps/2), at most H Y ^ (-1/2) L ^ (-2B) when theta2 is at least
2/3 plus epsilon. Same body as Task628.rough_block_bulk with the block length
from Y ^ (2/3 + eta) P ^ (-4) to below X ^ (7/18 + eps) P ^ (-4).
Split p5: proved by Task768f from two Lemma 3.4 LEAFs. -/
theorem leaf_rough_block_bulk_low_theta (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
          (∫ t in (windowY X ε / 4)..windowY X ε,
            ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
              C * H ^ 2 / Real.log X ^ (A + 2) := by
  exact Task768f.rough_block_bulk_low_theta_of_sums A hA

/-- Page 15 Lemma 3.4 parameter margin on the low slice: eventually a block
of length at least Y ^ (2/3 + eta) P ^ (-4) is longer than the square root of
Y. The power gap is 7/72 + eps/12 + eta (7/12 + eps/2). Same proof as
Task628.block_root_eventually. -/
theorem block_root_eventually_theta (B ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ X0 : ℝ, 3 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        Real.sqrt (windowY X ε) ≤ H := by
  have hd : 0 < 7 / 72 + ε / 12 + η * (7 / 12 + ε / 2) := by positivity
  have ht := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound one_pos
  obtain ⟨X0, ht⟩ := Filter.eventually_atTop.mp ht
  refine ⟨max 3 X0, le_max_left _ _, ?_⟩
  intro X H hX hH
  have hX3 : 3 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  have h := ht X ((le_max_right _ _).trans hX)
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at h
  have he : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    norm_num
    ring
  have hroot : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hX0.le]
    congr 1
    ring
  have hlow : windowY X ε ^ (2 / 3 + η) =
      X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
    unfold windowY
    rw [← Real.rpow_mul hX0.le]
    congr 1
    ring
  refine le_trans ?_ hH
  rw [hroot, hlow, zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), he]
  calc X ^ (7 / 24 + ε / 4) * Real.log X ^ (4 * B) ≤
      X ^ (7 / 24 + ε / 4) * X ^ (7 / 72 + ε / 12 + η * (7 / 12 + ε / 2)) := by gcongr
    _ = X ^ (7 / 18 + (ε / 3 + η * (7 / 12 + ε / 2))) := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring

/-- Page 7 hypothesis A2.3 with the initial interval required on page 8, on
the low theta2 slice, from the bulk LEAF and the proved initial interval
bound, by the proof of Task628.rough_block_energy. Exact twin of
Task768c.leaf_rough_block_energy_low_theta. -/
theorem rough_block_energy_low_theta_of_bulk (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, hB0, hb⟩ := leaf_rough_block_bulk_low_theta A hA
  refine ⟨max B0 (A + 2), hB0.trans_le (le_max_left _ _), ?_⟩
  intro B hB ε hε hε56 η hη
  obtain ⟨C, X0, hC, hX0, hb⟩ := hb B ((le_max_left _ _).trans hB) ε hε hε56 η hη
  obtain ⟨X1, hX1, hr⟩ := block_root_eventually_theta B ε η hε hη
  refine ⟨4 + C, max X0 X1, by positivity, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hX hlo hmid hhi α hα
  have hx0 : X0 ≤ X := (le_max_left _ _).trans hX
  have hx1 : X1 ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := hX1.trans hx1
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
  have hB' : A + 2 ≤ 4 * B := by linarith [le_trans (le_max_right B0 (A + 2)) hB]
  have hi := block_initial_energy (α := α) hX3 hY (hr X H hx1 hlo) hB' hhi
  have hm := hb X H hx0 hlo hmid hhi α hα
  calc _ ≤ 4 * H ^ 2 / Real.log X ^ (A + 2) + C * H ^ 2 / Real.log X ^ (A + 2) :=
        add_le_add hi hm
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768d

#print axioms LeanLab.KumchevLiu2007.Task768d.block_root_eventually_theta
#print axioms LeanLab.KumchevLiu2007.Task768d.rough_block_energy_low_theta_of_bulk
