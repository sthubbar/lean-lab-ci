/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.SPLIT_low_H_count_from_shortest_block
import LeanLab.KumchevLiu2007.SPLIT_low_H_log_slack_cost

namespace LeanLab.KumchevLiu2007.Task768

open Real Task556a
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 8 display 33 and page 16 display 53.
A fixed logarithmic loss in the interval length can be paid from the
saving in the count and its threshold. K is fixed before the choice of B.
CONDITIONAL ON the corrected block mean square. -/
theorem low_H_count_with_log_slack
    (hblock : type_of% @Task628.weighted_block_mean_square) {A K : ℝ}
    (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ windowY X ε →
        X ^ (7 / 18 + ε) * (Real.log X ^ (B + K)) ^ (-4 : ℤ) ≤ H → H ≤ windowY X ε →
        (cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
          err53 X ε B n) X H : ℝ) ≤ C * H / Real.log X ^ A := by
  obtain ⟨B0, hB0, hw⟩ := low_H_count_from_shortest_block hblock (A + 4 * K) (by linarith)
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hε
  obtain ⟨C, X0, hC, hX0, hw⟩ := hw B hB ε hε
  refine ⟨C, max X0 (Real.exp 1 + 1), hC, hX0.trans (le_max_left _ _), ?_⟩
  intro X H hx hJ hH hHY
  have hX1 : 1 < X := by linarith [(le_max_left _ _).trans hx]
  have hX0' := zero_lt_one.trans hX1
  have hL : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hX0').mpr (by linarith [(le_max_right _ _).trans hx])
  have hLp := zero_lt_one.trans_le hL
  let J := X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ)
  let H' := max H J
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hX0' _)
    (zpow_pos (Real.rpow_pos_of_pos hLp _) _)) hH
  have hJle : J ≤ windowY X ε := by
    have hp := Real.one_le_rpow hL (hB0.trans_le hB).le
    have hdisc : (Real.log X ^ B) ^ (-4 : ℤ) ≤ 1 :=
      zpow_le_one_of_nonpos₀ hp (by norm_num)
    exact (mul_le_of_le_one_right (Real.rpow_nonneg hX0'.le _) hdisc).trans hJ
  have hcount := hw X H' ((le_max_left _ _).trans hx) hJ (le_max_right _ _) (max_le hHY hJle)
  have hscale : H' ≤ H * Real.log X ^ (4 * K) := by
    apply max_le
    · exact le_mul_of_one_le_right hHpos.le (Real.one_le_rpow hL (by positivity))
    · have hm := mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg hLp.le (4 * K))
      rwa [mul_assoc, low_H_log_slack_cost hLp] at hm
  have hcnt : cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
          err53 X ε B n) X H ≤ cntIoc (fun n => InH2 n ∧
          Real.sqrt (windowY X ε) * Real.log X ^ (-(A + 4 * K)) < err53 X ε B n) X H' := by
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    obtain ⟨hr, hx', hn', he⟩ := hn
    refine ⟨hr.trans_le
      (Nat.succ_le_succ (Nat.floor_mono (add_le_add_right (le_max_left H J) X))),
      hx', hn', ?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith)) (Real.sqrt_nonneg _)) he
  refine ((Nat.cast_le (α := ℝ)).mpr hcnt).trans (hcount.trans ?_)
  rw [Real.rpow_add hLp]
  apply (div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hLp _) (Real.rpow_pos_of_pos hLp _))
    (Real.rpow_pos_of_pos hLp _)).mpr
  calc
    _ ≤ C * (H * Real.log X ^ (4 * K)) * Real.log X ^ A := by gcongr
    _ = _ := by ring

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_count_with_log_slack
