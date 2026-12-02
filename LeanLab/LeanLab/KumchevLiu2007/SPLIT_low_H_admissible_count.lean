/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Statements

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter

/-- LEAF. Class EASY. P0088 page 1 defines H2, and page 16 display 53
counts exceptions inside H2. On every sealed low H interval the count
of admissible integers alone eventually exceeds the desired log bound. -/
theorem low_H_admissible_count {A C ε : ℝ} (hA : 0 < A) (hε : ε ≤ 5 / 6) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ, X ^ (1 - ε) < H →
      C * H / Real.log X ^ A < (cntIoc InH2 X H : ℝ) := by
  have hlarge := (tendsto_rpow_atTop (show 0 < 1 - ε by linarith)).eventually
    (eventually_ge_atTop (24 : ℝ))
  have hlog := ((tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop).eventually
    (eventually_ge_atTop (12 * C))
  filter_upwards [hlarge, hlog, eventually_gt_atTop (1 : ℝ)] with X hlarge hlog hX
  intro H hH
  have hH24 := hlarge.trans hH.le
  have hHpos : 0 < H := by linarith
  have hdense : H / 6 - 2 < (cntIoc InH2 X H : ℝ) := by
    by_contra! h
    have hh : (cntIoc (fun n => InH2 n ∧ ¬ False) X H : ℝ) ≤ H / (6 : ℕ) - 2 := by simpa using h
    obtain ⟨_, _, _, _, hfalse⟩ := exists_of_cnt_small InH2 (fun _ => False)
      (m := 6) (r := 0) (by norm_num) (by norm_num)
      (by intro n hn; unfold InH2; omega) (by linarith) hh
    exact hfalse
  refine lt_of_le_of_lt ?_ hdense
  have hLe : 12 * C ≤ Real.log X ^ A := hlog
  calc C * H / Real.log X ^ A ≤ H / 12 := by
         apply (div_le_iff₀ (Real.rpow_pos_of_pos (Real.log_pos hX) A)).mpr
         nlinarith [mul_le_mul_of_nonneg_left hLe hHpos.le]
       _ ≤ _ := by linarith

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_admissible_count
