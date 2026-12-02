/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task768

open Real Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF. Class EASY. P0088 page 8 display 33 and page 16 display 53.
At a fixed interval, the squared error bound with exponent three A gives
the display 53 count with exponent A. The interval length has no lower
bound in the finite counting step. -/
theorem low_H_count_of_square_sum {X H ε B A C : ℝ} (hX : 1 < X)
    (hs : (∑ n ∈ intervalNumbers X H, err53 X ε B n ^ 2) ≤
      C * H * windowY X ε / Real.log X ^ (3 * A)) :
    (cntIoc (fun n => InH2 n ∧ Real.sqrt (windowY X ε) * Real.log X ^ (-A) <
      err53 X ε B n) X H : ℝ) ≤ C * H / Real.log X ^ A := by
  let t := Real.sqrt (windowY X ε) * Real.log X ^ (-A)
  let s := intervalNumbers X H
  have hL := Real.log_pos hX
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr hY) (Real.rpow_pos_of_pos hL _)
  have hcard : cntIoc (fun n => InH2 n ∧ t < err53 X ε B n) X H ≤
      (s.filter (fun n => t ≤ |err53 X ε B n|)).card := by
    unfold cntIoc
    simp only
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hx, _, he⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn, hx⟩, he.le.trans (le_abs_self _)⟩
  have hbound := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcard)
    (sq_nonneg t)).trans ((U1534.chebyshev_count s (err53 X ε B) ht).trans hs)
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp
  apply hbound.trans_eq
  have h3 : Real.log X ^ (3 * A) = (Real.log X ^ A) ^ 3 := by
    rw [mul_comm]
    exact Real.rpow_mul_natCast hL.le A 3
  dsimp only [t]
  rw [h3, Real.rpow_neg hL.le, mul_pow, Real.sq_sqrt hY.le]
  ring

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.low_H_count_of_square_sum
