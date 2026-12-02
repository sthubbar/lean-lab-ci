/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.SPLIT_low_H_cutoff_iff

open Filter Real
namespace LeanLab.KumchevLiu2007.Task768

/-- LEAF. Class EASY. P0088 page 15 after display 52. In the parameter
range of the unwritten part of page 16 display 53, twice Y to two thirds
lies inside the sealed interval length range for all sufficiently large X.
At this length the page 15 cutoff fails even with zero auxiliary margin
when B is positive. -/
theorem low_H_cutoff_witness (ε B : ℝ) (hε : 11 / 24 ≤ ε) (hε' : ε ≤ 5 / 6)
    (hB : 0 < B) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ (7 / 12 + ε / 2)
      let H := 2 * Y ^ (2 / 3 : ℝ)
      X ^ (1 - ε) < H ∧ H ≤ X ∧ H ≤ Y ∧ H < X ^ (7 / 18 + ε) ∧
        ∀ η : ℝ, 0 ≤ η →
          H * Y ^ (-(1 / 2 : ℝ)) * Real.log X ^ (-(2 * B)) < Y ^ (1 / 6 + η / 2) := by
  let θ := 7 / 12 + ε / 2
  let a := θ * (2 / 3)
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hlow : 1 - ε ≤ a := by dsimp [a, θ]; linarith
  have hd : 0 < θ - a := by dsimp [a]; linarith
  have he : 0 < 7 / 18 + ε - a := by dsimp [a, θ]; linarith
  have hlog := ((tendsto_rpow_atTop (show 0 < 2 * B by positivity)).comp
    Real.tendsto_log_atTop).eventually_gt_atTop 2
  filter_upwards [eventually_gt_atTop (1 : ℝ), (tendsto_rpow_atTop hd).eventually_gt_atTop 2,
    (tendsto_rpow_atTop he).eventually_gt_atTop 2, hlog] with X hX hdX heX hLX
  dsimp only
  change 2 < Real.log X ^ (2 * B) at hLX
  have hX0 : 0 < X := zero_lt_one.trans hX
  have hY : 1 ≤ X ^ θ := Real.one_le_rpow hX.le hθ.le
  have hYa : (X ^ θ) ^ (2 / 3 : ℝ) = X ^ a := (Real.rpow_mul hX0.le _ _).symm
  have hnear (t : ℝ) (ht : 2 < X ^ (t - a)) : 2 * X ^ a < X ^ t := by
    calc 2 * X ^ a < X ^ (t - a) * X ^ a := mul_lt_mul_of_pos_right ht (Real.rpow_pos_of_pos hX0 _)
      _ = X ^ t := by rw [← Real.rpow_add hX0, sub_add_cancel]
  change X ^ (1 - ε) < 2 * (X ^ θ) ^ (2 / 3 : ℝ) ∧ _
  rw [hYa]
  have hsmall := hnear θ hdX
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hX.le hlow).trans_lt (by linarith [Real.rpow_pos_of_pos hX0 a]),
    hsmall.le.trans ?_, hsmall.le, hnear _ heX, ?_⟩
  · simpa using Real.rpow_le_rpow_of_exponent_le hX.le hθ1
  · intro η hη
    apply lt_of_not_ge
    intro hcut
    have h := (low_H_cutoff_iff (zero_lt_one.trans_le hY) (Real.log_pos hX) _ B η).mp hcut
    have hb := Real.rpow_le_rpow_of_exponent_le hY (show (2 / 3 : ℝ) ≤ 2 / 3 + η / 2 by linarith)
    have hp := Real.rpow_pos_of_pos hX0 a
    rw [hYa] at hb
    nlinarith [mul_le_mul_of_nonneg_right hb (Real.rpow_pos_of_pos (Real.log_pos hX) (2 * B)).le,
      mul_lt_mul_of_pos_right hLX hp]

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_cutoff_witness
