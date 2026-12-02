/- AI wrote the Lean code. Goldbach is open. -/
import LeanLab.KumchevLiu2007.Decomp556a

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter Task556a

/-- LEAF. Class EASY. P0088 page 8 display 33 and page 16 display 53.
If the shortest corrected block fits in Y at arbitrarily large X,
the undiscounted X power also fits for all large X. The fixed logarithmic
discount cannot bridge a strictly positive gap in the two X exponents. -/
theorem eventually_shortest_block_fits (B ε : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ windowY X ε →
        X ^ (7 / 18 + ε) ≤ windowY X ε := by
  by_cases he : 7 / 18 + ε ≤ 7 / 12 + ε / 2
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
    exact fun _ => Real.rpow_le_rpow_of_exponent_le hX he
  · let d := (7 / 18 + ε) - (7 / 12 + ε / 2)
    have hd : 0 < d := sub_pos.mpr (not_le.mp he)
    have hs := (isLittleO_log_rpow_rpow_atTop (4 * B) hd).bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hs] with X hX hs
    have hX0 : 0 < X := zero_lt_one.trans hX
    have hL := Real.log_pos hX
    have hP := Real.rpow_pos_of_pos hL B
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hs
    have hlt : (Real.log X ^ B) ^ (4 : ℕ) < X ^ d := by
      have h4 : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
        rw [mul_comm]; exact (Real.rpow_mul_natCast hL.le B 4).symm
      rw [h4]; linarith [Real.rpow_pos_of_pos hX0 d]
    intro h
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hP 4)] at h
    have ht := mul_lt_mul_of_pos_left hlt (Real.rpow_pos_of_pos hX0 (7 / 12 + ε / 2))
    rw [← Real.rpow_add hX0, show 7 / 12 + ε / 2 + d = 7 / 18 + ε by dsimp [d]; ring] at ht
    exact False.elim (ht.not_ge h)

end LeanLab.KumchevLiu2007.Task768
#print axioms LeanLab.KumchevLiu2007.Task768.eventually_shortest_block_fits
