import LeanLab.BHP1997.ContourDecay11051

namespace LeanLab.BHP1997.DecompC165d

open Filter

/-- P0069 page 20, the decay on the shifted vertical contour.
A Vinogradov-Korobov width gives every fixed logarithmic saving for
polynomially bounded heights and prime lengths bounded below by a power. -/
theorem s208_vk_width_gives_log_saving {δ B c : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    (hc : 0 < c) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ P T : ℝ, x ^ δ ≤ P → Real.exp 1 < T → T ≤ x ^ B →
      P ^ (-(c / (Real.log T ^ (2 / 3 : ℝ) *
        Real.log (Real.log T) ^ (1 / 3 : ℝ)))) ≤ Real.log x ^ (-A) := by
  let C := (2 : ℝ) ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  let d := c * δ / C
  have hd : 0 < d := by dsimp [d]; positivity
  have h := Real.tendsto_log_atTop.eventually
    (f11051_eventually_exp_neg_rpow_le A (1 / 6) d (by norm_num) hd)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
  intro P T hP hTlo hThi
  let L := Real.log x
  let U := Real.log T
  let W := U ^ (2 / 3 : ℝ) * Real.log U ^ (1 / 3 : ℝ)
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hL0 : 0 < L := Real.log_pos hx1
  have hU1 : 1 < U := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hTlo
  have hU0 : 0 < U := zero_lt_one.trans hU1
  have hW0 : 0 < W := mul_pos (Real.rpow_pos_of_pos hU0 _) (Real.rpow_pos_of_pos (Real.log_pos hU1) _)
  have hUhi : U ≤ B * L := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log ((Real.exp_pos _).trans hTlo) hThi
  have hLU : Real.log U ≤ 2 * U ^ (1 / 2 : ℝ) := by
    have h' := Real.log_le_rpow_div hU0.le (by norm_num : 0 < (1 / 2 : ℝ))
    linarith
  have hW : W ≤ C * L ^ (5 / 6 : ℝ) := calc
    _ ≤ U ^ (2 / 3 : ℝ) * (2 * U ^ (1 / 2 : ℝ)) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_nonneg hU1.le) hLU (by norm_num))
        (Real.rpow_nonneg hU0.le _)
    _ = (2 : ℝ) ^ (1 / 3 : ℝ) * U ^ (5 / 6 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hU0.le _), ← Real.rpow_mul hU0.le]
      calc
        _ = (2 : ℝ) ^ (1 / 3 : ℝ) * (U ^ (2 / 3 : ℝ) * U ^ ((1 / 2 : ℝ) * (1 / 3))) := by ring
        _ = _ := by rw [← Real.rpow_add hU0]; norm_num
    _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * (B * L) ^ (5 / 6 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hU0.le hUhi (by norm_num)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hB.le hL0.le]; dsimp [C]; ring
  have hPlow : δ * L ≤ Real.log P := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hP
  have hP0 : 0 < P := (Real.rpow_pos_of_pos hx0 _).trans_le hP
  have htotal : d * L ^ (1 / 6 : ℝ) ≤ c * Real.log P / W := by
    have hpow : L ^ (1 / 6 : ℝ) * L ^ (5 / 6 : ℝ) = L := by
      rw [← Real.rpow_add hL0]
      norm_num
    have hden : 0 < C * L ^ (5 / 6 : ℝ) := mul_pos hC (Real.rpow_pos_of_pos hL0 _)
    calc
      _ = c * (δ * L) / (C * L ^ (5 / 6 : ℝ)) := by
        apply (eq_div_iff hden.ne').2
        calc
          _ = (d * C) * (L ^ (1 / 6 : ℝ) * L ^ (5 / 6 : ℝ)) := by ring
          _ = _ := by rw [hpow]; dsimp [d]; field_simp
      _ ≤ c * (δ * L) / W := div_le_div_of_nonneg_left (by positivity) hW0 hW
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPlow hc.le) hW0.le
  change P ^ (-(c / W)) ≤ L ^ (-A)
  rw [Real.rpow_def_of_pos hP0]
  exact (Real.exp_le_exp.mpr (by
    rw [mul_neg, ← mul_div_assoc, mul_comm (Real.log P) c]
    exact neg_le_neg htotal)).trans hx.2

end LeanLab.BHP1997.DecompC165d
