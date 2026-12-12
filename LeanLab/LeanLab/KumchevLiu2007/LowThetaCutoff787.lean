/-
Kumchev and Liu 2007, arXiv 0801.0130, page 15 after display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_low_theta_arcs

namespace LeanLab.KumchevLiu2007.Task768c

open Task556a

/-- Page 15 after display 52. The printed auxiliary cutoff does not meet
the hypothesis of Lemma 3.4 throughout the lab's low theta slice. Choose
the shortest block with epsilon one ninth and eta one thirty-sixth. -/
theorem low_theta_cutoff_insufficient (X B : ℝ) (hX : Real.exp 2 ≤ X) (hB : 0 ≤ B) :
    let ε : ℝ := 1 / 9
    let η : ℝ := 1 / 36
    let Y := windowY X ε
    let P := Real.log X ^ B
    let H := Y ^ (2 / 3 + η) * P ^ (-4 : ℤ)
    H < X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ∧ H ≤ Y * P ^ (-4 : ℤ) ∧
      H / Real.sqrt Y / Real.log Y ^ (2 * B) < Y ^ (1 / 6 + ε / 2) := by
  dsimp only
  let ε : ℝ := 1 / 9
  let η : ℝ := 1 / 36
  let Y := windowY X ε
  let P := Real.log X ^ B
  let H := Y ^ (2 / 3 + η) * P ^ (-4 : ℤ)
  change H < X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) ∧ H ≤ Y * P ^ (-4 : ℤ) ∧
    H / Real.sqrt Y / Real.log Y ^ (2 * B) < Y ^ (1 / 6 + ε / 2)
  have hX1 : 1 < X := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hX0 : 0 < X := by linarith
  have hlogX : 2 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hY1 : 1 < Y := Real.one_lt_rpow hX1 (by norm_num [ε])
  have hY0 : 0 < Y := by linarith
  have hlogY : 1 ≤ Real.log Y := by
    dsimp only [Y, windowY]
    rw [Real.log_rpow hX0]
    norm_num [ε]
    linarith
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) hB
  have hPpos : 0 < P ^ (-4 : ℤ) := zpow_pos (by linarith) _
  have hP4 : P ^ (-4 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP1 (by norm_num))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H, Y]
    rw [windowY_theta_eq X ε η hX0.le]
    exact mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow_of_exponent_lt hX1 (by norm_num [ε, η])) hPpos
  · refine mul_le_mul_of_nonneg_right ?_ hPpos.le
    calc
      _ ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num [η])
      _ = Y := Real.rpow_one Y
  · calc
      _ ≤ H / Real.sqrt Y := div_le_self (by positivity) (Real.one_le_rpow hlogY (by positivity))
      _ ≤ Y ^ (2 / 3 + η) / Real.sqrt Y := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_nonneg hY0.le _) hP4) (Real.sqrt_nonneg Y)
      _ = Y ^ (2 / 3 + η - 1 / 2) := by rw [Real.sqrt_eq_rpow, Real.rpow_sub hY0]
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num [ε, η])

end LeanLab.KumchevLiu2007.Task768c
