/-
The empty third sum in display 62 of P0088.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.KumchevLiu2007.Task768

open Real Filter

/-- P0088 page 18 after display 62. If H is at least Y to two thirds
plus epsilon, the third Buchstab sum has empty support. S can contain all
candidate prime pairs. The two strict prime cutoffs alone exclude them. -/
theorem gamma_three_empty (S : Finset (ℕ × ℕ)) {Y H ε z₀ : ℝ}
    (hY : 1 ≤ Y) (hε : 0 ≤ ε) (hH : Y ^ (2 / 3 + ε) ≤ H) :
    S.filter (fun p => H * Y ^ (-1 / 2 - ε / 2) < (p.2 : ℝ) ∧ p.2 < p.1 ∧
      (p.1 : ℝ) ≤ min z₀ (Y ^ (1 / 2 : ℝ) / (p.2 : ℝ) ^ 2)) = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  rintro p _ ⟨hV, hlt, hz⟩
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have h6 : Y ^ (1 / 6 : ℝ) < (p.2 : ℝ) := calc
    Y ^ (1 / 6 : ℝ) ≤ Y ^ (1 / 6 + ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hY (by linarith)
    _ = Y ^ (2 / 3 + ε) * Y ^ (-1 / 2 - ε / 2) := by
      rw [← Real.rpow_add hYpos]
      congr 1
      ring
    _ ≤ H * Y ^ (-1 / 2 - ε / 2) := by gcongr
    _ < _ := hV
  have hp : 0 < (p.2 : ℝ) := (Real.rpow_pos_of_pos hYpos _).trans h6
  have h3 : Y ^ (1 / 2 : ℝ) < (p.2 : ℝ) ^ 3 := calc
    Y ^ (1 / 2 : ℝ) = (Y ^ (1 / 6 : ℝ)) ^ 3 := by
      rw [← Real.rpow_mul_natCast hYpos.le]
      norm_num
    _ < _ := by gcongr
  have hprod := (le_div_iff₀ (sq_pos_of_pos hp)).mp (hz.trans (min_le_right _ _))
  have h12 : (p.2 : ℝ) < p.1 := by exact_mod_cast hlt
  have hgt := mul_lt_mul_of_pos_right h12 (sq_pos_of_pos hp)
  nlinarith

/-- P0088 page 19 after display 65. Normalize the test for z1 equal to V
using the definitions of z0 on page 8 and V on page 18. -/
theorem upper_buchstab_cutoff_iff {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) (θ ε : ℝ) :
    let V := Y ^ θ * Y ^ (-1 / 2 - ε / 2)
    let z₀ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    max V (Real.sqrt z₀) = V ↔ Y ^ (5 / 8 + ε / 2 - θ) ≤ P := by
  dsimp only
  have hs : Real.sqrt (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = Y ^ (1 / 8 : ℝ) / P := by
    rw [← Real.sqrt_sq (show 0 ≤ Y ^ (1 / 8 : ℝ) / P by positivity)]
    congr 1
    rw [div_pow, ← Real.rpow_mul_natCast hY.le, zpow_neg, zpow_ofNat, div_eq_mul_inv]
    norm_num [div_eq_mul_inv]
  rw [max_eq_left_iff, hs, div_le_iff₀ hP, ← Real.rpow_add hY]
  have hid : Y ^ (1 / 8 : ℝ) =
      Y ^ (θ + (-1 / 2 - ε / 2)) * Y ^ (5 / 8 + ε / 2 - θ) := by
    rw [← Real.rpow_add hY]
    congr 1
    ring
  rw [hid, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hY _)]

/-- P0088 page 19 after display 65, a check on the endpoint of the stated
upper sieve cutoff. For fixed parameters and all sufficiently large X, z1
equals V exactly when theta2 is at least five eighths plus half epsilon. -/
theorem upper_buchstab_eventual_cutoff {θ₁ B : ℝ} (hθ₁ : 0 < θ₁) (hB : 0 ≤ B) (θ₂ ε : ℝ) :
    ∀ᶠ X : ℝ in atTop,
      let Y := X ^ θ₁
      let P := Real.log X ^ B
      let V := Y ^ θ₂ * Y ^ (-1 / 2 - ε / 2)
      let z₀ := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      max V (Real.sqrt z₀) = V ↔ 5 / 8 + ε / 2 ≤ θ₂ := by
  by_cases h : 5 / 8 + ε / 2 ≤ θ₂
  · filter_upwards [eventually_ge_atTop (Real.exp 1 + 1)] with X hX
    have hX1 : 1 < X := by linarith [Real.exp_pos 1]
    have hL : 1 ≤ Real.log X := (Real.le_log_iff_exp_le (zero_lt_one.trans hX1)).mpr (by linarith)
    dsimp only
    refine (upper_buchstab_cutoff_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hX1) θ₁)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) B) θ₂ ε).trans ?_
    exact iff_of_true ((Real.rpow_le_one_of_one_le_of_nonpos
      (Real.one_le_rpow hX1.le hθ₁.le) (sub_nonpos.mpr h)).trans (Real.one_le_rpow hL hB)) h
  · have hd : 0 < θ₁ * (5 / 8 + ε / 2 - θ₂) := mul_pos hθ₁ (sub_pos.mpr (lt_of_not_ge h))
    have hs := (isLittleO_log_rpow_rpow_atTop B hd).bound (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [eventually_gt_atTop (1 : ℝ), hs] with X hX hs
    have hX0 := zero_lt_one.trans hX
    have hL := Real.log_pos hX
    dsimp only
    refine (upper_buchstab_cutoff_iff (Real.rpow_pos_of_pos hX0 θ₁)
      (Real.rpow_pos_of_pos hL B) θ₂ ε).trans ?_
    rw [← Real.rpow_mul hX0.le]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hs
    exact iff_of_false (by linarith [Real.rpow_pos_of_pos hX0 (θ₁ * (5 / 8 + ε / 2 - θ₂))]) h

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.gamma_three_empty

#print axioms LeanLab.KumchevLiu2007.Task768.upper_buchstab_cutoff_iff

#print axioms LeanLab.KumchevLiu2007.Task768.upper_buchstab_eventual_cutoff
