/- AI wrote this Lean code. Rosser and Schoenfeld 1962 p. 71, display 3.39.
   Binary Goldbach is open. -/
import LeanLab.BS2022GRH.ThetaInputs224

namespace LeanLab.BS2022GRH.PrimePowers887

open Real

private theorem fourth_and_sixth_bounds {x : ℝ} (hx : 4096 ≤ x) :
    x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 3 : ℝ) / 2 ∧
    x ^ (1 / 6 : ℝ) ≤ x ^ (1 / 3 : ℝ) / 4 := by
  have hx0 : 0 < x := by linarith
  have ha12 : (4096 : ℝ) ^ (1 / 12 : ℝ) = 2 := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, one_div]
    simpa only [Nat.cast_ofNat] using
      pow_rpow_inv_natCast (x := (2 : ℝ)) (n := 12) (by norm_num) (by norm_num)
  have ha6 : (4096 : ℝ) ^ (1 / 6 : ℝ) = 4 := by
    rw [show (4096 : ℝ) = (4 : ℝ) ^ (6 : ℕ) by norm_num, one_div]
    simpa only [Nat.cast_ofNat] using
      pow_rpow_inv_natCast (x := (4 : ℝ)) (n := 6) (by norm_num) (by norm_num)
  have hr12 : (2 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
    rw [← ha12]
    exact rpow_le_rpow (by norm_num) hx (by norm_num)
  have hr6 : (4 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
    rw [← ha6]
    exact rpow_le_rpow (by norm_num) hx (by norm_num)
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    calc
      x ^ (1 / 4 : ℝ) * 2 ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 12 : ℝ) :=
        mul_le_mul_of_nonneg_left hr12 (by positivity)
      _ = x ^ (1 / 3 : ℝ) := by rw [← rpow_add hx0]; norm_num
  · rw [le_div_iff₀ (by norm_num)]
    calc
      x ^ (1 / 6 : ℝ) * 4 ≤ x ^ (1 / 6 : ℝ) * x ^ (1 / 6 : ℝ) :=
        mul_le_mul_of_nonneg_left hr6 (by positivity)
      _ = x ^ (1 / 3 : ℝ) := by rw [← rpow_add hx0]; norm_num

/-- Proper prime powers via the Costa Pereira inequalities and explicit prime bounds. -/
theorem rs62_3_39_of_bounds
    (hPsi : ∀ y : ℝ, 0 < y → Chebyshev.psi y ≤ 1.04 * y)
    (hTheta : ∀ y : ℝ, 0 < y → Chebyshev.theta y ≤ 1.02 * y)
    (x : ℝ) (hx : 0 < x) :
    Chebyshev.psi x - Chebyshev.theta x < 1.02 * √x + 3 * x ^ (1 / 3 : ℝ) := by
  have hc := rpow_pos_of_pos (y := (1 / 3 : ℝ)) hx
  rcases le_or_gt 1 x with hx1 | hsmall
  · have hsplit := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    rw [← one_div, ← sqrt_eq_rpow] at hsplit
    simp only [← one_div] at hsplit
    have hψ3 := hPsi (x ^ (1 / 3 : ℝ)) hc
    have hψ5 := hPsi (x ^ (1 / 5 : ℝ)) (rpow_pos_of_pos hx _)
    rcases le_or_gt x 4096 with hcap | hlarge
    · have hψ2 := hPsi (√x) (sqrt_pos.mpr hx)
      have h5 : x ^ (1 / 5 : ℝ) ≤ x ^ (1 / 3 : ℝ) :=
        rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      have h6 : x ^ (1 / 6 : ℝ) ≤ 4 := by
        calc
          _ ≤ (4096 : ℝ) ^ (1 / 6 : ℝ) := rpow_le_rpow hx.le hcap (by norm_num)
          _ = 4 := by
            rw [show (4096 : ℝ) = (4 : ℝ) ^ (6 : ℕ) by norm_num, one_div]
            simpa only [Nat.cast_ofNat] using
              pow_rpow_inv_natCast (x := (4 : ℝ)) (n := 6) (by norm_num) (by norm_num)
      have hs : √x ≤ 4 * x ^ (1 / 3 : ℝ) := by
        rw [sqrt_eq_rpow, show (1 / 2 : ℝ) = 1 / 6 + 1 / 3 by norm_num, rpow_add hx]
        exact mul_le_mul_of_nonneg_right h6 hc.le
      linarith
    · have hsplit2 :=
        Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (x ^ (1 / 2 : ℝ))
      rw [← rpow_mul hx.le, ← rpow_mul hx.le, ← rpow_mul hx.le] at hsplit2
      norm_num at hsplit2
      rw [← sqrt_eq_rpow] at hsplit2
      obtain ⟨h4, h6⟩ := fourth_and_sixth_bounds hlarge.le
      have h5 := (rpow_le_rpow_of_exponent_le hx1
        (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4)).trans h4
      have h10 := (rpow_le_rpow_of_exponent_le hx1
        (by norm_num : (1 / 10 : ℝ) ≤ 1 / 6)).trans h6
      linarith [hPsi (x ^ (1 / 4 : ℝ)) (rpow_pos_of_pos hx _),
        hPsi (x ^ (1 / 6 : ℝ)) (rpow_pos_of_pos hx _),
        hPsi (x ^ (1 / 10 : ℝ)) (rpow_pos_of_pos hx _), hTheta (√x) (sqrt_pos.mpr hx)]
  · rw [Chebyshev.psi_eq_zero_of_le_one hsmall.le, Chebyshev.theta_eq_zero_of_le_one hsmall.le, sub_zero]
    positivity

/-- Combine the two existing explicit theta ranges. -/
theorem theta_le_of_bounds
    (hBelow : ∀ y : ℝ, 1 ≤ y → y ≤ 1e19 → 0.05 * √y < y - Chebyshev.theta y)
    (hAbove : ∀ y : ℝ, exp 40 < y → |Chebyshev.theta y - y| < 8.5536e-7 * y / log y)
    (y : ℝ) (hy : 0 < y) : Chebyshev.theta y ≤ 1.02 * y := by
  rcases le_or_gt y 1 with h1 | h1
  · rw [Chebyshev.theta_eq_zero_of_le_one h1]
    positivity
  rcases le_or_gt y 1e19 with h19 | h19
  · linarith [hBelow y h1.le h19, sqrt_nonneg y]
  have h40 := ThetaLeavesS63.exp40_lt_1e19.trans h19
  have hlog := (lt_log_iff_exp_lt hy).mpr h40
  have hdiv : 8.5536e-7 * y / log y ≤ 0.02 * y := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg hy.le (show 0 ≤ 0.02 * log y - 8.5536e-7 by linarith)]
  linarith [(le_abs_self (Chebyshev.theta y - y)).trans (hAbove y h40).le]

#print axioms fourth_and_sixth_bounds
#print axioms theta_le_of_bounds

end LeanLab.BS2022GRH.PrimePowers887

#print axioms LeanLab.BS2022GRH.PrimePowers887.rs62_3_39_of_bounds
