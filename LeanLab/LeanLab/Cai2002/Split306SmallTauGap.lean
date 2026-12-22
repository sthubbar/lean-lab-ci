/-
Gap check for BJS Lemma 11, page 11: the printed tau_4 against the corrected xi_{2.4}.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.SieveFunctionData713

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- bjsXi306 as an affine function of the inverse of t. -/
theorem bjsXi306_eq_inv (γ κ ε cp cc t : ℝ) :
    bjsXi306 γ κ ε cp cc t = κ + (γ + κ) * ε + (2 * γ * cp + 2 * cc) * t⁻¹ := by
  unfold bjsXi306; ring

theorem bjsC306_one : bjsC306 1 = 1 := by simp [bjsC306]
theorem bjsC306_two : bjsC306 2 = 0.33 := by norm_num [bjsC306]
theorem bjsC306_three : bjsC306 3 = 0.39 := by norm_num [bjsC306]
theorem bjsC306_four : bjsC306 4 = 0.45 := by norm_num [bjsC306]

theorem bjsTau306_two_eq :
    bjsTau306 bjsC306 (1/200) 2 = 3 * max (max (max (bjsXi306 1 0.9607 (1/200) 1 0.33 3)
      (bjsXi306 (exp 0.2) 0.9557 (1/200) 1 0.33 3))
      (max (bjsXi306 (exp 0.4) 0.9457 (1/200) 1 0.33 3) (bjsXi306 (exp 0.6) 0.9261 (1/200) 1 0.33 3)))
      (max (bjsXi306 (exp 0.8) 0.8914 (1/200) 1 0.33 3)
        (bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 1 0.33 3)) := by
  show bjsTau306 bjsC306 (1/200) (0 + 2) = _
  rw [bjsTau306, if_pos (by decide)]
  simp only [bjsTau306, pow_zero, zero_add, pow_one]
  rw [bjsC306_two]

theorem bjsTau306_three_eq :
    bjsTau306 bjsC306 (1/200) 3 = bjsTau306 bjsC306 (1/200) 2 *
      max (bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 0.33 0.1521 (bjsTau306 bjsC306 (1/200) 2))
        (0.9214 + (5 + 4 * (1/200)) * (1/200) + 6 * (1 + 1/200) * 0.33 / bjsTau306 bjsC306 (1/200) 2
          + 2 * (2 + 1/200) * 0.1521 / bjsTau306 bjsC306 (1/200) 2) := by
  show bjsTau306 bjsC306 (1/200) (1 + 2) = _
  rw [bjsTau306, if_neg (by decide)]
  simp only [bjsTau306, pow_one]
  rw [bjsC306_two, bjsC306_three]
  have : (0.39 : ℝ) ^ (1 + 1) = 0.1521 := by norm_num
  rw [this]

theorem bjsTau306_four_eq :
    bjsTau306 bjsC306 (1/200) 4 = bjsTau306 bjsC306 (1/200) 3 *
      max (max (max (bjsXi306 1 0.9607 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3))
        (bjsXi306 (exp 0.2) 0.9557 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3)))
        (max (bjsXi306 (exp 0.4) 0.9457 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3))
          (bjsXi306 (exp 0.6) 0.9261 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3))))
        (max (bjsXi306 (exp 0.8) 0.8914 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3))
          (bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 0.1521 0.091125 (bjsTau306 bjsC306 (1/200) 3))) := by
  show bjsTau306 bjsC306 (1/200) (2 + 2) = _
  rw [bjsTau306, if_pos (by decide)]
  simp only [bjsTau306]
  rw [bjsC306_three, bjsC306_four]
  norm_num

/-- Rational bounds on exp 1 and exp 0.6 used below. -/
theorem exp_bounds_tauGap306 :
    exp 1 < 2.72 ∧ 2.7 < exp 1 ∧ 1.8 ≤ exp 0.6 ∧ exp 0.2 ≤ 1.25 ∧ 1 ≤ exp 0.2 ∧
      exp 0.4 < exp 0.6 ∧ exp 0.8 < exp 1 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  refine ⟨by linarith, by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.6) 5
    simp [Finset.sum_range_succ, Nat.factorial] at this
    norm_num at this
    linarith
  · have := Real.exp_bound_div_one_sub_of_interval' (x := 0.2) (by norm_num) (by norm_num)
    have h3 : (1:ℝ) / (1 - 0.2) = 1.25 := by norm_num
    linarith
  · exact Real.one_le_exp (by norm_num)
  · exact Real.exp_lt_exp.mpr (by norm_num)
  · exact Real.exp_lt_exp.mpr (by norm_num)

/-- Interval bounds for tau_2 of bjsTau306 with the printed c_n: 10 ≤ tau_2 ≤ 10.6.
The float value is about 10.480. -/
theorem tau2_bounds306 : 10 ≤ bjsTau306 bjsC306 (1/200) 2 ∧ bjsTau306 bjsC306 (1/200) 2 ≤ 10.6 := by
  obtain ⟨hE1, hE2, hc6, hc2, hc2', hc46, hc8⟩ := exp_bounds_tauGap306
  have ha2 := Real.exp_pos 0.2
  have ha4 := Real.exp_pos 0.4
  have ha6 := Real.exp_pos 0.6
  have ha8 := Real.exp_pos 0.8
  have hb : exp 0.2 < 2.72 := by linarith
  have hb4 : exp 0.4 < 2.72 := by
    have := Real.exp_lt_exp.mpr (show (0.4:ℝ) < 1 by norm_num); linarith
  have hb6 : exp 0.6 < 2.72 := by
    have := Real.exp_lt_exp.mpr (show (0.6:ℝ) < 1 by norm_num); linarith
  have hb8 : exp 0.8 < 2.72 := by linarith
  rw [bjsTau306_two_eq]
  constructor
  · have h6 : 3.4 ≤ bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 1 0.33 3 := by
      rw [bjsXi306_eq_inv]; norm_num; linarith
    have := le_max_right (max (max (bjsXi306 1 0.9607 (1/200) 1 0.33 3)
      (bjsXi306 (exp 0.2) 0.9557 (1/200) 1 0.33 3))
      (max (bjsXi306 (exp 0.4) 0.9457 (1/200) 1 0.33 3) (bjsXi306 (exp 0.6) 0.9261 (1/200) 1 0.33 3)))
      (max (bjsXi306 (exp 0.8) 0.8914 (1/200) 1 0.33 3)
        (bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 1 0.33 3))
    have := le_max_right (bjsXi306 (exp 0.8) 0.8914 (1/200) 1 0.33 3)
        (bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 1 0.33 3)
    linarith
  · have key : ∀ γ κ : ℝ, 0 ≤ γ → γ ≤ 2.72 → 0 ≤ κ → κ ≤ 0.9607 →
        bjsXi306 γ κ (1/200) 1 0.33 3 ≤ 3.5 := by
      intro γ κ hγ hγ' hκ hκ'
      rw [bjsXi306_eq_inv]; norm_num; linarith
    have h6 : bjsXi306 (4 * exp 1 / 3) 0.8349 (1/200) 1 0.33 3 ≤ 3.5 := by
      rw [bjsXi306_eq_inv]; norm_num; linarith
    have := max_le (max_le (max_le (key 1 0.9607 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (key _ 0.9557 ha2.le hb.le (by norm_num) (by norm_num)))
      (max_le (key _ 0.9457 ha4.le hb4.le (by norm_num) (by norm_num))
        (key _ 0.9261 ha6.le hb6.le (by norm_num) (by norm_num))))
      (max_le (key _ 0.8914 ha8.le hb8.le (by norm_num) (by norm_num)) h6)
    linarith

/-- Interval bounds for tau_3 of bjsTau306: 9 ≤ tau_3 ≤ 13. The float value is about 12.52. -/
theorem tau3_bounds306 : 9 ≤ bjsTau306 bjsC306 (1/200) 3 ∧ bjsTau306 bjsC306 (1/200) 3 ≤ 13 := by
  obtain ⟨hE1, hE2, -⟩ := exp_bounds_tauGap306
  obtain ⟨h10, h106⟩ := tau2_bounds306
  rw [bjsTau306_three_eq]
  generalize bjsTau306 bjsC306 (1/200) 2 = t at h10 h106 ⊢
  have ht : 0 < t := by linarith
  have hu0 : 0 < t⁻¹ := inv_pos.mpr ht
  have hu1 : t⁻¹ ≤ (10:ℝ)⁻¹ := inv_anti₀ (by norm_num) h10
  norm_num at hu1
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le)
    simp only [div_eq_mul_inv]
    norm_num
    nlinarith
  · calc t * max _ _ ≤ t * 1.21 := by
          refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) ht.le
          · rw [bjsXi306_eq_inv]
            have hg1 : (4 * rexp 1 / 3) * t⁻¹ ≤ 3.63 * t⁻¹ := by
              apply mul_le_mul_of_nonneg_right _ hu0.le; linarith
            nlinarith
          · simp only [div_eq_mul_inv]
            norm_num
            nlinarith
      _ ≤ 13 := by linarith

/-- The printed tau_4 of bjsTau306 is smaller than tau_3 times the corrected xi_{2.4} of BJS
Lemma 11, where the corrected gamma_{2.4} = exp (2.4 - 1.8) of Lemma 9 replaces the printed
gamma = exp 0.4 in the xi_{2.4} slot. The proof of Lemma 11 gives f_n + xi h_(n-1) with the corrected
gamma, so tau_n must be at least tau_(n-1) times the corrected xi_{2.4}; the printed tau_4 does
not absorb it. Proved by interval bounds 10 ≤ tau_2 ≤ 10.6 and 9 ≤ tau_3 ≤ 13 and then a
coefficientwise comparison of the six printed xi against the corrected one, each affine in 1/tau_3.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem tau_gap_n4_tp306 :
    bjsTau306 bjsC306 (1/200) 4 < bjsTau306 bjsC306 (1/200) 3 *
      bjsXi306 (exp (2.4 - 1.8)) 0.9457 (1/200) (bjsC306 3 ^ 2) (bjsC306 4 ^ 3)
        (bjsTau306 bjsC306 (1/200) 3) := by
  obtain ⟨hE1, hE2, hc6, hc2, hc2', hc46, hc8⟩ := exp_bounds_tauGap306
  obtain ⟨h9, h13⟩ := tau3_bounds306
  rw [bjsTau306_four_eq, bjsC306_three, bjsC306_four]
  have e1 : (2.4 - 1.8 : ℝ) = 0.6 := by norm_num
  have e2 : (0.39 : ℝ) ^ 2 = 0.1521 := by norm_num
  have e3 : (0.45 : ℝ) ^ 3 = 0.091125 := by norm_num
  rw [e1, e2, e3]
  generalize bjsTau306 bjsC306 (1/200) 3 = t at h9 h13 ⊢
  have ht : 0 < t := by linarith
  have hu0 : 0 < t⁻¹ := inv_pos.mpr ht
  have hu1 : t⁻¹ ≤ (9:ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
  have hu2 : (13:ℝ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht h13
  norm_num at hu1 hu2
  apply mul_lt_mul_of_pos_left _ ht
  have hb8 : exp 0.8 < 2.72 := by linarith
  have hH1 := mul_nonneg (sub_nonneg.2 hc6) hu0.le
  have hH2 := mul_nonneg (sub_nonneg.2 hc2) hu0.le
  have hH3 := mul_nonneg (sub_nonneg.2 hc46.le) hu0.le
  have hH4 := mul_nonneg (sub_nonneg.2 hb8.le) hu0.le
  have hH5 := mul_nonneg (sub_nonneg.2 hE1.le) hu0.le
  simp only [bjsXi306_eq_inv]
  refine max_lt (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)) (max_lt ?_ ?_) <;> norm_num <;>
    nlinarith [hH1, hH2, hH3, hH4, hH5, exp_pos 0.6]
  
#print axioms tau_gap_n4_tp306

end LeanLab.Cai2002
