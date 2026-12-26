/-
The scalar core leaf of the first general conductor case is false as stated:
theta = 1, eps = 1/10 and A = B = C = 1 satisfy every hypothesis, yet the left side
grows at least like x^(7/5) while the right side is at most K x.  Hence the claimed
eventual inequality fails for every K and x0.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_case1_general_error_algebra

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- Negation of `leaf_wu_R2_case1_general_error_algebra_scalar_core`, witnessed by
theta = 1, epsilon = 1/10, A = B = C = 1. -/
theorem not_leaf_wu_R2_case1_general_error_algebra_scalar_core :
    ¬ (type_of% @leaf_wu_R2_case1_general_error_algebra_scalar_core) := by
  intro h
  obtain ⟨K, hK, x0, H⟩ := h 1 (1 / 10) 1 1 1 (by norm_num) (by norm_num) le_rfl
    one_pos one_pos one_pos
  set x : ℝ := max (max x0 (Real.exp 1)) ((K + 1) ^ ((5 / 2 : ℝ))) with hxdef
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) (le_max_left _ _)
  have hxe : Real.exp 1 ≤ x := le_trans (le_max_right _ _) (le_max_left _ _)
  have hxK : (K + 1) ^ ((5 / 2 : ℝ)) ≤ x := le_max_right _ _
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hpow : (K + 1) ≤ x ^ ((2 / 5 : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hxK (by norm_num : (0:ℝ) ≤ 2 / 5)
    rwa [← Real.rpow_mul (by positivity), show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num,
      Real.rpow_one] at h1
  have key := H x hx0
  set L := Real.log x with hLdef
  have e1 : x ^ ((1 : ℝ) - 1 / 2) * x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) =
      x * x ^ ((2 / 5 : ℝ)) := by
    have h1 : x ^ ((1 : ℝ) - 1 / 2) * x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) =
        x ^ ((1 : ℝ) - 1 / 2 + ((7 * (1 : ℝ) - 5) / 2 - 1 / 10)) :=
      (Real.rpow_add hxpos _ _).symm
    have h2 : x * x ^ ((2 / 5 : ℝ)) = x ^ ((1 : ℝ) + 2 / 5) := by
      rw [Real.rpow_add hxpos, Real.rpow_one]
    rw [h1, h2]
    congr 1; norm_num
  have hb : 0 ≤ x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) := Real.rpow_nonneg hxpos.le _
  have ha : 0 ≤ x ^ ((1 : ℝ) - 1 / 2) := Real.rpow_nonneg hxpos.le _
  simp only [Real.rpow_one] at key
  have hLpos : 0 < L := by linarith
  have h6 : L ^ (1 + 5 : ℝ) = L ^ 6 := by
    rw [show (1 + 5 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h6] at key
  have hL6 : 1 ≤ L ^ 6 := one_le_pow₀ hL
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hR : K * x / L ^ 6 ≤ K * x := div_le_self (by positivity) hL6
  have hLHS : x * x ^ ((2 / 5 : ℝ)) ≤
      4 * 1 * (x ^ ((1 : ℝ) - 1 / 2) / L) *
        (L ^ 3 * (x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) + 1)) := by
    have : L ^ 3 = L * L ^ 2 := by ring
    have e2 : 4 * 1 * (x ^ ((1 : ℝ) - 1 / 2) / L) *
        (L ^ 3 * (x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) + 1)) =
        4 * x ^ ((1 : ℝ) - 1 / 2) * (L ^ 2 * (x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) + 1)) := by
      field_simp
    rw [e2, ← e1]
    have hab : 0 ≤ x ^ ((1 : ℝ) - 1 / 2) * x ^ ((7 * (1 : ℝ) - 5) / 2 - 1 / 10) :=
      mul_nonneg ha hb
    nlinarith [mul_nonneg ha hb, mul_nonneg ha (sub_nonneg.2 hL2),
      mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hL2)]
  have : x * x ^ ((2 / 5 : ℝ)) ≤ K * x := by
    simp only [Real.rpow_one] at *
    linarith
  nlinarith

end LeanLab.Cai2002
