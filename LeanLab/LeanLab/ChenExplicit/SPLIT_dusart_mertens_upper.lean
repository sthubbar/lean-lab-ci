/-
Split of the Mertens product upper bound `dusart_mertens_upper`.
The argument separates the short range up to 10372 from the large range beyond it.
On the large range it combines the logarithm of the finite product, an explicit
lower bound for the reciprocal prime sum, a tail comparison for the second order
logarithmic factors, and one real-variable comparison.
-/
import LeanLab.ChenExplicit.MertensProduct260

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.Mertens260

/-- LEAF: the short range step, checking the product bound directly for all real
`x` with `1 < x` and `x ≤ 10372`. -/
theorem leaf_small_range (x : ℝ) (hx : 1 < x) (hxle : x ≤ 10372) :
    (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  sorry

/-- LEAF: the logarithm step, rewriting the logarithm of the finite product at
most `x` as the sum of the logarithms of its factors. -/
theorem leaf_log_prod_eq (x : ℝ) (hx : 1 < x) :
    log (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) =
      ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, log (1 - 1 / (p : ℝ)) := by
  sorry

/-- LEAF: the reciprocal prime sum step, giving the explicit lower estimate
with the Euler constant and the convergent prime correction series for `x ≥ 10372`. -/
theorem leaf_reciprocal_sum_lower (x : ℝ) (hx : 10372 ≤ x) :
    log (log x) +
        (eulerMascheroniConstant +
          ∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
      1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3) ≤
    ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p := by
  sorry

/-- LEAF: the tail step, bounding the finite sum of the second order logarithmic
factors by its full series plus the explicit tail term `2 / x` for `x ≥ 10372`. -/
theorem leaf_log_factor_tail (x : ℝ) (hx : 10372 ≤ x) :
    (∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime,
        (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) ≤
      (∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
        2 / x := by
  sorry

/-- LEAF: the real-variable step, comparing the accumulated error terms with
the logarithmic factor in the bound for `x ≥ 10372`. -/
theorem leaf_error_comparison (x : ℝ) (hx : 10372 ≤ x) :
    1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) + 2 / x ≤
      log (1 + 1 / (5 * log x ^ 2)) := by
  sorry

/-- Assembly of the split bound from the five leaves above, without any `sorry`. -/
theorem dusart_mertens_upper_split (x : ℝ) (hx : 1 < x) :
    (∏ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
  by_cases hxle : x ≤ 10372
  · exact leaf_small_range x hx hxle
  · have hx0 : (10372 : ℝ) ≤ x := by linarith [not_le.mp hxle]
    have hlogpos : 0 < log x := Real.log_pos (by linarith)
    let S := (range (⌊x⌋₊ + 1)).filter Nat.Prime
    have hprodpos : 0 < ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
      apply prod_pos
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
      have hle : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hlogeq := leaf_log_prod_eq x hx
    have hsumlow := leaf_reciprocal_sum_lower x hx0
    have htail := leaf_log_factor_tail x hx0
    have herr := leaf_error_comparison x hx0
    have hsplit : (∑ p ∈ S, log (1 - 1 / (p : ℝ))) =
        -(∑ p ∈ S, (1 : ℝ) / p) +
          ∑ p ∈ S, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
      rw [sum_add_distrib]
      ring
    have hlogupper : (∑ p ∈ S, log (1 - 1 / (p : ℝ))) ≤
        -eulerMascheroniConstant + -log (log x) +
          log (1 + 1 / (5 * log x ^ 2)) := by
      calc
        (∑ p ∈ S, log (1 - 1 / (p : ℝ)))
            = -(∑ p ∈ S, (1 : ℝ) / p) +
                ∑ p ∈ S, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := hsplit
        _ ≤ -(log (log x) +
                (eulerMascheroniConstant +
                  ∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) -
              1 / (10 * log x ^ 2) - 4 / (15 * log x ^ 3)) +
              ((∑' n : ℕ, (if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0)) +
                2 / x) := by
            exact add_le_add (neg_le_neg hsumlow) htail
        _ = -eulerMascheroniConstant + -log (log x) +
              1 / (10 * log x ^ 2) + 4 / (15 * log x ^ 3) + 2 / x := by ring
        _ ≤ -eulerMascheroniConstant + -log (log x) +
              log (1 + 1 / (5 * log x ^ 2)) := by linarith [herr]
    have hprodlog : log (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
        -eulerMascheroniConstant + -log (log x) +
          log (1 + 1 / (5 * log x ^ 2)) := by
      rw [hlogeq]
      exact hlogupper
    change (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤
      exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2))
    calc
      (∏ p ∈ S, (1 - 1 / (p : ℝ)))
          = exp (log (∏ p ∈ S, (1 - 1 / (p : ℝ)))) := (Real.exp_log hprodpos).symm
      _ ≤ exp (-eulerMascheroniConstant + -log (log x) +
            log (1 + 1 / (5 * log x ^ 2))) := Real.exp_le_exp.mpr hprodlog
      _ = exp (-eulerMascheroniConstant) / log x * (1 + 1 / (5 * log x ^ 2)) := by
            have hFpos : 0 < 1 + 1 / (5 * log x ^ 2) := by positivity
            have hlin : (0 : ℝ) < 1 / log x := by positivity
            rw [show -eulerMascheroniConstant + -log (log x) +
                  log (1 + 1 / (5 * log x ^ 2)) =
                -eulerMascheroniConstant +
                  log ((1 / log x) * (1 + 1 / (5 * log x ^ 2))) by
              rw [Real.log_mul hlin.ne' hFpos.ne', Real.log_div one_ne_zero hlogpos.ne']
              norm_num
              ring]
            rw [Real.exp_add, Real.exp_log (mul_pos hlin hFpos)]
            field_simp [hlogpos.ne']

end LeanLab.ChenExplicit.Mertens260
