import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
The sieve parameter calculation for Halupczok Corollary 1.1.
Journal page 347 display 5.1 and page 349.
https://doi.org/10.5802/jtnb.839
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Real Finset

/-- For the printed interval exponent threshold the sieve admits the
size exponent 4.62 and the choice 0.360 for zeta. The dimension two
bound is strictly below nine throughout the stated range of nu. -/
theorem cor1_weighted_sieve_parameters {θ ν : ℝ}
    (hθ : (933 / 1000 : ℝ) ≤ θ) (hν : 1 < ν) (hνmax : ν ≤ 443 / 100) :
    4 / (2 * θ - 1) < (231 / 50 : ℝ) ∧
      (1 + (9 / 25 : ℝ)) * (231 / 50) - 1 + (2 + 9 / 25) * log (ν / (9 / 25)) -
          2 - (9 / 25) * (((231 / 50 : ℝ) - 2) / ν) < 9 := by
  constructor
  · apply (div_lt_iff₀ (by linarith : 0 < 2 * θ - 1)).2
    linarith
  have hTaylor : (443 / 36 : ℝ) ≤ ∑ i ∈ range 12, (2511 / 1000 : ℝ) ^ i / i.factorial := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have hexp : (443 / 36 : ℝ) ≤ exp (2511 / 1000) :=
    hTaylor.trans (sum_le_exp_of_nonneg (by norm_num) 12)
  have hratio : ν / (9 / 25 : ℝ) ≤ 443 / 36 := by linarith
  have hlog : log (ν / (9 / 25 : ℝ)) ≤ 2511 / 1000 :=
    (log_le_iff_le_exp (by positivity : 0 < ν / (9 / 25))).2 (hratio.trans hexp)
  have hfrac : ((231 / 50 : ℝ) - 2) / (443 / 100 : ℝ) ≤ ((231 / 50 : ℝ) - 2) / ν :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hνmax
  linarith only [hlog, hfrac]

end LeanLab.Halupczok2012
