/-
Split of the short interval exceptional set bound for primes plus k-th powers into
the positivity and range checks for a fixed parameter, the estimate at k equal to two,
and the estimate for every k at least three. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the parameter delta equal to one thousandth is positive. -/
theorem leaf_languasco2004b_delta_positive : (0 : ℝ) < (1 : ℝ) / 1000 := by
  norm_num

/-- LEAF: for every integer k at least two, the base exponent
7/12 * (1 - 1/k) shifted by the fixed parameter one thousandth stays strictly below one. -/
theorem leaf_languasco2004b_base_range :
    ∀ k : ℕ, 2 ≤ k → 7 / 12 * (1 - 1 / (k : ℝ)) + (1 : ℝ) / 1000 < 1 := by
  intro k hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
  have hlt : 7 / 12 * (1 - 1 / (k : ℝ)) < 7 / 12 := by nlinarith
  linarith

/-- LEAF: the short interval exceptional count for k equal to two obeys the power saving
estimate at the shifted base exponent 7/24 + 1/1000 with saving 1/5000. -/
theorem leaf_languasco2004b_estimate_k2 :
    PS (EkH 2) (7 / 24 + (1 : ℝ) / 1000) ((1 : ℝ) / 5000) := by
  sorry

/-- LEAF: for every integer k at least three, the short interval exceptional count obeys
the power saving estimate at the shifted base exponent 7/12 * (1 - 1/k) + 1/1000 with
saving (1/1000) / (5 * 2^(k-2)). -/
theorem leaf_languasco2004b_estimate_general :
    ∀ k : ℕ, 3 ≤ k →
      PS (EkH k) (7 / 12 * (1 - 1 / (k : ℝ)) + (1 : ℝ) / 1000)
        ((1 : ℝ) / 1000 / (5 * 2 ^ (k - 2))) := by
  sorry

/-- Assembly of the short interval exceptional set bound from the parameter checks and
the two fixed parameter estimates. -/
theorem languasco2004b_split : Theorem2_4 := by
  intro k hk
  unfold PSdelta
  refine ⟨(1 : ℝ) / 1000, leaf_languasco2004b_delta_positive, ?_, ?_⟩
  · simpa using leaf_languasco2004b_base_range k hk
  · by_cases h2 : k = 2
    · subst k
      have hre : 7 / 12 * (1 - 1 / ((2 : ℕ) : ℝ)) + 1 * ((1 : ℝ) / 1000) =
          7 / 24 + (1 : ℝ) / 1000 := by norm_num
      have hse : (1 : ℝ) / 1000 / (5 * 2 ^ ((2 : ℕ) - 2)) = (1 : ℝ) / 5000 := by norm_num
      rw [hre, hse]
      exact leaf_languasco2004b_estimate_k2
    · have hk3 : 3 ≤ k := by omega
      have h := leaf_languasco2004b_estimate_general k hk3
      simpa only [one_mul] using h
