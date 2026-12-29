/-
Split of the short interval exceptional set bound for primes plus k-th powers into
the k = 2 case and the k at least 3 case, each at a small positive shift below one
thousandth and at the fixed shift one thousandth, with larger shifts obtained by
monotonicity. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the small-shift step at k = 2 supplies the log-saving bound at the base
exponent 7/24 plus every positive shift strictly below one thousandth. -/
theorem leaf_perelliZaccagnini_k2_small_shift :
    ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 1000 → LogFrom (EkH 2) (7 / 24 + ε) := by
  sorry

/-- LEAF: the fixed-shift step at k = 2 supplies the log-saving bound at the base
exponent 7/24 plus the single shift one thousandth. -/
theorem leaf_perelliZaccagnini_k2_fixed_shift :
    LogFrom (EkH 2) (7 / 24 + (1 : ℝ) / 1000) := by
  sorry

/-- LEAF: the small-shift step for k at least 3 supplies the log-saving bound at
7/12 * (1 - 1/k) plus every positive shift strictly below one thousandth. -/
theorem leaf_perelliZaccagnini_general_small_shift :
    ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 1000 →
      LogFrom (EkH k) (7 / 12 * (1 - 1 / (k : ℝ)) + ε) := by
  sorry

/-- LEAF: the fixed-shift step for k at least 3 supplies the log-saving bound at
7/12 * (1 - 1/k) plus the single shift one thousandth. -/
theorem leaf_perelliZaccagnini_general_fixed_shift :
    ∀ k : ℕ, 3 ≤ k →
      LogFrom (EkH k) (7 / 12 * (1 - 1 / (k : ℝ)) + (1 : ℝ) / 1000) := by
  sorry

/-- Assembly of the short interval log-saving bound from the k = 2 and k at least 3,
small-shift and fixed-shift estimates. -/
theorem perelliZaccagnini_split : Theorem2_3 := by
  unfold Theorem2_3 ShortLog
  intro k hk ε hε
  by_cases hsmall : ε < (1 : ℝ) / 1000
  · by_cases h2 : k = 2
    · subst k
      have hre : 7 / 12 * (1 - 1 / ((2 : ℕ) : ℝ)) + ε = 7 / 24 + ε := by norm_num
      rw [hre]
      exact leaf_perelliZaccagnini_k2_small_shift ε hε hsmall
    · have hk3 : 3 ≤ k := by omega
      exact leaf_perelliZaccagnini_general_small_shift k hk3 ε hε hsmall
  · have hge : (1 : ℝ) / 1000 ≤ ε := le_of_not_gt hsmall
    have hmono : LogFrom (EkH k) (7 / 12 * (1 - 1 / (k : ℝ)) + (1 : ℝ) / 1000) := by
      by_cases h2 : k = 2
      · subst k
        have hre : 7 / 12 * (1 - 1 / ((2 : ℕ) : ℝ)) + (1 : ℝ) / 1000 =
            7 / 24 + (1 : ℝ) / 1000 := by norm_num
        rw [hre]
        exact leaf_perelliZaccagnini_k2_fixed_shift
      · have hk3 : 3 ≤ k := by omega
        exact leaf_perelliZaccagnini_general_fixed_shift k hk3
    exact LogFrom_mono (by linarith) hmono
