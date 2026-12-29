/-
Split of the short interval exceptional set log-saving bound for k = 2 into a
small-shift estimate and a fixed-shift estimate, with the larger shifts obtained
by monotonicity. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.StatementsA

namespace LeanLab.Languasco2004.EncA
open Real Filter Topology Polynomial
open LeanLab.LanguascoPerelli1996 (EH)

attribute [local instance] Classical.propDecidable

/-- LEAF: the small-shift step supplies the log-saving bound at the base exponent
7/24 plus every positive shift strictly below one thousandth. -/
theorem leaf_perelliPintzMikawa_small_shift_log_bound :
    ∀ ε : ℝ, 0 < ε → ε < (1 : ℝ) / 1000 → LogFrom (EkH 2) (7 / 24 + ε) := by
  sorry

/-- LEAF: the fixed-shift step supplies the log-saving bound at the base exponent
7/24 plus the single shift one thousandth. -/
theorem leaf_perelliPintzMikawa_fixed_shift_log_bound :
    LogFrom (EkH 2) (7 / 24 + (1 : ℝ) / 1000) := by
  sorry

/-- Assembly of the short interval log-saving bound from the small-shift and
fixed-shift estimates. -/
theorem perelliPintzMikawa_split : Theorem2_2 := by
  unfold Theorem2_2 ShortLog
  intro ε hε
  by_cases hsmall : ε < (1 : ℝ) / 1000
  · exact leaf_perelliPintzMikawa_small_shift_log_bound ε hε hsmall
  · have hle : 7 / 24 + (1 : ℝ) / 1000 ≤ 7 / 24 + ε := by
      have hge : (1 : ℝ) / 1000 ≤ ε := le_of_not_gt hsmall
      linarith
    exact LogFrom_mono hle leaf_perelliPintzMikawa_fixed_shift_log_bound
