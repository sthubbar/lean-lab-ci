import LeanLab.HelfgottMajor.SPLIT_tail_mass_window_nonneg_shift
import LeanLab.HelfgottMajor.SPLIT_book_tail_pair_budget

/-!
Split of `SplitGaussian123.tail_window_pair_budget_le`, FREE-nv-13 task5858.

The argument identifies the upstream envelope with `S16LargeSide.bookEnv`, applies the
paired envelope budget with the small-side allowance reserved, and then absorbs that
allowance into the exponential tail integral. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- LEAF. Envelope identification step: the upstream `windowBookEnv` is definitionally the
same decreasing majorant as `S16LargeSide.bookEnv`, so the existing paired integral estimate
applies without changing the integrand or its cutoff value. -/
theorem windowBookEnv_eq_bookEnv_F5858 (δ t : ℝ) :
    windowBookEnv δ t = S16LargeSide.bookEnv δ t := by
  sorry

/-- LEAF. Paired budget step: seven twelfths of the envelope density integral and its kept
boundary error fit in the full tail budget with `S11TailSplit.smallBound` still reserved.
This isolates the analytic envelope comparison from the final small-side absorption. -/
theorem tail_window_pair_book_budget_F5858 (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    (7 / 12) * ((∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) +
        2 * windowBookEnv δ T * ZeroCount1623.bookError q T) ≤
      4.226 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) - S11TailSplit.smallBound q δ T := by
  sorry

/-- LEAF. Small-side absorption step: the reserved allowance is at most the target's
`10 ^ (-6)` multiple of the exponential tail integral, leaving exactly the sealed budget
when it is added back to the paired estimate. -/
theorem tail_window_smallBound_le_F5858 (q : ℕ) [NeZero q] (δ T : ℝ)
    (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) :
    S11TailSplit.smallBound q δ T ≤
      (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T := by
  sorry

/-- Assembly of the split, FREE-nv-13 task5858. Add the small-side estimate to the paired
budget and cancel the reserved allowance. -/
theorem tail_window_pair_budget_le_F5858 (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : 0 < δ) (hT : max (4 * π ^ 2 * δ) 100 ≤ T) : (7 / 12) * ((∫ t in Set.Ioi T, windowBookEnv δ t * TailIntegral123.countDensity q t) + 2 * windowBookEnv δ T * ZeroCount1623.bookError q T) + (1 / 10 ^ 6 : ℝ) * TailIntegral123.expTailIntegral q T ≤ 4.226 * (TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T) := by
  have hp := tail_window_pair_book_budget_F5858 q δ T hδ hT
  have hs := tail_window_smallBound_le_F5858 q δ T hδ hT
  linarith

end LeanLab.HelfgottMajor.SplitGaussian123
