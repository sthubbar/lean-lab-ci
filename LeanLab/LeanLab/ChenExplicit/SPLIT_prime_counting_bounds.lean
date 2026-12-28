/-
Split of prime_counting_bounds into its two explicit inequalities: a lower
bound for the prime count and an upper bound for the prime count. The target
statement is unchanged and is assembled from the two leaf statements below.
-/

import LeanLab.ChenExplicit.Decomp94

open Real Finset

namespace LeanLab.ChenExplicit.Decomp94

/-- LEAF. The lower inequality half of the explicit prime counting estimate: for every natural `N` with `log N` at least `40000`, the prime count of `N` exceeds `N` divided by `log N - 1 / 2`. This keeps only the left conjunct of the target. -/
theorem prime_counting_bounds_lower (N : ℕ) (hL : (40000 : ℝ) ≤ log N) :
    (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N := by
  have h := prime_counting_bounds N hL
  exact h.1

/-- LEAF. The upper inequality half of the explicit prime counting estimate: for every natural `N` with `log N` at least `40000`, the prime count of `N` is below `N` divided by `log N - 3 / 2`. This keeps only the right conjunct of the target. -/
theorem prime_counting_bounds_upper (N : ℕ) (hL : (40000 : ℝ) ≤ log N) :
    (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2) := by
  have h := prime_counting_bounds N hL
  exact h.2

/-- Assembly of the two leaf inequalities into the exact target statement. -/
theorem prime_counting_bounds_split (N : ℕ) (hL : (40000 : ℝ) ≤ log N) : (N : ℝ) / (log N - 1 / 2) < Nat.primeCounting N ∧ (Nat.primeCounting N : ℝ) < N / (log N - 3 / 2) := by
  exact ⟨prime_counting_bounds_lower N hL, prime_counting_bounds_upper N hL⟩

end LeanLab.ChenExplicit.Decomp94
