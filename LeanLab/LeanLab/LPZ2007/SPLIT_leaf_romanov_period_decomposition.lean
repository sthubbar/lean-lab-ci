import LeanLab.LPZ2007.SPLIT_kpBound

open Finset Real MeasureTheory
open Classical
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- LEAF: Step 1 of the proof, the convergence of the Romanov series
`∑' d, romanovTerm d`, which allows the terms to be regrouped by period. -/
theorem leaf_romanov_summable : Summable romanovTerm := by
  sorry

/-- LEAF: Step 2 of the proof, identifying the finite divisor sum at each
period `e` in `1` to `4` with the corresponding class sum over all natural
numbers whose period is exactly `e`. -/
theorem leaf_romanov_finite_period_eq :
    (∑ e ∈ Icc (1 : ℕ) 4,
      ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
        fd d / e) =
    ∑ e ∈ Icc (1 : ℕ) 4,
      ∑' d : ℕ, if OddSqf d ∧ xi d = e then romanovTerm d else 0 := by
  sorry

/-- LEAF: Step 3 of the proof, splitting the sum of terms whose period is at
most four into the four exact-period classes. -/
theorem leaf_romanov_low_period_sum :
    (∑' d : ℕ, if xi d ≤ 4 then romanovTerm d else 0) =
      ∑ e ∈ Icc (1 : ℕ) 4,
        ∑' d : ℕ, if OddSqf d ∧ xi d = e then romanovTerm d else 0 := by
  sorry

/-- LEAF: Step 4 of the proof, splitting the convergent Romanov series into
the terms with period at most four and the tail with period greater than
four. -/
theorem leaf_romanov_tsum_split_at_four (hsum : Summable romanovTerm) :
    (∑' d : ℕ, romanovTerm d) =
      (∑' d : ℕ, if xi d ≤ 4 then romanovTerm d else 0) +
        ∑' d : ℕ, if 4 < xi d then romanovTerm d else 0 := by
  sorry

/-- Assembly of the four leaves into the period decomposition identity. -/
theorem leaf_romanov_period_decomposition_split :
    (∑' d : ℕ, romanovTerm d) =
      (∑ e ∈ Icc (1 : ℕ) 4,
        ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
          fd d / e) +
        ∑' d : ℕ, if 4 < xi d then romanovTerm d else 0 := by
  have hsum : Summable romanovTerm := leaf_romanov_summable
  rw [leaf_romanov_tsum_split_at_four hsum, leaf_romanov_low_period_sum,
    ← leaf_romanov_finite_period_eq]

end LeanLab.LPZ2007
