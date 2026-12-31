import LeanLab.LPZ2007.Statements
import LeanLab.LPZ2007.RomanovPeriod780

open Finset Real MeasureTheory
open Classical
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- LEAF: Step 1 of the proof: group the Romanov series by the exact period of
two modulo d, so the total equals the finite contribution of periods one to
four plus the remaining terms whose period is greater than four. -/
theorem leaf_romanov_period_decomposition :
    (∑' d : ℕ, romanovTerm d) =
      (∑ e ∈ Icc (1 : ℕ) 4,
        ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
          fd d / e) +
        ∑' d : ℕ, if 4 < xi d then romanovTerm d else 0 := by
  exact romanov_period_decomposition780 4

/-- LEAF: Step 2 of the proof: evaluate the finite contribution of the first
four periods exactly as 26/15, including the composite modulus 15 at period
four. -/
theorem leaf_romanov_four_period_sum :
    (∑ e ∈ Icc (1 : ℕ) 4,
      ∑ d ∈ (2 ^ e - 1).divisors.filter (fun d => OddSqf d ∧ xi d = e),
        fd d / e) =
      26 / 15 := by
  exact romanov_four_periods780

/-- LEAF: Step 3 of the proof: bound the remaining mass with period greater
than four by 3067/15000, the exact threshold that leaves 1.9378 after adding
26/15. -/
theorem leaf_romanov_tail_after_four_le :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) ≤ 3067 / 15000 := by
  sorry

/-- CONDITIONAL ON the three LEAF sorries above. Assembly of the three
leaves into the bound. -/
theorem kpBound_split : KPBound := by
  unfold KPBound
  rw [leaf_romanov_period_decomposition, leaf_romanov_four_period_sum]
  linarith [leaf_romanov_tail_after_four_le]

end LeanLab.LPZ2007
