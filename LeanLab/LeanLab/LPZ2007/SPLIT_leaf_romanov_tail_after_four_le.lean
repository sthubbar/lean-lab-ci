import LeanLab.LPZ2007.SPLIT_kpBound

open Finset Real MeasureTheory
open Classical
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.LPZ2007

/-- LEAF: Step 1 of the proof: separate the exact period five row from the
remaining terms whose period is greater than five. -/
theorem leaf_romanov_period_five_split_e1649e6c :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) ≤
      (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
        fd d / 5) +
        ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 := by
  simpa using leaf_romanov_period_five_split

/-- LEAF: Step 2 of the proof: evaluate the finite period five row as 1/145,
with the modulus 31 supplying its only nonzero term. -/
theorem leaf_romanov_period_five_sum_e1649e6c :
    (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
      fd d / 5) = 1 / 145 := by
  simpa using leaf_romanov_period_five_sum

/-- LEAF: Step 3 of the proof: bound the remaining mass with period greater
than five by 85943/435000. -/
theorem leaf_romanov_tail_after_five_le_e1649e6c :
    (∑' d : ℕ, if 5 < xi d then romanovTerm d else 0) ≤ 85943 / 435000 := by
  simpa using leaf_romanov_tail_after_five_le

/-- CONDITIONAL ON the three LEAF sorries above. Assembly of the three
leaves into the bound after period four. -/
theorem leaf_romanov_tail_after_four_le_split :
    (∑' d : ℕ, if 4 < xi d then romanovTerm d else 0) ≤ 3067 / 15000 := by
  calc
    _ ≤ (∑ d ∈ (2 ^ 5 - 1).divisors.filter (fun d => OddSqf d ∧ xi d = 5),
        fd d / 5) + ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 :=
      leaf_romanov_period_five_split_e1649e6c
    _ = 1 / 145 + ∑' d : ℕ, if 5 < xi d then romanovTerm d else 0 := by
      rw [leaf_romanov_period_five_sum_e1649e6c]
    _ ≤ 1 / 145 + 85943 / 435000 := by
      linarith [leaf_romanov_tail_after_five_le_e1649e6c]
    _ = 3067 / 15000 := by norm_num

end LeanLab.LPZ2007
