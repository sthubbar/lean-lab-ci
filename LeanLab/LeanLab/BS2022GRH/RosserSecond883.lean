/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The even stopping recurrence at index two.
Nathanson, Additive Number Theory, Lemma 9.4 p. 244, display 9.14.
https://doi.org/10.1007/978-1-4757-3845-2 -/
import LeanLab.BS2022GRH.RosserRecursion883

namespace LeanLab.BS2022GRH.RosserSecond883

open Finset Classical Decomp327a

/-- The second stopping term is the sum of the first stopping terms
after choosing the largest prime and dividing the level by it. -/
theorem stoppingTerm_two_recursion (S : Finset ℕ) (D : ℝ) (g : ℕ → ℝ)
    (hpos : ∀ p ∈ S, 0 < p) :
    stoppingTerm S D g 2 =
      ∑ p ∈ S, g p * stoppingTerm (S.filter (fun q => q < p)) (D / (p : ℝ)) g 1 := by
  simpa using RosserRecursion883.stoppingTerm_recursion S D g 0 hpos

#print axioms stoppingTerm_two_recursion

end LeanLab.BS2022GRH.RosserSecond883
