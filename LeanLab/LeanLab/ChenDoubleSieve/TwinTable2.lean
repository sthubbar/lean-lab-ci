import LeanLab.ChenDoubleSieve.FunctionalStatements

/-!
# Parameter and decimal checks for Wu's twin prime bounds

Source: https://arxiv.org/abs/0705.1652, pages 32 and 47.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ChenDoubleSieve.TwinTable2

open Wu04Functional

/-- Table 2 on page 32 supplies admissible parameters for Proposition 4 in its first
four rows and for Proposition 3 in its last six rows. -/
theorem table2_admissible :
    (∀ i : Fin 4, Admissible4 (![⟨2.1, 4.93, 3.62, 2.86, 2.34⟩,
      ⟨2.2, 4.91, 3.62, 2.85, 2.33⟩, ⟨2.3, 5.00, 3.63, 2.82, 2.30⟩,
      ⟨2.4, 4.52, 3.64, 2.87, 2.40⟩] i)) ∧
    (∀ i : Fin 6, Admissible3 (![2.5, 2.6, 2.7, 2.8, 2.9, 3.0] i)
      (![3.72, 3.62, 3.49, 3.35, 3.19, 3.00] i)) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [Admissible4, Admissible3, alpha, Fin.forall_fin_succ]
  · intro i
    fin_cases i <;> norm_num [Admissible3]

/-- The printed product at the end of page 32 is at most the displayed bound
3.39951. Its exact value exceeds 3.399. -/
theorem section8_printed_coefficient :
    (3.5 : ℝ) * (1 - 0.0287117) = 3.39950905 ∧
      (3.399 : ℝ) < 3.39950905 ∧ (3.39950905 : ℝ) ≤ 3.39951 := by
  norm_num

/-- The printed decimal expression at the end of page 47 clears 1.104.
Its exact value falls short of the displayed strict comparison with 1.10409. -/
theorem section11_printed_coefficient :
    (4 * 5.894705 - 1.611441 - 7.921437 - 6.736885 +
      0.270916 + 0.913995 - 2 * 0.000124 - 2 * 0.145114 -
      1.790090 - 1.930545 - 0.006814 - 0.059690) / (4 : ℝ) = 1.10408825 ∧
      (1.104 : ℝ) < 1.10408825 ∧ (1.10408825 : ℝ) < 1.10409 := by
  norm_num

end LeanLab.ChenDoubleSieve.TwinTable2
