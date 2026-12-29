import LeanLab.GoldbachShort78.DecompJ346

open LeanLab.GoldbachShort78

namespace LeanLab.GoldbachShort78

/-- LEAF row one: for every allowed epsilon and every integer n at or above some
threshold greater than one, the count of primes between n minus n to the power
0.524 plus epsilon and n is strictly larger than 0.209 times n to that power
divided by log n. This is the first row inequality on its own, strictly weaker
than the sealed conjunction of the two rows. -/
theorem li_theorem_two_lower_step_row_524 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.001 → ∃ X : ℝ, 1 < X ∧ ∀ n : ℕ, X ≤ n →
      (0.209 : ℝ) * (n : ℝ) ^ (0.524 + ε : ℝ) / Real.log n <
        ((primeInterval ((n : ℝ) - (n : ℝ) ^ (0.524 + ε : ℝ)) n).card : ℝ) := by
  sorry

/-- LEAF row two: for every allowed epsilon and every integer n at or above some
threshold greater than one, the count of primes between n minus n to the power
0.525 plus epsilon and n is strictly larger than 0.249 times n to that power
divided by log n. This is the second row inequality on its own, strictly weaker
than the sealed conjunction of the two rows. -/
theorem li_theorem_two_lower_step_row_525 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 0.001 → ∃ X : ℝ, 1 < X ∧ ∀ n : ℕ, X ≤ n →
      (0.249 : ℝ) * (n : ℝ) ^ (0.525 + ε : ℝ) / Real.log n <
        ((primeInterval ((n : ℝ) - (n : ℝ) ^ (0.525 + ε : ℝ)) n).card : ℝ) := by
  sorry

/-- Assembly of the two row leaves into the sealed statement, taking the larger
of the two thresholds so that both inequalities hold for every integer n at or
above it. -/
theorem li_theorem_two_lower_split : LiTheoremTwoLower := by
  unfold LiTheoremTwoLower
  intro ε hε hε001
  obtain ⟨X₁, hX₁, hcount₁⟩ := li_theorem_two_lower_step_row_524 ε hε hε001
  obtain ⟨X₂, hX₂, hcount₂⟩ := li_theorem_two_lower_step_row_525 ε hε hε001
  refine ⟨max X₁ X₂, lt_of_lt_of_le hX₁ (le_max_left _ _), ?_⟩
  intro n hn
  exact ⟨hcount₁ n (le_trans (le_max_left _ _) hn),
    hcount₂ n (le_trans (le_max_right _ _) hn)⟩

end LeanLab.GoldbachShort78
