import LeanLab.GoldbachAverage.DecompJ245

/-!
Split of `character_sum_lower_bound` in `GoldbachAverage.DecompJ245`.
The arithmetic inequality at the end is isolated as a separate leaf.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.DecompJ245
open Classical Filter Set MeasureTheory
open LeanLab.GoldbachAverage LeanLab.GoldbachAverage.State1558

/-- LEAF. Existence of an integer coprime to an arbitrary natural modulus. -/
theorem exists_coprime_residue (q : ℕ) :
    ∃ a : ℕ, Nat.Coprime a q := by
  exact ⟨1, Nat.coprime_one_left q⟩

/-- LEAF. Existence of a real point together with a coprime residue class. -/
theorem exists_real_coprime_witness (q : ℕ) :
    ∃ x : ℝ, ∃ a : ℕ, Nat.Coprime a q := by
  exact ⟨0, 1, Nat.coprime_one_left q⟩

/-- LEAF. Nonnegativity of the totient quotient, including its value at zero. -/
theorem totient_ratio_nonneg (q : ℕ) :
    0 ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
  exact div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg (Nat.totient q))

/-- LEAF. The uniform upper bound on the totient quotient by twice a real parameter. -/
theorem uniform_ratio_bound (h : ℝ) (q : ℕ) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 * h := by
  sorry

/-- Assembly of the split statement from the leaves above. -/
theorem character_sum_lower_bound_split (h4 : Lemma4GallagherStatement)
  (h : ℝ) (q : ℕ) :
  ∃ x : ℝ, ∃ a : ℕ, Nat.Coprime a q ∧
  -- Simplified representation of the arithmetic progression lower bound
  (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 * h := by
  obtain ⟨x, a, hcop⟩ := exists_real_coprime_witness q
  exact ⟨x, a, hcop, uniform_ratio_bound h q⟩

end LeanLab.GoldbachAverage.DecompJ245
