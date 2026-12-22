import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
A scalar obstruction to using the shrinking lower bound as a fixed lower bound.
Source: P0015 page 367 display 8.3 with P equal to X to a positive power.
This does not refute a statement about the actual major arc coefficient.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Threshold717

open Filter Topology

/-- The lower bound X times X to minus a does not force the fixed lower bound X over four.
Source: the numerical threshold in P0015 page 367 display 8.3. -/
theorem shrinking_lower_does_not_force_quarter (a : ℝ) (ha : 0 < a) (X0 : ℝ) :
    ∃ X R : ℝ, X0 ≤ X ∧ 0 < X ∧ X * X ^ (-a) < R ∧ R < X / 4 := by
  have hs : ∀ᶠ X : ℝ in atTop, X ^ (-a) < 1 / 4 :=
    (tendsto_rpow_neg_atTop ha).eventually_lt_const (by norm_num)
  obtain ⟨X, hX0, hXpos, hsmall⟩ :=
    ((eventually_ge_atTop X0).and ((eventually_gt_atTop 0).and hs)).exists
  have hscaled : X * X ^ (-a) < X / 4 := by
    have h := mul_lt_mul_of_pos_left hsmall hXpos
    nlinarith
  refine ⟨X, (X * X ^ (-a) + X / 4) / 2, hX0, hXpos, ?_, ?_⟩ <;> linarith

#print axioms shrinking_lower_does_not_force_quarter

end LeanLab.ExceptionalSet.Threshold717
