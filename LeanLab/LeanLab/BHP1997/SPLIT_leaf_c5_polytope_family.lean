/-
Split of `leaf_c5_polytope_family` in `SplitLeafUpperTerminalSchedule`.
An unused C5 slot is the empty polytope cut out by the single non-strict linear
inequality zero at most minus one. The leaves evaluate the zero linear form and
the inconsistent bound, and the assembly supplies the twelve empty slots.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_upper_terminal_schedule

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

/-- LEAF: the evaluation step. The linear form with all zero coefficients sums to
zero at every point of the five-dimensional exponent space. -/
theorem leaf_c5_zero_form_eq_zero (α : Fin 5 → ℝ) :
    ∑ i : Fin 5, (0 : ℝ) * α i = 0 := by
  simp

/-- LEAF: the inconsistent bound step. Zero is not at most minus one in the
reals, so the empty half-space inequality has no solution. -/
theorem leaf_c5_zero_not_le_neg_one : ¬ ((0 : ℝ) ≤ (-1 : ℝ)) := by
  norm_num

/-- LEAF: the quantifier evaluation step. A single non-strict linear inequality
indexed by the one-point index type Fin 1 is the same condition as the
zero-coefficient linear form being at most minus one. -/
theorem leaf_c5_empty_form_iff (α : Fin 5 → ℝ) :
    (∀ l : Fin 1, ∑ i : Fin 5, (fun _ _ => (0 : ℝ)) l i * α i ≤
      (fun _ => (-1 : ℝ)) l) ↔
      (∑ i : Fin 5, (0 : ℝ) * α i ≤ (-1 : ℝ)) := by
  constructor
  · intro h
    exact h 0
  · intro h l
    fin_cases l
    simpa using h

/-- The empty C5 family satisfies the sealed polytope constraint. Each of the
twelve slots is cut out by one impossible non-strict linear inequality, and its
containment in the region is vacuous. -/
theorem leaf_c5_polytope_family_split :
    ∃ (D5 : Fin 12 → (Fin 5 → ℝ) → Prop),
      ∀ r, (∀ α, D5 r α → α ∈ {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
          α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
          0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}) ∧
        ∃ (l : ℕ) (a : Fin l → Fin 5 → ℝ) (b : Fin l → ℝ),
          ∀ α, D5 r α ↔ ∀ j, ∑ i, a j i * α i ≤ b j := by
  let D5 : Fin 12 → (Fin 5 → ℝ) → Prop := fun _ α =>
    ∀ l : Fin 1, ∑ i, (fun _ _ => (0 : ℝ)) l i * α i ≤ (fun _ => (-1 : ℝ)) l
  refine ⟨D5, fun r => ⟨?_, ?_⟩⟩
  · intro α hα
    have h1 : ∑ i : Fin 5, (0 : ℝ) * α i ≤ (-1 : ℝ) :=
      (leaf_c5_empty_form_iff α).mp hα
    rw [leaf_c5_zero_form_eq_zero α] at h1
    exact absurd h1 leaf_c5_zero_not_le_neg_one
  · exact ⟨1, fun _ _ => (0 : ℝ), fun _ => (-1 : ℝ), fun α => Iff.rfl⟩

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
