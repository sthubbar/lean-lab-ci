import LeanLab.BHP1997.SPLIT_leaf_upper_terminal_schedule

namespace LeanLab.BHP1997.Recut884_T131DiscardedSplit1208

open Classical Filter MeasureTheory DecompC165b Decomp312c Decomp132
open Task308 MinorantDefs1208
open scoped BigOperators

/-- LEAF: the fiber predicate is identically false pointwise when the discarded family is empty, giving the pointwise vanishing identity for every scale and every divisor tuple. -/
theorem leaf_c7_pointwise_vanishing (x : ℝ) (k : ℕ) (n : Fin 8 → ℕ) :
    ((∏ i, n i) = k ∧
      (fun (_ : Fin 7 → ℝ) => False)
        (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x)) ↔ False := by
  constructor
  · intro h
    exact h.2
  · intro h
    cases h

/-- LEAF: a finite filter whose predicate fails on every member of its base set is empty. -/
theorem leaf_c7_filter_eq_empty {Q : (Fin 8 → ℕ) → Prop} [DecidablePred Q]
    (s : Finset (Fin 8 → ℕ)) (h : ∀ a ∈ s, ¬ Q a) : s.filter Q = ∅ := by
  classical
  exact (Finset.filter_eq_nil).2 h

/-- LEAF: an empty finite set of eight-tuples has cardinality at most zero. -/
theorem leaf_c7_empty_card_le_zero (s : Finset (Fin 8 → ℕ)) (h : s = ∅) : s.card ≤ 0 := by
  simpa [h] using (Nat.le_refl 0)

theorem leaf_c7_fiber_multiplicity_split
: ∃ (D7 : (Fin 7 → ℝ) → Prop) (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ), ∀ x k, ∀ u ∈ (k : ℕ).divisors, (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter (fun n => (∏ i, n i) = k ∧ D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧ (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M := by
  classical
  refine ⟨fun (_ : Fin 7 → ℝ) => False, fun _ _ => (0 : ℝ), 0, ?_⟩
  intro x k u hu
  refine leaf_c7_empty_card_le_zero ?_ ?_
  apply leaf_c7_filter_eq_empty
  intro p hp hQ
  simp only [Finset.mem_filter] at hp
  exact (leaf_c7_pointwise_vanishing x k p).mp hp.2

end LeanLab.BHP1997.Recut884_T131DiscardedSplit1208
