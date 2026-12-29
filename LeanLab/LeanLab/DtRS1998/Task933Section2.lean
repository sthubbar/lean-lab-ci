/-
AI wrote this Lean code for CODEX task933.
P0037 Section 2 page 206, first method and the displayed E recurrence.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task71Paper

namespace LeanLab.DtRS1998.Section2Coverage

open LeanLab Task71.Paper

/-- CONDITIONAL on the displayed empty start and union recurrence.
P0037 page 206. Index zero is the first prime in the search order. -/
theorem mem_recurrence_iff
    (p : ℕ → ℕ) (Q : Set ℕ) (E : ℕ → Set ℕ)
    (hzero : E 0 = ∅)
    (hstep : ∀ i, E (i + 1) = E i ∪ (fun q => q + p i) '' Q) :
    ∀ i e, e ∈ E i ↔ ∃ j < i, ∃ q ∈ Q, q + p j = e := by
  intro i
  induction i with
  | zero =>
    intro e
    simp [hzero]
  | succ i ih =>
    intro e
    rw [hstep, Set.mem_union, ih]
    constructor
    · rintro (⟨j, hj, q, hq, he⟩ | ⟨q, hq, he⟩)
      · exact ⟨j, Nat.lt_succ_of_lt hj, q, hq, he⟩
      · exact ⟨i, Nat.lt_succ_self i, q, hq, he⟩
    · rintro ⟨j, hj, q, hq, he⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, q, hq, he⟩
      · exact Or.inr ⟨q, hq, he⟩

/-- CONDITIONAL on membership in the finite cover and on prime membership.
P0037 page 206. When the recurrence covers the interval, every even entry
has a Goldbach partition. -/
theorem interval_of_recurrence_cover {B L i : ℕ}
    (p : ℕ → ℕ) (Q : Set ℕ) (E : ℕ → Set ℕ)
    (hzero : E 0 = ∅)
    (hstep : ∀ j, E (j + 1) = E j ∪ (fun q => q + p j) '' Q)
    (hp : ∀ j < i, (p j).Prime) (hq : ∀ q ∈ Q, q.Prime)
    (hcover : ∀ e, B ≤ e → e ≤ B + L → Even e → e ∈ E i) :
    IntervalSum B L := by
  intro e hlo hhi heven
  obtain ⟨j, hj, q, hqQ, he⟩ :=
    (mem_recurrence_iff p Q E hzero hstep i e).mp (hcover e hlo hhi heven)
  exact ⟨q, p j, hq q hqQ, hp j hj, he⟩

#print axioms mem_recurrence_iff
#print axioms interval_of_recurrence_cover

end LeanLab.DtRS1998.Section2Coverage
