import Mathlib

/-!
Indexed multiplicities in P0045, journal page 775.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- Membership of each nonpole index in the zero set permits arbitrarily
large fibers. Pintz 2006, page 245, Theorem 10 and P0045,
journal page 775, Lemma 4.1 use an enumeration with multiplicity. -/
theorem indexed_fiber_unbounded_of_membership_t939 {α : Type*} [DecidableEq α] (S : Set α)
    (pole z : α) (hz : z ∈ S) (M : ℕ) :
    ∃ f : Fin (M + 2) → α, f 0 = pole ∧ (∀ i, i ≠ 0 → f i ∈ S) ∧
      M < ((Finset.univ.erase (0 : Fin (M + 2))).filter fun i => f i = z).card := by
  classical
  let f (i : Fin (M + 2)) := if i = 0 then pole else z
  refine ⟨f, by simp [f], fun i hi => by simpa [f, hi] using hz, ?_⟩
  have hfull : ((Finset.univ.erase (0 : Fin (M + 2))).filter fun i => f i = z) =
      Finset.univ.erase 0 := by
    refine Finset.filter_true_of_mem fun i hi => ?_
    simp [f, (Finset.mem_erase.mp hi).1]
  rw [hfull, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

end LeanLab.LPZ2007
