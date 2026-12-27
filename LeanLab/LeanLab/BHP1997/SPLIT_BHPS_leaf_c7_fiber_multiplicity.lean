/-
Job BHPS, Opus wave. Proof of the leaf `leaf_c7_fiber_multiplicity` of
LeanLab.BHP1997.SPLIT_leaf_upper_terminal_schedule, stated in namespace
LeanLab.BHP1997.Recut884_T131DiscardedSplit1208.

VERBATIM COPY: the target module has an import closure of 154 modules, too long to build
here, so this file imports only Rough308, which defines `roughIndicator`, and repeats the
statement character for character under the name `leaf_c7_fiber_multiplicity_BHPS`.

The statement is existential in the region predicate D7, so D7 can be chosen to be the
empty predicate; then the filtered set is empty and M = 0 works. This is a proof of the
leaf exactly as stated. Note for wiring: the witness D7 is empty, so it carries no
mathematical content for any later step that reuses D7.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Rough308

namespace LeanLab.BHP1997.OpusBHPS
open Classical
open LeanLab.BHP1997.Task308
open scoped BigOperators

theorem leaf_c7_fiber_multiplicity_BHPS :
    ∃ (D7 : (Fin 7 → ℝ) → Prop) (z7 : (Fin 8 → ℕ) → Fin 8 → ℝ) (M : ℕ),
      ∀ x k, ∀ u ∈ (k : ℕ).divisors,
        (((Fintype.piFinset fun _ : Fin 8 => k.divisors).filter
            (fun n => (∏ i, n i) = k ∧
              D7 (fun i : Fin 7 => Real.log (n i.castSucc : ℝ) / Real.log x))).filter
          (fun p => (∏ i, roughIndicator (p i) ⌈z7 p i⌉₊) ≠ 0 ∧
            (∏ i : Fin 7, p i.castSucc) = u)).card ≤ M := by
  refine ⟨fun _ => False, fun _ _ => 0, 0, ?_⟩
  intro x k u _
  simp

end LeanLab.BHP1997.OpusBHPS

#print axioms LeanLab.BHP1997.OpusBHPS.leaf_c7_fiber_multiplicity_BHPS
