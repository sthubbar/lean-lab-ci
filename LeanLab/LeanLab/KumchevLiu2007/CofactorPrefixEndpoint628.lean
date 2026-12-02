/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- P0088 page 12 Case 3. The written nonstrict prefix crossing can
select two indices when the cutoff equals one of the prefix products.
The strict crossing in the next display selects one. -/
theorem cofactor_nonstrict_prefix_crossing_nonunique :
    let p : Fin 3 → ℕ := ![5, 3, 2]
    let pref (s : ℕ) := ∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < s), p i
    let crosses (s : ℕ) := 1 ≤ s ∧ s < 3 ∧
      (2 : ℝ) ≤ 15 / 6 ∧ (15 : ℝ) / 6 ≤ (pref s : ℝ) ∧
      pref s ≤ 15 ∧ 15 ≤ pref (s + 1)
    (∀ i, (p i).Prime) ∧ StrictAnti p ∧ (∀ i, p i < 6) ∧
      ∃ s t : ℕ, s ≠ t ∧ crosses s ∧ crosses t := by
  dsimp only
  refine ⟨by decide, ?_, by decide, 1, 2, by decide, ?_, ?_⟩
  · change ∀ i j : Fin 3, i < j → (![5, 3, 2] : Fin 3 → ℕ) j < (![5, 3, 2] : Fin 3 → ℕ) i
    decide
  · refine ⟨by decide, by decide, by norm_num, ?_, by decide, by decide⟩
    have h : (∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < 1), (![5, 3, 2] : Fin 3 → ℕ) i) = 5 := by decide
    rw [h]
    norm_num
  · refine ⟨by decide, by decide, by norm_num, ?_, by decide, by decide⟩
    have h : (∏ i ∈ Finset.univ.filter (fun i : Fin 3 => i.val < 2), (![5, 3, 2] : Fin 3 → ℕ) i) = 15 := by decide
    rw [h]
    norm_num

end LeanLab.KumchevLiu2007.BlockSplit628
