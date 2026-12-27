import Mathlib

/-!
OPUS-LPZS, 2026-12-27. Negation of `LEAF_Sg_smallness of DecompF728.lean`, VERBATIM COPY route: this file imports only
Mathlib, because the import closure of the target module is not built on this machine. Every
definition the statement uses is copied word for word from its source, `evenJ131` from ArcDefinitions131.lean, and the statement
inside the negation is the target statement word for word. The argument follows the existing
negation already in the folder, rebuilt here. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.OpusLPZS.SgSmall

open Finset Real

noncomputable section

/-- Verbatim copy of `evenJ131`, ArcDefinitions131.lean. -/
def evenJ131 (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter (fun N : ℕ => Even N ∧ 2 * (X : ℝ) / 3 ≤ N)

theorem two_mem_evenJ131_two : (2 : ℕ) ∈ evenJ131 2 := by
  unfold evenJ131
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by norm_num, le_refl 2⟩, by decide, by norm_num⟩

/-- The statement of `LEAF_Sg_smallness`, word for word, is false: the hypotheses do not
constrain `Sg 0 0 n`. Witness `X = 2`, `K = 0`, conductor `3`, `Sg = 1`, `ε = 1/2`, `n = 2`. -/
theorem LEAF_Sg_smallness_false :
    ¬ (∀ (X K : ℕ)
        (z : Fin (K + 1) → Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
        (Sg : Fin (K + 1) → Fin (K + 1) → ℕ → ℂ)
        (_hSgZero : ∀ i j n, (i ≠ 0 ∨ j ≠ 0) → Sg i j n = 0)
        (ε₀ : ℝ) (_hε₀ : 0 < ε₀)
        (Cε : ℝ → ℕ) (_hC : ∀ ε, 0 < Cε ε),
        (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ i j n, n ∈ evenJ131 X →
          (¬ (z i).1 ∣ Cε ε * n ∨ ¬ (z j).1 ∣ Cε ε * n) → ‖Sg i j n‖ ≤ ε)) := by
  intro h
  have hzero : ∀ (i j : Fin (0 + 1)) (n : ℕ), (i ≠ 0 ∨ j ≠ 0) →
      (fun (_ _ : Fin (0 + 1)) (_ : ℕ) => (1 : ℂ)) i j n = 0 := by
    intro i j n hij
    rcases hij with hi | hj
    · exact absurd (Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)) hi
    · exact absurd (Fin.ext (by have := j.isLt; simp only [Fin.val_zero]; omega)) hj
  have hdvd : ¬ (3 : ℕ) ∣ 1 * 2 := by decide
  have key := h 2 0 (fun _ => ⟨3, (1, 0)⟩) (fun _ _ _ => (1 : ℂ)) hzero
    1 one_pos (fun _ => 1) (fun _ => Nat.one_pos)
    (1 / 2) (by norm_num) (by norm_num) 0 0 2 two_mem_evenJ131_two (Or.inl hdvd)
  norm_num at key

end

end LeanLab.LPZ2007.OpusLPZS.SgSmall

#print axioms LeanLab.LPZ2007.OpusLPZS.SgSmall.LEAF_Sg_smallness_false
