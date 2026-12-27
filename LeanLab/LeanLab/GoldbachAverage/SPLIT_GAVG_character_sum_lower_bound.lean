import Mathlib

/-!
OPUS-GAVG, VERBATIM COPY. A conditional refutation of
`LeanLab.GoldbachAverage.DecompJ245.character_sum_lower_bound`. The import closure of
DecompJ245 is 132 modules, so this file imports only Mathlib and copies `psiChi`,
`Lemma4GallagherStatement` and the leaf statement character for character from
State1558.lean and DecompJ245.lean, with the same `open` lines.

The leaf asks, for every real `h`, that `q / φ(q) ≤ 2 h`. At `h = -1`, `q = 1` this says
`1 ≤ -2`. So the leaf implies the negation of its own hypothesis, Lemma 4. Lemma 4 is
Gallagher 1970 Theorem 7, a published theorem, so the leaf is false unless Lemma 4 fails.
A Lean proof of the bare negation would need Lemma 4 itself, which is deep; this is a
QUESTION with a Lean proof, not a FALSE verdict.
AI wrote this Lean code. Goldbach is open.
-/

open Finset Filter MeasureTheory
open scoped ArithmeticFunction.vonMangoldt

noncomputable section
namespace LeanLab.GoldbachAverage.SPLIT_GAVG_character_sum_lower_bound

/-- Verbatim copy of `State1558.psiChi`. -/
def psiChi {q : ℕ} (χ : DirichletCharacter ℂ q) (x h : ℝ) : ℂ :=
  ∑ n ∈ Icc ⌈x⌉₊ ⌊x + h⌋₊, (Λ n : ℂ) * χ (n : ZMod q)

open Classical in
/-- Verbatim copy of `State1558.Lemma4GallagherStatement`. -/
def Lemma4GallagherStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ Q : ℝ, ∃ q₁ : ℕ, ∀ x h : ℝ, 2 ≤ x →
    x / Q ≤ h → h ≤ x → Real.exp (Real.sqrt (Real.log x)) ≤ Q → Q ≤ x ^ c →
    |h - ∑ n ∈ Icc ⌈x⌉₊ ⌊x + h⌋₊, Λ n| +
      ∑ q ∈ range (⌊Q⌋₊ - 1),
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ (q + 2))).filter
            (fun χ => χ.IsPrimitive ∧ ¬ (q + 2 = q₁ ∧ χ ^ 2 = 1)),
          ‖psiChi χ x h‖
      ≤ K * h * Real.exp (-(c * Real.log x / Real.log Q))

section
open Classical Filter Set MeasureTheory

/-- The statement of `DecompJ245.character_sum_lower_bound`, copied verbatim as a Prop. -/
def CharacterSumLowerBoundStatement : Prop :=
  ∀ (h4 : Lemma4GallagherStatement)
  (h : ℝ) (q : ℕ),
  ∃ x : ℝ, ∃ a : ℕ, Nat.Coprime a q ∧
  -- Simplified representation of the arithmetic progression lower bound
  (q : ℝ) / (Nat.totient q : ℝ) ≤ 2 * h

end

/-- The leaf as stated refutes its own hypothesis Lemma 4. -/
theorem character_sum_lower_bound_refutes_lemma4 :
    CharacterSumLowerBoundStatement → ¬ Lemma4GallagherStatement := by
  intro H h4
  obtain ⟨_, _, _, hle⟩ := H h4 (-1) 1
  norm_num at hle

end LeanLab.GoldbachAverage.SPLIT_GAVG_character_sum_lower_bound

#print axioms LeanLab.GoldbachAverage.SPLIT_GAVG_character_sum_lower_bound.character_sum_lower_bound_refutes_lemma4
