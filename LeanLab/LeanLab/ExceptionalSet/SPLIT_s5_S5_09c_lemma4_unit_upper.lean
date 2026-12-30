import LeanLab.ExceptionalSet.SPLIT_feed1122_parity_removal_core
import LeanLab.ExceptionalSet.State1539Core

/-!
Split of `Feed1122ParityCore.leaf_lemma4_unit_upper`, the upper bound form of Lemma 4 at
`α = 1` used by the parity removal core, P0082, J. Brüdern and A. Perelli, Goldbach numbers
in sparse sequences, Ann. Inst. Fourier 48 (1998), Lemma 4 on page 359, as used in section 7
page 370 after display (40).

The leaf is a consequence of the lab statement `U1539.Lemma4` of the paper's Lemma 4, the
two sided asymptotic `#{N/2 < n ≤ N : z₂ ≤ {α F(n)} < z₁} = (z₁ - z₂) N / 2 + O(N exp(-κ̃
(log N) ^ (3 - 2 γ)))` for `F(N) ^ (-1/2) < |α| ≤ 1`. At `α = 1`, which is in range once
`N ≥ 2`, the upper half of the asymptotic gives the leaf: the main term `(z₂ - z₁) N / 2` is
at most `(z₂ - z₁) N`, and `exp(-κ̃ L) ≤ exp(-k L) = ℰ_k ^ (-1)` for `k < κ̃`; the case
`z₁ = z₂` is an empty count.

* `leaf_lemma4_unit_upper_of_Lemma4`, proved, takes `U1539.Lemma4` as a hypothesis, so it is
  CONDITIONAL ON that input and uses no sorry.
* `leaf_lemma4_unit_upper_of_leaves` uses the proved `U1539.lemma4`
  from `State1539Core`.

So the HARD leaf of the parity core is no longer a separate node: it rests on the lab's one
Lemma 4 node. No new sorry and no new definition. No existing file is edited.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Feed1122ParityCore

open Real Finset
open LeanLab.ExceptionalSet.U1539 (calE Lemma4)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- Assembly, statement copied verbatim from `leaf_lemma4_unit_upper`.
CONDITIONAL ON the open node `U1539.lemma4`. -/
theorem leaf_lemma4_unit_upper_of_leaves (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ k : ℝ, 0 < k → k < K →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → z₂ ≤ 1 →
        (((Finset.Ioc (N / 2) N).filter
            (fun n : ℕ => z₁ ≤ Int.fract (F γ n) ∧ Int.fract (F γ n) < z₂)).card : ℝ) ≤
          (z₂ - z₁) * N + C * N * (calE γ k N)⁻¹ :=
  leaf_lemma4_unit_upper_of_Lemma4 U1539.lemma4 γ h1 h2

example : type_of% @Feed1122ParityCore.leaf_lemma4_unit_upper :=
  leaf_lemma4_unit_upper_of_leaves

end LeanLab.ExceptionalSet.Feed1122ParityCore

#print axioms LeanLab.ExceptionalSet.Feed1122ParityCore.leaf_lemma4_unit_upper_of_Lemma4
