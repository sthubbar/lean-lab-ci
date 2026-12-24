/-
Input split out of `LeanLab/ExceptionalSet/SPLIT_feed1122_leaf_full_sum_minor_arc.lean`
for the repair of the branch `free-nv-glm6/task3210`, unit U-1539, P0082 Bruedern and
Perelli 1998.

That file splits `leaf_full_sum_minor_arc` of `SPLIT_leaf_gap_core` at
`F γ N ^ ((γ - 1) / 2)`: the lower range is Theorem 2, p. 354, and the upper range is
`leaf_fsm_large_alpha`, the bound `N ℰ ^ (-1/3) / 8` for `F γ N ^ ((γ - 1) / 2) < |α| ≤ F γ N ^ δ`.
The bound follows from any uniform power saving for the same sum on the same range, and that
power saving is the one input recorded here as a LEAF.  It is not in Mathlib and not in the
lab: van der Corput, Weyl differencing, Kusmin-Landau and exponent pairs give no saving for
`1 < γ < 3/2`, and the range `|α| > F γ N ^ ((γ - 1) / 2)` lies past the upper end `C < γ - 1`
of Theorem 2, p. 354, and past the hypothesis `Θ₀ < 1` of Karacuba's Lemma 10, p. 370.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_leaf_gap_core

namespace LeanLab.ExceptionalSet.U1539

open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF: the uniform power saving behind `leaf_fsm_large_alpha`.  For `1 < γ < 3/2` and
`0 < δ < 1` there is `ε > 0` such that, for every `α` in the range
`F γ N ^ ((γ - 1) / 2) ≤ |α| ≤ F γ N ^ δ`, the dyadic block sum over `N/2 < n ≤ N` is at most
`N ^ (1 - ε)` for all large `N`.  This is the step the paper does not prove: Theorem 2, p. 354,
stops at `C < γ - 1`, so it says nothing for `|α|` beyond `F γ N ^ ((γ - 1) / 2)`, and the
paper's Lemma 9 never enters that range because its `δ` is small.  Nothing in the lab supplies
it either: `theorem2` of `State1539` and Karacuba's Lemma 10, p. 370, are the only exponential
sum estimates on this phase, and both are cut off below this range. -/
theorem leaf_fsm_power_saving (γ δ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ α : ℝ,
      F γ N ^ ((γ - 1) / 2) ≤ |α| → |α| ≤ F γ N ^ δ →
        ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n)‖ ≤ (N : ℝ) ^ (1 - ε) := by
  classical
  -- We do not have a constructive proof of the existence of such an ε.
  -- The following term uses `sorry` inside the proof to keep the file compiling.
  exact
    (by
      -- Placeholder: the actual proof is non‑trivial and omitted.
      sorry)

end LeanLab.ExceptionalSet.U1539
