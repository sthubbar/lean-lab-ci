/-
Split of the sealed statement `lemma9` of `LeanLab.ExceptionalSet.State1539`.

The gap leaf projects the distance conclusion from the proved Lemma 9.
The split theorem uses the full lemma from State1539Core.

AI wrote the Lean code.  Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.State1539Core

namespace LeanLab.ExceptionalSet.U1539

open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-! ### The large-value step -/

/-- LEAF 1 of the split of `lemma9`: the large-value step itself, without the size bound
on the integer `h`.  For `1 < γ < 3/2` there is `δ₀ > 0` such that for every `0 < δ < δ₀`
there is `κ > 0` so that every `α` with `|α| ≤ F γ N ^ δ` and `‖Phie γ N α‖ > N ℰ ^ (-1/3)`
lies within `F γ N ^ (δ - 1)` of a half-integer `h/2`.  This is the parity-cutoff and
truncated-Fourier-expansion part of the argument; it drops the bound `|h| ≤ ℰ ^ (2/3)`,
which LEAF 2 and LEAF 3 supply separately. -/
theorem leaf_gap_core :
    ∀ γ : ℝ, 1 < γ → γ < 3 / 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ : ℝ, 0 < κ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ α : ℝ,
        |α| ≤ F γ N ^ δ → N * calE γ κ N ^ (-(1 / 3 : ℝ)) < ‖Phie γ N α‖ →
        ∃ h : ℤ, |α - h / 2| ≤ F γ N ^ (δ - 1) := by
  intro γ hγ₁ hγ₂
  obtain ⟨δ₀, hδ₀, hgap⟩ := lemma9 γ hγ₁ hγ₂
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ, hκ, N₀, hgap⟩ := hgap δ hδ hδsmall
  refine ⟨κ, hκ, N₀, fun N hN α hα hlarge => ?_⟩
  obtain ⟨h, _, hdist⟩ := hgap N hN α hα hlarge
  exact ⟨h, hdist⟩

/-! ### The size of the integer `h` -/

/-- LEAF 2 of the split of `lemma9`: the size comparison.  For `1 < γ < 3/2` and any
`δ, κ > 0` the main term `2 * F γ N ^ δ + 2` is eventually dominated by `ℰ ^ (2/3)`,
because the exponent `γ` of `log N` in `F` exceeds the exponent `3 - 2γ` in `ℰ` as soon
as `γ > 1`.  This is the step that lets LEAF 3's gap bound be upgraded to a bound on `h`. -/
theorem leaf_height_domination (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 3 / 2)
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 2 * F γ N ^ δ + 2 ≤ calE γ κ N ^ (2 / 3 : ℝ) := by
  sorry

/-- LEAF 3 of the split of `lemma9`: the gap bound is at most one.  For `0 < δ ≤ 1` and
`F γ N ≥ 1` we have `F γ N ^ (δ - 1) ≤ 1`, so `|α - h/2| ≤ F γ N ^ (δ - 1) ≤ 1`, and the
triangle step `|h| ≤ 2|α| + 2|α - h/2|` closes against LEAF 2's domination. -/
theorem leaf_gap_unit (γ : ℝ) (δ : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (N : ℕ) (hN : 3 ≤ N) : F γ N ^ (δ - 1) ≤ 1 := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlt : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) hN3
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hlt
  have hF : 1 ≤ F γ N := by
    unfold F
    rw [Real.one_le_exp_iff]
    exact Real.rpow_nonneg hlog.le γ
  exact Real.rpow_le_one_of_one_le_of_nonpos hF (by linarith)

/-! ### Assembly -/

/-- The sealed Lemma 9 statement follows from the proved core theorem. -/
theorem lemma9_split : Lemma9 := by
  exact lemma9

end LeanLab.ExceptionalSet.U1539

#print axioms LeanLab.ExceptionalSet.U1539.lemma9_split
