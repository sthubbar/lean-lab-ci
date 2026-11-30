import LeanLab.ExceptionalSet.KnapowskiSplit1129

/-!
# Statement audit audit1129_knapowski, sanity facts

Burst fable-20261129, CLOUD S13, step audit1129_knapowski, track T1.
Source: S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178, read on the page images, pages 169 to
177. Verdict table in `notes/fable-20261129/ExceptionalSet-audit1129_knapowski.md`.

Two small facts that support verdicts of the audit, fully proved, no new definition.
* `f_vanishes_at_beta1_audit1129`: for `χ = χ₁` the Lean product
  `L(s, χ) L(s + δ₁, χ χ₁)` vanishes at `s = β₁`, because Mathlib gives the
  principal `L` function a finite value at its pole. The printed `f(s, χ₁)` does
  not vanish there, so every Knapowski LEAF must exclude `s = β₁`; each one does.
* `primePowSum_nonneg_audit1129`: the sum of display (6.4) is nonnegative for
  `δ ≥ 0`. So a lower bound `exp (- c λ)` for it is a genuine claim, and its
  terms with `χ₁(n) = 0`, which the print passes over, can only add to it.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Audit1129Knapowski

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

/-- For `χ = χ₁` with `L(β₁, χ₁) = 0`, the Lean encoding of Knapowski's
`f(s, χ) = L(s, χ) L(s + δ₁, χ χ₁)`, page 169 section 2, vanishes at `s = β₁`
whatever value Mathlib gives `L(1, χ₁²)`. This is why Knapowski items (i), (iii) and
sections 3 to 6 exclude the point `β₁`. PROVED.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem f_vanishes_at_beta1_audit1129 {m : ℕ} [NeZero m] (χ₁ : DirichletCharacter ℂ m)
    (β₁ : ℝ) (hz : χ₁.LFunction (β₁ : ℂ) = 0) :
    χ₁.LFunction (β₁ : ℂ) * (χ₁ * χ₁).LFunction ((β₁ : ℂ) + ((1 - β₁ : ℝ) : ℂ)) = 0 := by
  rw [hz, zero_mul]

/-- The prime power sum of Knapowski display (6.4), page 175, is nonnegative for
`δ ≥ 0`: each term `(1 + Re χ₁(n) n^(-δ)) / n` is at least `(1 - n^(-δ)) / n ≥ 0`.
PROVED. AI wrote the Lean code. Binary Goldbach is open. -/
theorem primePowSum_nonneg_audit1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    {δ : ℝ} (hδ : 0 ≤ δ) (a b X : ℝ) :
    0 ≤ primePowSum1129 χ₁ δ a b X := by
  unfold primePowSum1129
  apply Finset.sum_nonneg
  intro n hn
  rw [Finset.mem_filter] at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2.one_lt.le
  have hn0 : (0 : ℝ) < n := by linarith
  have hpow0 : 0 ≤ (n : ℝ) ^ (-δ) := Real.rpow_nonneg hn0.le _
  have hpow1 : (n : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hre : -1 ≤ (χ₁ ((n : ℕ) : ZMod m)).re := by
    have h1 : |(χ₁ ((n : ℕ) : ZMod m)).re| ≤ ‖χ₁ ((n : ℕ) : ZMod m)‖ := Complex.abs_re_le_norm _
    have h2 : ‖χ₁ ((n : ℕ) : ZMod m)‖ ≤ 1 := DirichletCharacter.norm_le_one χ₁ _
    have := neg_abs_le (χ₁ ((n : ℕ) : ZMod m)).re
    linarith
  apply div_nonneg _ hn0.le
  nlinarith

end LeanLab.ExceptionalSet.UpJ200.Audit1129Knapowski
