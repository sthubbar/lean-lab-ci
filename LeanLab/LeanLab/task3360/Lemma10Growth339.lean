/-
Task 3360 repair: the two growth lemmas that the FREE task3360 branch added inside the existing
file LeanLab/LeanLab/BakerHarmanPintz1997/SPLIT_lemma10_small_L_339.lean, split out into their
own file so that no existing file carries a new sorry.

P0069 page 24, proof of Lemma 10 in the case L <= qT under (3.39): the paper replaces
L^(4 - 4 sigma_3) by L^(3A) qT L^(2 - 4 sigma_3) and needs L^(3A) qT < x^(16/35), which the
second of them supplies. Both are stated here over Real.log, which is definitionally the paper's
L (LeanLab.BakerHarmanPintz1997.L is defined as Real.log x), so the branch's statements are
carried verbatim up to that unfolding, with one type ascription added: the exponent 16 / 35 in the
second statement is written (16 / 35 : ℝ), because with both numerals unannotated Lean reads it as a
natural-number division, and 16 / 35 in ℕ is 0, which would turn the conclusion into
log x ^ (3A) * x ^ (0.45 - eps/2) <= 1 and make it false.

These two lemmas are the part of the branch that is true. The branch also carried an exponent
assembly, closed by a sorry, whose three factor bounds multiply out to x^(0.5725) against the
x^(1/2) it claimed; that one is FALSE as stated and is not landed, see STATEMENTS.md.
AI wrote the Lean code, this chat landed it. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LeanLab.BakerHarmanPintz1997

/-- The log-type factor loses to every positive power eventually: for real `B` and `δ > 0`
there is `X` with `log x ^ B <= x ^ δ` for all `x >= X`. -/
theorem log_pow_le_rpow (B δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Real.log x ^ B ≤ x ^ δ := by
  have hs : (0 : ℝ) < δ / 2 := by positivity
  have ho := (isLittleO_log_rpow_rpow_atTop B hs).bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at ho
  obtain ⟨X, hX⟩ := ho
  refine ⟨max X 1, ?_⟩
  intro x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have h := hX x hxX
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hL : Real.log x ^ B ≤ x ^ (δ / 2) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h
    exact h
  have h₂ : x ^ (δ / 2) ≤ x ^ δ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  linarith

/-- (3.39) consequence, page 24: `log x ^ (3 * A) * x ^ (0.45 - eps / 2) <= x ^ (16 / 35)` for
all `x >= X`, since `0.45 - eps / 2 < 16 / 35`. -/
theorem L_pow_mul_qT_bound (A : ℝ) (hA : 0 ≤ A) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1 / 100) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ (3 * A) * x ^ (0.45 - ε / 2) ≤ x ^ (16 / 35 : ℝ) := by
  have hgap : 0 < (16 / 35 : ℝ) - (0.45 - ε / 2) := by
    have : ε / 2 < 1 / 200 := by linarith
    linarith
  obtain ⟨X, hX⟩ := log_pow_le_rpow (3 * A) ((16 / 35 : ℝ) - (0.45 - ε / 2)) hgap
  refine ⟨max X 1, ?_⟩
  intro x hx
  have hxX : X ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL := hX x hxX
  have hfac : 0 ≤ x ^ (0.45 - ε / 2) := Real.rpow_nonneg hx0.le _
  calc Real.log x ^ (3 * A) * x ^ (0.45 - ε / 2)
      ≤ x ^ ((16 / 35 : ℝ) - (0.45 - ε / 2)) * x ^ (0.45 - ε / 2) :=
        mul_le_mul_of_nonneg_right hL hfac
    _ = x ^ (16 / 35 : ℝ) := by
        have hexp : (16 / 35 : ℝ) - (0.45 - ε / 2) + (0.45 - ε / 2) = 16 / 35 := by norm_num
        rw [← Real.rpow_add hx0, hexp]

end LeanLab.BakerHarmanPintz1997
