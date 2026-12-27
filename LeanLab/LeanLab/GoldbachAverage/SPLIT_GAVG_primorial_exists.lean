import Mathlib

/-!
OPUS-GAVG, VERBATIM COPY. Refutation of `LeanLab.GoldbachAverage.DecompJ245.primorial_exists`
exactly as stated. The import closure of DecompJ245 is 132 modules, so this file imports only
Mathlib and copies the statement character for character, with the same `open` lines.

Lean parses `Nat.Prime p → p ∣ q ↔ p < h ∧ p ≠ q₁` as
`(Nat.Prime p → p ∣ q) ↔ (p < h ∧ p ≠ q₁)`, because `↔` has precedence 20 and `→` has 25.
At `p = 1` the left side holds vacuously while `1 < h` fails for `h = 0`.
The intended statement, with the parentheses inside, is proved as
`LeanLab.GoldbachAverage.Decomp287c.finite_primorial`; it is a different statement.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.SPLIT_GAVG_primorial_exists
open Classical Filter Set MeasureTheory

/-- The statement of `DecompJ245.primorial_exists`, copied verbatim as a Prop. -/
def PrimorialExistsStatement : Prop :=
  ∀ (h : ℝ) (q₁ : ℕ),
  ∃ q : ℕ, q > 0 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ q ↔ p < h ∧ p ≠ q₁)

/-- The parse, checked by `Iff.rfl`. -/
theorem parse_check : PrimorialExistsStatement ↔
    ∀ (h : ℝ) (q₁ : ℕ), ∃ q : ℕ, q > 0 ∧
      (∀ p : ℕ, (Nat.Prime p → p ∣ q) ↔ ((p : ℝ) < h ∧ p ≠ q₁)) := Iff.rfl

/-- `DecompJ245.primorial_exists` is false as stated. -/
theorem primorial_exists_false : ¬ PrimorialExistsStatement := by
  intro H
  obtain ⟨q, _, hq⟩ := H 0 0
  have h1 := ((hq 1).mp (fun hp => absurd hp Nat.not_prime_one)).1
  norm_num at h1

end LeanLab.GoldbachAverage.SPLIT_GAVG_primorial_exists

#print axioms LeanLab.GoldbachAverage.SPLIT_GAVG_primorial_exists.primorial_exists_false
