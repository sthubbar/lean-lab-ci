import Mathlib

/-!
OPUS-GAVG, VERBATIM COPY. Proof of `LeanLab.GoldbachAverage.DecompJ245.mertens_primorial_bound`
exactly as stated. The import closure of DecompJ245 is 132 modules, so this file imports only
Mathlib and copies the statement character for character, with the same `open` lines.

VACUOUS. Lean parses the hypothesis `∀ p : ℕ, Nat.Prime p → p ∣ q ↔ p < h` as
`∀ p, (Nat.Prime p → p ∣ q) ↔ p < h`, which fails at every composite `p ≥ h`. So the
hypothesis is never satisfiable and the theorem holds for no mathematical reason; it does not
express Mertens' bound. A faithful restatement needs parentheses and a lower bound on `h`.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.SPLIT_GAVG_mertens_primorial_bound
open Classical Filter Set MeasureTheory

/-- `DecompJ245.mertens_primorial_bound`, same statement, proved from its unsatisfiable
hypothesis. -/
theorem mertens_primorial_bound (h : ℝ) (q : ℕ)
  (hq : ∀ p : ℕ, Nat.Prime p → p ∣ q ↔ p < h) :
  ∃ c : ℝ, c > 0 ∧ (q : ℝ) / (Nat.totient q : ℝ) ≥ c * Real.log h := by
  exfalso
  set m : ℕ := ⌈h⌉₊ + 2 with hm
  have hnp : ¬ Nat.Prime (2 * m) := Nat.not_prime_mul (by norm_num) (by omega)
  have hlt : ((2 * m : ℕ) : ℝ) < h := (hq (2 * m)).mp (fun hp => absurd hp hnp)
  have hc : h ≤ (⌈h⌉₊ : ℝ) := Nat.le_ceil h
  have : ((2 * m : ℕ) : ℝ) = 2 * ((⌈h⌉₊ : ℝ) + 2) := by
    rw [hm]; push_cast; ring
  rw [this] at hlt
  have h0 : (0 : ℝ) ≤ (⌈h⌉₊ : ℝ) := Nat.cast_nonneg _
  linarith

end LeanLab.GoldbachAverage.SPLIT_GAVG_mertens_primorial_bound

#print axioms LeanLab.GoldbachAverage.SPLIT_GAVG_mertens_primorial_bound.mertens_primorial_bound
