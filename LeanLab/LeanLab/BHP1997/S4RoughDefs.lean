/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: the sieve level, the truncation order and the sequence a of the counterexample.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4Rough
open Classical

/-- Counterexample to P0069 Theorem 2 page 3 as printed: the sieve level z of the rough
support of a, exp of the square of log log x. It exceeds every fixed power of log x, as
hypothesis iii of Theorem 2 needs, and stays below every power of x. -/
noncomputable def level (x : ℝ) : ℕ := ⌊Real.exp (Real.log (Real.log x) ^ 2)⌋₊

/-- Counterexample to P0069 Theorem 2 page 3 as printed: the odd truncation order of
Brun's pure sieve, about twice the cube of log log x. -/
noncomputable def order (x : ℝ) : ℕ := 2 * ⌈Real.log (Real.log x) ^ 3⌉₊ + 1

/-- P0069 page 3 hypothesis iii: k has no prime factor below z. -/
def Rough (z k : ℕ) : Prop := ∀ p : ℕ, p < z → p.Prime → ¬ p ∣ k

/-- Counterexample to P0069 Theorem 2 page 3 as printed: a(k) = e(k(1/9 + δ)) on the
integers with no prime factor below level x, δ = Y^(-1/2), and 0 elsewhere. This is the
sequence named in the doc comment of theorem2_meanSquare_false_of_rough512. -/
noncomputable def roughSeq (ε : ℝ) : ℝ → ℕ → ℂ := fun x k =>
  if Rough (level x) k then
    Complex.exp (2 * Real.pi * Complex.I *
      (((k : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ))
  else 0

end LeanLab.BHP1997.S4Rough
