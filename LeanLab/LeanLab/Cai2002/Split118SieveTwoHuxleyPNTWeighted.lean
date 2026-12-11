/-
P0044, Cai 2002, pages 603 to 604, display 4.13: the generic prime number theorem partial summation
step behind the two prime sums of display 4.13. For a nonnegative C^1 weight f on [a, b], with b at
least 2a and |f'(t)| at most 3 f(t)/t, the sum of f over the primes in [a, b) is at most 1 + ε
times the integral of f(t)/log t over [a, b], once a is large. The inner and outer prime sums of
Split118SieveTwoHuxleyPS.lean are derived from it, PROVED there.
AI wrote the Lean code, Claude, burst-20261210, session S4. Binary Goldbach is open.
-/
import Mathlib

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 603 to 604, display 4.13, "by Huxley's prime number theorem ... and
integration by parts": the weighted prime sum is at most the weighted logarithmic integral, 1 + ε
times. Class HARD. Not a cited wall: the lab has the prime number theorem with error term as
`psi_explicit_strong` in PNTPort/StrongPNT/Bridge.lean; what remains is the transfer from ψ to π
and the Abel summation with the error term E(t) = O(t exp(-c sqrt(log t))), whose boundary terms
and integral against f' are bounded by the lower bound f(t) ≥ f(b) (t/b)^3 and f(t) ≥ f(a)(a/t)^3. -/
theorem leaf118TwoH_pnt_weighted (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ a b : ℝ, X0 ≤ a → 2 * a ≤ b → ∀ f : ℝ → ℝ,
      ContDiffOn ℝ 1 f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, 0 ≤ f t) →
      (∀ t ∈ Set.Ioo a b, |deriv f t| ≤ 3 * f t / t) →
      ∑ p ∈ (Finset.range (⌊b⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p ≤
        (1 + ε) * ∫ t in a..b, f t / Real.log t := by
  sorry

end LeanLab.Cai2002
