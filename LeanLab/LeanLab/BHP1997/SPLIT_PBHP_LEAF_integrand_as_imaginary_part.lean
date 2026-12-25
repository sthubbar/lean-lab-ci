import Mathlib

/-!
PBHP unit U12. The target `LEAF_integrand_as_imaginary_part` in DecompF7577.lean equates an
antisymmetrised double sum with `2 * I * (∑ x r * exp (-lam r * t)) * (∑ conj (x s) * exp (lam s) * t)`,
where the final `* t` is outside the exponential. For S = {0}, x = 1, lam = 0, t = 1 the left
side is an empty double sum, 0, and the right side is 2 * I. This file proves the negation.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.PBHP

theorem pbhp_U12_integrand_false :
    ¬ ∀ (S : Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → ℂ) (t : ℝ),
      (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
        ((x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) : ℂ) *
          Complex.exp (-(↑(lam s - lam r) : ℂ) * t)) =
      2 * Complex.I * (∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t)) *
        (∑ s ∈ S, (starRingEnd ℂ) (x s) * Complex.exp (↑(lam s) : ℂ) * t) := by
  intro h
  have := h {0} (fun _ => 0) (fun _ => 1) 1
  simp at this

end LeanLab.BHP1997.PBHP
