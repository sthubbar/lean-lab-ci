import LeanLab.HelfgottMajor.BookZeroS1127
import Mathlib

/-!
# Split of `BookZeroS1127.book_362_weak`, book display 3.62, burst-20261127, S1

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, the derivation of
display 3.62: the argument principle on the contour C gives N of T as one over 2 pi times the
change of argument of s times s minus 1, of pi to the minus s over 2, of Gamma of s over 2 and of
zeta; the first two are 2 pi and minus T log pi, the Gamma part is Stirling 3.41, the zeta part is
S of T. Written with the Riemann Siegel theta function, theta of T = Im log Gamma of 1/4 + iT/2
minus T/2 log pi, this is N of T = theta of T over pi + 1 + S of T.

Two LEAFs:
* `backlund_362`, the argument principle step, the exact identity, HARD.
* `theta_stirling`, the Stirling step, HARD, stated with the classical coefficient 1/48 and a
  remainder 0.002 over T cubed; mpmath gives the remainder as 0.0012 over T cubed from T = 14 on.
`book_362_weak` is PROVED from them as `book_362_weak_of`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127b
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open Complex

/-- The Riemann Siegel theta function, theta of T = Im log Gamma of 1/4 + iT/2 minus T/2 log pi
with the branch continuous from theta of 0 = 0, written as the integral of its derivative, one half
of the real part of the digamma function at 1/4 + it/2, minus one half log pi. Book Part I page 73
uses it through 2 Im log Gamma of iT/2 + 1/4, the Gamma part of the change of argument on C. -/
noncomputable def rsTheta (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2) -
    T / 2 * Real.log Real.pi

/-- LEAF: Helfgott book Part I, page 73, the argument principle step of display 3.62: off
ordinates, N of T = theta of T over pi + 1 + S of T, exact. Class HARD: argument principle on a
rectangle, the functional equation of zeta, and the reflection symmetry that turns the book's
contour C into the one sided path of `zetaS`. The count is the one sided `bookCount` for chi
modulo 1, whose L function is zeta; zeta has no zero of the strip at height 0, so the half weight
there plays no role. Checked with mpmath at T = 20: S of T = -0.3778 both ways. -/
theorem backlund_362 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    bookCount χ T = rsTheta T / Real.pi + 1 + zetaS T := by
  sorry

/-- LEAF: Helfgott book Part I, page 73, the Stirling step of display 3.62, Stirling 3.41 applied
to log Gamma of iT/2 + 1/4: theta of T = T/2 log of T over 2 pi - T/2 - pi/8 + 1 over 48 T, up to
0.002 over T cubed, for T at least 14. Class HARD: Stirling with explicit remainder for complex
log Gamma. QUESTION book-362: the page prints 5 over 24 T for the doubled term, that is 5/48 in
display 3.62; the classical value, used here, is 1 over 24 T, that is 1/48. mpmath: the remainder
times T cubed is 0.0012172 at T = 14 and 0.0012153 at T = 100. -/
theorem theta_stirling {T : ℝ} (hT : 14 ≤ T) :
    |rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) - 1 / (48 * T)| ≤
      0.002 / T ^ 3 := by
  sorry

/-- Twin of `BookZeroS1127.book_362_weak`, PROVED from `backlund_362` and `theta_stirling`. -/
theorem book_362_weak_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T| ≤
      5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  have hb := backlund_362 χ hT hord
  have hs := theta_stirling hT
  have hmain : bookMain 1 T = (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2) / Real.pi := by
    unfold bookMain
    rw [Nat.cast_one, one_mul,
      show T / (2 * Real.pi * Real.exp 1) = T / (2 * Real.pi) / Real.exp 1 by rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    field_simp
  set D := rsTheta T - (T / 2 * Real.log (T / (2 * Real.pi)) - T / 2 - Real.pi / 8) -
    1 / (48 * T) with hD
  have hval : bookCount χ T - bookMain 1 T - 7 / 8 - zetaS T =
      (D + 1 / (48 * T)) / Real.pi := by
    rw [hb, hmain, hD]
    field_simp
    ring
  rw [hval, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  have h1 : (5 / (48 * Real.pi * T) + 0.068 / T ^ 3) * Real.pi =
      5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by
    field_simp
  rw [h1]
  have hT3 : 0 < T ^ 3 := by positivity
  have h2 : 0.002 / T ^ 3 ≤ 0.068 * Real.pi / T ^ 3 :=
    div_le_div_of_nonneg_right (by nlinarith) hT3.le
  have h3 : 1 / (48 * T) ≤ 5 / (48 * T) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have h4 : 0 ≤ 1 / (48 * T) := by positivity
  calc |D + 1 / (48 * T)| ≤ |D| + |1 / (48 * T)| := abs_add_le _ _
    _ = |D| + 1 / (48 * T) := by rw [abs_of_nonneg h4]
    _ ≤ 5 / (48 * T) + 0.068 * Real.pi / T ^ 3 := by linarith

end LeanLab.HelfgottMajor.BookZeroS1127b
