import LeanLab.HelfgottMajor.SPLIT_S1_backlund_362

/-!
# Split of `SplitS1Backlund362.backlund_K1`, the argument principle for xi

burst-20261129, session S1, unit S1-04, step backlund362-split-p3.

Source: Helfgott, The ternary Goldbach problem, book draft Part I, page 73, display 3.62;
classical form in Titchmarsh, The theory of the Riemann zeta function, section 9.3, and
Davenport, Multiplicative number theory, chapter 15. WAITING COPY: the book page and the two
classical sources were not rechecked against a copy in papers/ in this step.

xi of s = s times s - 1 over 2 times pi to the -s/2 times Gamma of s/2 times zeta of s, written
inline. R is the rectangle with vertices -1, 2, 2 + iT, -1 + iT, run counterclockwise, and the
integral around R is written edge by edge in the style of `zetaS`.

LEAFs:
* `backlund_K1_rect`, HARD: the argument principle on R, 2 pi times the count is the imaginary
  part of the integral of logDeriv xi around R.
* `backlund_K1_sym`, MEDIUM: the bottom edge gives no imaginary part since xi is real on the real
  line, and the reflection s to 1 - conj s, from xi of 1 - s = xi of s and xi of conj s = conj xi
  of s, maps the left half of R onto L, so the imaginary part around R is twice that along L.
`backlund_K1_of` is PROVED from them, the parent statement character for character.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS1BacklundK1
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b LeanLab.HelfgottMajor.SplitS1Backlund362
open Complex

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the argument principle, Titchmarsh section
9.3 and Davenport chapter 15: off ordinates, 2 pi N of T is the change of argument of xi around
the rectangle with vertices -1, 2, 2 + iT, -1 + iT, whose zeros inside are the zeros of zeta in
the strip with height in 0 to T, with multiplicity. Class HARD: the argument principle for a
rectangle, not in Mathlib. -/
theorem backlund_K1_rect (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    2 * Real.pi * bookCount χ T =
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im := by
  sorry

/-- LEAF: Helfgott book Part I, page 73, display 3.62, the symmetry step, Titchmarsh section 9.3:
the imaginary part of the integral of logDeriv xi around the rectangle is twice that along L.
Class MEDIUM: xi is real on the real line, so the bottom edge has no imaginary part; with
g = logDeriv xi, xi of 1 - s = xi of s and xi of conj s = conj xi of s give g of 1 - conj s =
- conj g of s, so the left half of the rectangle gives the imaginary part along L once more. -/
theorem backlund_K1_sym {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
      ((∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (σ : ℂ)) +
        (∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        (∫ σ in (-1 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) ((σ : ℂ) + (T : ℂ) * I)) -
        ∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (-1 + (t : ℂ) * I) * I).im =
      2 * ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  sorry

/-- Twin of `SplitS1Backlund362.backlund_K1`, PROVED from `backlund_K1_rect` and
`backlund_K1_sym`. -/
theorem backlund_K1_of (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    Real.pi * bookCount χ T =
      ((∫ t in (0 : ℝ)..T, logDeriv (fun s : ℂ => s * (s - 1) / 2 * (Real.pi : ℂ) ^ (-s / 2) *
          Gamma (s / 2) * riemannZeta s) (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1 / 2 : ℝ)..2, logDeriv (fun s : ℂ => s * (s - 1) / 2 *
          (Real.pi : ℂ) ^ (-s / 2) * Gamma (s / 2) * riemannZeta s)
            ((σ : ℂ) + (T : ℂ) * I)).im := by
  have h1 := backlund_K1_rect χ hT hord
  have h2 := backlund_K1_sym hT hord
  linarith

example : type_of% @backlund_K1_of =
    type_of% @LeanLab.HelfgottMajor.SplitS1Backlund362.backlund_K1 := rfl

end LeanLab.HelfgottMajor.SplitS1BacklundK1
