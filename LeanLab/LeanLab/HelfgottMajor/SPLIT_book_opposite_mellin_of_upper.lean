import LeanLab.HelfgottMajor.Decomp511b
import LeanLab.HelfgottMajor.S16LargeSide

/-!
The sign reduction for the sharp book estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real SplitGaussian123 LeanLab.HelfgottArcs
open scoped ComplexConjugate

/-- LEAF. Class EASY. Helfgott Part IV page 408, Corollary 15.17, and
page 417, Section 15.6. The upper half plane estimate for a negative
shift gives the opposite sign part of Theorem 15.1. -/
theorem book_opposite_mellin_of_upper
    (hUpper : ∀ (δ : ℝ) (s : ℂ), 0 ≤ s.re → s.re ≤ 1 → δ < 0 →
      max (4 * π * |δ|) 40 ≤ s.im →
      ‖gaussianMellin δ s‖ ≤
        (1 + 5.6 / s.im) *
          (√(2 * π) * s.im ^ (s.re - 1 / 2) / (max (√s.im) (2 * π * |δ|)) ^ s.re) *
          exp (-BookE.E (s.im / (π * δ) ^ 2) * s.im)) :
    type_of% @S16LargeSide.book_theorem_15_1 := by
  intro δ s h0 h1 hδ hsign hcut
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  · have hi : 0 < s.im := by
      by_contra! h
      exact hsign.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le h)
    rw [abs_of_pos hi] at hcut ⊢
    exact hUpper δ s h0 h1 hneg hcut
  · have hi : s.im < 0 := by
      by_contra! h
      exact hsign.not_ge (mul_nonneg hpos.le h)
    have hc : max (4 * π * |-δ|) 40 ≤ (conj s).im := by
      simpa only [abs_neg, Complex.conj_im, abs_of_neg hi] using hcut
    have h := hUpper (-δ) (conj s) (by simpa using h0) (by simpa using h1)
      (neg_neg_of_pos hpos) hc
    have hn := congrArg norm (Decomp511b.twisted_mellin_conjugate δ s)
    rw [Complex.norm_conj] at hn
    simpa only [← hn, Complex.conj_re, Complex.conj_im, abs_neg, abs_of_neg hi,
      mul_neg, neg_sq] using h

end LeanLab.HelfgottMajor
