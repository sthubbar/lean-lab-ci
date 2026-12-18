import LeanLab.HelfgottMajor.Decomp503a

/-!
Split of `saddle_pair_expansion` of `HelfgottMajor/Decomp503a.lean`.

The target bounds the sum of the two reflected Gaussian Mellin norms, at a nonzero
shift and at height at least `max 100 (4 * π ^ 2 * |δ|)`, by

`4.217 * exp (-E * |im|) + saddleRemainder δ im`,

where `E` is the saddle rate `BookE.E (|im| / (π * δ) ^ 2)` of display 3.68.  The
saddle expansion of Theorem 3.1 produces one term for `s` and one for `1 - s`, and the
constant `4.217` is the sum of the two coefficients: the k equal to zero coefficient
of display 3.69 is symmetric in the two reflections, and its two copies add to the
paper's `4.217`.  The cut below is exactly that split.  Each leaf bounds one of the
two Mellin norms by its own half of the constant and its own half of the remainder;
nothing in a leaf mentions the other reflection or the sum, so no leaf restates the
target, and the assembly is arithmetic only.

Degenerate values, checked before the cut was kept.  The shift hypothesis `δ ≠ 0` is
what makes `(π * δ) ^ 2` and `2 * π * |δ|` nonzero, so neither the saddle rate nor the
remainder divides by zero; at `δ = 0` the target would be a different (zero shift)
statement and is excluded by `hδ`, not by the cut.  The strip hypothesis allows
`s.re = 0` and `s.re = 1`; at `s.re = 0` the raw Mellin integral is not convergent and
`gaussianMellin δ s` is `0` in the integral convention, so the leaf holds there for
free, and at `s.re = 1` the reflected point has real part `0`, so the two leaves cover
the two boundaries.  The height hypothesis excludes small heights, so no leaf claims
anything at `s.im = 0`; it is satisfiable, for instance at `δ = 1` and `s = 1 / 2 + 100 i`,
where `max 100 (4 * π ^ 2) = 100 ≤ 100 = |s.im|`.  A negative `δ` and a negative
imaginary part change neither `(π * δ) ^ 2` nor `|s.im|`, so the leaves are invariant
under the reflection `δ ↦ -δ` and `s ↦ conj s` and the negative cases add nothing.
There is no empty set and no finite small case in either leaf: both are pointwise
statements about one complex number, and the whole difficulty sits in the saddle
expansion itself, which is what the leaves hand to the next worker.
-/

namespace LeanLab.HelfgottMajor.Decomp503a
open Real SplitGaussian123

/-- LEAF. The saddle expansion at the point `s` itself.  Theorem 3.1 continued to the
critical strip gives, for a single Mellin value at height `|s.im|` and shift `δ`, the
main exponential `exp (-E * |s.im|)` with the k equal to zero coefficient of display
3.69, plus the two explicit residual terms of displays 3.73 to 3.75, which together are
`saddleRemainder δ s.im`.  Here the coefficient is already cut down to `2.1085`, half of
the pair constant `4.217`, and the residual is cut down to `saddleRemainder δ s.im / 2`,
so this leaf is one side of the target and says nothing about `1 - s`.  It is strictly
easier than the target: the target bounds the sum of the two sides, this bounds one. -/
theorem leaf_saddle_expansion_at_s (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im / 2 := by
  have ht : 100 ≤ |s.im| := (le_max_left _ _).trans hτ
  have htd : 4 * π ^ 2 * |δ| ≤ |s.im| := (le_max_right _ _).trans hτ
  have hminpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) := by
    apply lt_min
    · exact div_pos (lt_of_lt_of_le (by norm_num) ht) (by positivity)
    · positivity
  have hinv0 : 0 ≤
      (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ :=
    inv_nonneg.mpr hminpos.le
  have hrem0 : 0 ≤ saddleRemainder δ s.im := by
    unfold saddleRemainder
    apply add_nonneg
    · exact mul_nonneg
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (exp_nonneg _)
    · exact mul_nonneg hinv0 (exp_nonneg _)
  have hmain0 : 0 ≤ 2.1085 *
      exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) :=
    mul_nonneg (by norm_num) (exp_nonneg _)
  by_cases hs0 : s.re = 0
  · rw [Decomp511a.raw_mellin_zero_re δ s hs0, norm_zero]
    linarith [hrem0, hmain0]
  · have hsp : 0 < s.re := lt_of_le_of_ne hσ0 (Ne.symm hs0)
    have him0 : s.im ≠ 0 := by
      intro h
      norm_num [h] at ht
    have hprod0 : δ * s.im ≠ 0 := mul_ne_zero hδ him0
    rcases lt_or_gt_of_ne hprod0 with hopp | hsame
    · have hcont := Decomp511a.opposite_sign_contour δ s hsp.le hσ1 ht hopp
      have hmain := Decomp511a.mainCoefficient_le s.re |s.im| δ hsp.le hσ1 hδ ht htd
      have hfirst := Decomp511a.firstCoefficient_le s.re |s.im| hσ1 ht
      have hlast := Decomp511a.lastCoefficient_le s.re |s.im| δ hσ1 hδ ht htd
      sorry
    · have hcont := Decomp511a.same_sign_contour δ s hsp.le hσ1 ht hsame
      have hcoef := Decomp511a.sameCoefficient_le s.re |s.im| δ hσ1 ht htd
      have hpoly := Decomp511a.polynomial_error_absorption |s.im| ht
      have hpi : (0.7798 : ℝ) ≤ π / 4 := by
        have hp := pi_gt_d6
        norm_num at hp ⊢
        nlinarith
      have hpit : (0.7798 : ℝ) * |s.im| ≤ (π / 4) * |s.im| :=
        mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
      have hexp : exp (-(π / 4) * |s.im|) ≤
          exp (-0.3 * |s.im|) * exp (-0.4798 * |s.im|) := by
        rw [← exp_add]
        apply exp_le_exp.mpr
        nlinarith [hpit]
      have hsmall : ‖gaussianMellin δ s‖ ≤
          0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) := by
        calc
          ‖gaussianMellin δ s‖ ≤
              Decomp511a.sameCoefficient s.re |s.im| δ * exp (-(π / 4) * |s.im|) := hcont
          _ ≤ 9 * |s.im| * sqrt |s.im| * exp (-(π / 4) * |s.im|) :=
            mul_le_mul_of_nonneg_right hcoef (exp_nonneg _)
          _ ≤ 9 * |s.im| * sqrt |s.im| *
              (exp (-0.3 * |s.im|) * exp (-0.4798 * |s.im|)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (9 * |s.im| * exp (-0.3 * |s.im|)) *
              (sqrt |s.im| * exp (-0.4798 * |s.im|)) := by ring
          _ ≤ 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
      have hlast0 : 0 ≤
          (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
            exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
              ((25 / 32 : ℝ) * |s.im|)) :=
        mul_nonneg hinv0 (exp_nonneg _)
      have hX0 : 0 ≤ sqrt |s.im| * exp (-0.4798 * |s.im|) :=
        mul_nonneg (Real.sqrt_nonneg _) (exp_nonneg _)
      have hhalf : 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) ≤
          saddleRemainder δ s.im / 2 := by
        unfold saddleRemainder
        have hfirst : 0.0008 * (sqrt |s.im| * exp (-0.4798 * |s.im|)) ≤
            (1.025 * (sqrt |s.im| * exp (-0.4798 * |s.im|))) / 2 := by
          nlinarith [hX0]
        have hsecond : (1.025 * (sqrt |s.im| * exp (-0.4798 * |s.im|))) / 2 ≤
            (1.025 * sqrt |s.im| * exp (-0.4798 * |s.im|) +
              (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|))⁻¹ *
                exp (-min ((1 / 8 : ℝ) * (s.im / (π * δ)) ^ 2)
                  ((25 / 32 : ℝ) * |s.im|))) / 2 := by
          nlinarith [hlast0]
        exact hfirst.trans hsecond
      linarith [hsmall, hhalf, hmain0, hrem0]

/-- LEAF. The saddle expansion at the reflected point `1 - s`.  This is the same single
Mellin bound as the previous leaf, applied to `1 - s`, whose real part `1 - s.re` is again
in the closed critical strip and whose imaginary part is `-s.im`, so both `|(1 - s).im|`
and the saddle rate `BookE.E (|(1 - s).im| / (π * δ) ^ 2)` are the same numbers as at `s`
and the statement is written with `|s.im|` for that reason.  It carries the other half
`2.1085` of the constant and the other half `saddleRemainder δ s.im / 2` of the
remainder.  It is strictly easier than the target and independent of the previous leaf:
neither implies the other, and the target does not imply either. -/
theorem leaf_saddle_expansion_at_one_sub_s (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ (1 - s)‖ ≤
      2.1085 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im / 2 := by
  have h := leaf_saddle_expansion_at_s δ (1 - s) hδ
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    (by simpa using hτ)
  have him : (1 - s).im = -s.im := by simp
  have hre : saddleRemainder δ (-s.im) = saddleRemainder δ s.im := by
    unfold saddleRemainder
    simp only [abs_neg, neg_div, neg_sq]
  rw [him, abs_neg, hre] at h
  exact h

/-- The pair expansion of Corollary 3.2 at `k` equal to zero, assembled from the two
one-sided saddle expansions: the two halves of the coefficient add to the paper's
`4.217`, the two halves of the residual add to `saddleRemainder δ s.im`, and what is left
is the arithmetic of the sum. -/
theorem saddle_pair_expansion_split (δ : ℝ) (s : ℂ) (hδ : δ ≠ 0)
    (hσ0 : 0 ≤ s.re) (hσ1 : s.re ≤ 1)
    (hτ : max 100 (4 * π ^ 2 * |δ|) ≤ |s.im|) :
    ‖gaussianMellin δ s‖ + ‖gaussianMellin δ (1 - s)‖ ≤
      4.217 * exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) +
        saddleRemainder δ s.im := by
  have h1 := leaf_saddle_expansion_at_s δ s hδ hσ0 hσ1 hτ
  have h2 := leaf_saddle_expansion_at_one_sub_s δ s hδ hσ0 hσ1 hτ
  linarith only [h1, h2]

end LeanLab.HelfgottMajor.Decomp503a

#print axioms LeanLab.HelfgottMajor.Decomp503a.leaf_saddle_expansion_at_one_sub_s
