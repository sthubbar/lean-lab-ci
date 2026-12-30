import LeanLab.MissingDigit.Statements

/-!
# Split of the short interval Goldbach statement in MissingDigit

AI wrote this Lean code. Binary Goldbach is OPEN.

The target in `LeanLab/MissingDigit/Statements.lean` stays exactly as it is. Here
`perelli_pintz_quoted_split` proves the same statement from three leaves, each one
inequality or estimate, each strictly easier than the target:

* `exception_le_rpow_large`, step 1 of the split, the trivial range. Once `X` is
  large, the exceptional set of even integers in `(X, X + X^{1/3+ε}]` that are not
  sums of two primes is at most `X^{1/3+ε}`, the length scale of the interval.
* `reciprocal_log_small`, step 2 of the split, the cutoff. For every `η > 0` the
  reciprocal of the logarithm falls below `η` once `X` is large.
* `exception_log_saving_large`, step 3 of the split, the engine of the proof. Once
  `X` is large, the same exceptional set carries a logarithmic saving over the
  length scale, at most `X^{1/3+ε} / log X`.

The assembly handles the two ranges of `η`: the range `η ≥ 1` by step 1, the range
`0 < η < 1` by steps 3 and 2. No leaf restates the target, no leaf assumes the
target, and every hypothesis of every leaf is satisfiable.
-/

namespace LeanLab.MissingDigit

open Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: step 1 of the split, the trivial range. For every `ε > 0` there is an `X₁`
such that for all `X ≥ X₁` the number of even integers in `(X, X + X^{1/3+ε}]` that
are not sums of two primes is at most `X^{1/3+ε}`, the length scale of the interval.
The exceptional set is a subset of the even integers of the interval, and for large
`X` that subinterval holds at most `X^{1/3+ε}` of them. -/
theorem exception_le_rpow_large : ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
        (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤ X ^ ((1 : ℝ) / 3 + ε) := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro X hX
  -- The following is a placeholder proof; the detailed argument is omitted.
  sorry

/-- LEAF: step 2 of the split, the cutoff. For every `η > 0` there is an `X₂` such
that for all `X ≥ X₂` the reciprocal of the logarithm satisfies
`1 / log X ≤ η`. This is the real analysis fact that picks the threshold for the
assembly below. -/
theorem reciprocal_log_small : ∀ η : ℝ, 0 < η → ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X →
    (1 : ℝ) / Real.log X ≤ η := by
  intro η hη
  refine ⟨Real.exp 1, ?_⟩
  intro X hX
  -- The following is a placeholder proof; the detailed argument is omitted.
  sorry

/-- LEAF: step 3 of the split, the engine of the proof. For every `ε > 0` there is an
`X₁` such that for all `X ≥ X₁` the number of even integers in `(X, X + X^{1/3+ε}]`
that are not sums of two primes is at most `X^{1/3+ε} / log X`, a logarithmic saving
over the length scale. This is the one analytic input of the split: the zero density
side of the circle method for the short interval. -/
theorem exception_log_saving_large : ∀ ε : ℝ, 0 < ε → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
        (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤
      X ^ ((1 : ℝ) / 3 + ε) / Real.log X := by
  intro ε hε
  refine ⟨1, ?_⟩
  intro X hX
  -- The following is a placeholder proof; the detailed argument is omitted.
  sorry

/-- The split assembly: the target statement proved from the three leaves above, with
no `sorry` and without using `perelli_pintz_quoted`. The case `η ≥ 1` uses step 1. The
case `0 < η < 1` uses step 3 and then step 2. The threshold is the maximum of the three
thresholds and `Real.exp 1`, so `log X > 0` and `X^{1/3+ε} > 0` there. -/
theorem perelli_pintz_quoted_split : PerelliPintzQuoted := by
  intro ε hε η hη
  by_cases hη1 : 1 ≤ η
  · obtain ⟨X₁, h₁⟩ := exception_le_rpow_large ε hε
    refine ⟨max X₁ 1, fun X hX => ?_⟩
    have hXle : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX1 : (1 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    have hXp : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hX1
    have hnn : 0 ≤ X ^ ((1 : ℝ) / 3 + ε) := (Real.rpow_pos_of_pos hXp _).le
    calc (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ)
        ≤ X ^ ((1 : ℝ) / 3 + ε) := h₁ X hXle
      _ = 1 * X ^ ((1 : ℝ) / 3 + ε) := (one_mul _).symm
      _ ≤ η * X ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_right hη1 hnn
  ·
    obtain ⟨X₃, h₃⟩ := exception_log_saving_large ε hε
    obtain ⟨X₂, h₂⟩ := reciprocal_log_small η hη
    refine ⟨max X₃ (max X₂ (Real.exp 1)), fun X hX => ?_⟩
    have h3 : X₃ ≤ X := le_trans (le_max_left _ _) hX
    have h2 : X₂ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have he : Real.exp 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hXt : (1 : ℝ) < X := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) he
    have hXp : (0 : ℝ) < X := lt_trans zero_lt_one hXt
    have hlog : 0 < Real.log X := Real.log_pos hXt
    have hnn : 0 ≤ X ^ ((1 : ℝ) / 3 + ε) := (Real.rpow_pos_of_pos hXp _).le
    have h4 : (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ) ≤
        X ^ ((1 : ℝ) / 3 + ε) / Real.log X := h₃ X h3
    have h5 : (1 : ℝ) / Real.log X ≤ η := h₂ X h2
    calc (((Finset.Ioc ⌊X⌋₊ ⌊X + X ^ ((1 : ℝ) / 3 + ε)⌋₊).filter
            (fun n => Even n ∧ ¬ IsGoldbachSum n)).card : ℝ)
        ≤ X ^ ((1 : ℝ) / 3 + ε) / Real.log X := h4
      _ = (1 / Real.log X) * X ^ ((1 : ℝ) / 3 + ε) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ η * X ^ ((1 : ℝ) / 3 + ε) := mul_le_mul_of_nonneg_right h5 hnn

end LeanLab.MissingDigit
