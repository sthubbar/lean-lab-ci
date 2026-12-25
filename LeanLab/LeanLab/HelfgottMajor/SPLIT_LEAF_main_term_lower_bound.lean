import LeanLab.HelfgottMajor.DecompF8919

/-!
# Split of `LEAF_main_term_lower_bound` in `LeanLab.HelfgottMajor.DecompF8919`

The main-term lower bound is reduced to five smaller statements: scaling the
factor `7 ^ (-s)`, dropping the vanishing term at `a = 7`, splitting each
bracket into the finite partial sum and its three tail terms, a uniform bound
on the tail sum, and a lower bound on the finite partial sum. The assembly
combines them by factoring out the positive norm of `7 ^ (-s)` and applying
the reverse triangle inequality.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta DirichletCharacter

/-- LEAF: The scalar factor `(7 : ℂ) ^ (-s)` pulls out of the norm as the
positive real factor `(7 : ℝ) ^ (-s.re)`. This step is the norm-scaling
identity for the main term. -/
theorem LEAF_scale_norm (χ : DirichletCharacter ℂ 7) (s : ℂ) :
    ‖(7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖
      = (7 : ℝ) ^ (-s.re) *
        ‖∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
          ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := by
  sorry

/-- LEAF: The term at `a = 7` vanishes because `χ 7 = 0`, so the sum over
`Finset.Icc 1 7` equals the sum over `Finset.Icc 1 6`. This step removes the
vanishing endpoint of the character sum. -/
theorem LEAF_drop_seventh_term (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ) :
    ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)
      = ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12) := by
  sorry

/-- LEAF: Each Euler-Maclaurin bracket splits into its finite sum over
`n < 3` plus the three remainder terms, and the character-weighted sum
distributes over this split. This step separates the partial sum from the
tail. -/
theorem LEAF_split_partial_tail (χ : DirichletCharacter ℂ 7) (s : ℂ) :
    ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)
      = (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12) := by
  sorry

/-- LEAF: The finite partial sum over `n < 3` has norm at least
`7 ^ (-s.re) * (sum over a = 1..6 of (3 + a/7) ^ (-s.re)) / 2` after the
scalar factor is accounted for; equivalently its norm is at least
`(sum _a (3 + a/7) ^ (-s.re)) / 2 + 1`, leaving room for the tail. This step
is the main-term lower bound for the finite Hurwitz sum. -/
theorem LEAF_partial_sum_lower_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))‖
      ≥ (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 + 1 := by
  sorry

/-- LEAF: The three-term Euler-Maclaurin tail sum has norm at most 1
throughout the half-box `1/2 ≤ Re s < 1`, `0 < Im s ≤ 1`. This step is the
uniform tail estimate. -/
theorem LEAF_tail_norm_bound (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
      (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ ≤ 1 := by
  sorry

/-- Assembly of `LEAF_main_term_lower_bound` from the five leaves. The scalar
`7 ^ (-s)` is pulled out of the norm, the vanishing seventh term is dropped,
the sum is split into its partial-sum and tail parts, and the reverse triangle
inequality combines the partial-sum lower bound with the tail upper bound. -/
theorem LEAF_main_term_lower_bound_split (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖(7 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), χ a *
      ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)) +
        ((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
        s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖
      ≥ (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
  have hdrop := LEAF_drop_seventh_term χ hχ s
  have hsplit := LEAF_split_partial_tail χ s
  have hlow := LEAF_partial_sum_lower_bound χ hχ s hs0 hs1 ht0 ht1
  have htail := LEAF_tail_norm_bound χ hχ s hs0 hs1 ht0 ht1
  rw [LEAF_scale_norm χ s, hdrop, hsplit]
  have hrev :
      ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ ≥
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 := by
    have htri := norm_sub_norm_le
      (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s)))
      (-(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
        (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
          ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)))
    rw [norm_neg, sub_neg_eq_add] at htri
    linarith only [htri, hlow, htail]
  have hp : 0 < (7 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_left hrev (le_of_lt hp)
  have hgoal :
      (7 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2 ≤
      (7 : ℝ) ^ (-s.re) *
        ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
        ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
          (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
            ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
            s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := by
    calc
      (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2
          = (7 : ℝ) ^ (-s.re) *
            ((∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re)) / 2) := by
              ring
      _ ≤ (7 : ℝ) ^ (-s.re) *
          ‖(∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
            (∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 7) ^ (-s))) +
          ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), χ a *
            (((3 : ℂ) + (a : ℂ) / 7) ^ (1 - s) / (s - 1) +
              ((3 : ℂ) + (a : ℂ) / 7) ^ (-s) / 2 +
              s * ((3 : ℂ) + (a : ℂ) / 7) ^ (-s - 1) / 12)‖ := hmul
  exact hgoal

end LeanLab.HelfgottMajor.DecompF8919
