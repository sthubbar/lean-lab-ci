import LeanLab.HelfgottMajor.DecompF8919

/-!
# Split of `LEAF_remainder_bound_q7` in `LeanLab.HelfgottMajor.DecompF8919`

The sealed statement compares the Euler-Maclaurin remainder bound for
conductor `7` against the explicit sum over `a = 1, ..., 6`. The split
separates the character-weighted sum estimate, the positivity of the
denominator and of the scalar power, the nonnegativity of the sum, and the
half-box norm factor. The first four steps are elementary; the last step is
the point where the numerical constant `3 / 2` enters, and it fails at
`s = 9 / 10 + i` where the norm factor is about `1.5203`. The assembly
combines the leaves into the sealed inequality with no sorry of its own.
-/

namespace LeanLab.HelfgottMajor.DecompF8919
open Complex

variable {q : ℕ} [NeZero q]

open MeasureTheory Set Filter Topology HurwitzZeta DirichletCharacter

/-- LEAF: The half-box norm factor step. The quotient
`‖s‖ * ‖s + 1‖ / (s.re + 1)` is separated from the character sum and
scalar, and is bounded by `3 / 2` on the half-box. -/
theorem LEAF_factor_bound_three_halves (s : ℂ) (hs0 : 1 / 2 ≤ s.re)
    (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) :
    ‖s‖ * ‖s + 1‖ / (s.re + 1) ≤ 1.5 := by
  sorry

/-- LEAF: The character-weighted sum bound step. Using `‖χ a‖ ≤ 1` and
`χ 7 = 0`, the sum over `a = 1, ..., 7` is bounded by the unweighted sum
over `a = 1, ..., 6`. -/
theorem LEAF_sum_bound_q7 (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ)
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) :
    (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))
      ≤ ∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := by
  rw [Finset.sum_Icc_succ_top (a := 1) (b := 6) (by norm_num)
    (f := fun a => ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))]
  have hχ7 : χ (7 : ℕ) = 0 := by
    haveI : Fact (1 < 7) := ⟨by norm_num⟩
    have h0 : ((7 : ℕ) : ZMod 7) = 0 := ZMod.natCast_self 7
    rw [h0]
    exact χ.map_zero
  rw [hχ7, norm_zero, zero_mul, add_zero]
  apply Finset.sum_le_sum
  intro a ha
  have hnorm : ‖χ a‖ ≤ 1 := χ.norm_le_one (a : ZMod 7)
  have hq : 0 ≤ ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := by
    apply Real.rpow_nonneg
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    linarith
  nlinarith [norm_nonneg (χ a), hnorm, hq]

/-- LEAF: The denominator positivity step. On the half-box,
`s.re + 1` is positive, so division by it is legitimate and preserves
inequality directions. -/
theorem LEAF_denom_pos (s : ℂ) (hs0 : 1 / 2 ≤ s.re) :
    0 < s.re + 1 := by
  linarith

/-- LEAF: The scalar power nonnegativity step. The factor
`(7 : ℝ) ^ (-s.re)` is nonnegative, so multiplying an inequality of sums
by it preserves the direction. -/
theorem LEAF_pow_seven_nonneg (s : ℂ) :
    0 ≤ (7 : ℝ) ^ (-s.re) := by
  exact Real.rpow_nonneg (by norm_num) (-s.re)

/-- LEAF: The weighted sum nonnegativity step. Every term in the sum over
`a = 1, ..., 7` is a nonnegative norm times a nonnegative power of a
positive base, hence the whole finite sum is nonnegative. -/
theorem LEAF_weighted_sum_nonneg (χ : DirichletCharacter ℂ 7) (s : ℂ) :
    0 ≤ ∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
      ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1) := by
  apply Finset.sum_nonneg
  intro a ha
  apply mul_nonneg (norm_nonneg (χ a))
  apply Real.rpow_nonneg
  have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith

/-- The factor at `s = 9 / 10 + i` strictly exceeds `3 / 2`, computed from
the squared moduli; this is the witness that the factor leaf fails. -/
private theorem factor_witness_gt_three_halves :
    (1.5 : ℝ) < ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ)‖ * ‖(⟨(9 : ℝ) / 10, 1⟩ : ℂ) + 1‖ /
      ((⟨(9 : ℝ) / 10, 1⟩ : ℂ).re + 1) := by
  let s : ℂ := ⟨9 / 10, 1⟩
  change (1.5 : ℝ) < ‖s‖ * ‖s + 1‖ / (s.re + 1)
  apply lt_of_not_ge
  intro hle
  have hp : 0 < s.re + 1 := by norm_num [s]
  have hprod := (div_le_iff₀ hp).mp hle
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖) hprod 2
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm] at hsq
  norm_num [Complex.normSq_apply, Complex.add_re, Complex.add_im, s] at hsq

/-- Assembly of `LEAF_remainder_bound_q7` from the five leaves: rewrite the
left side using the positive denominator, apply the factor bound, multiply by
the nonnegative scalar and weighted sum, and apply the sum bound. -/
theorem LEAF_remainder_bound_q7_split (χ : DirichletCharacter ℂ 7) (hχ : χ.IsPrimitive) (s : ℂ) (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re < 1) (ht0 : 0 < s.im) (ht1 : s.im ≤ 1) : ‖s‖ * ‖s + 1‖ / 12 * (7 : ℝ) ^ (-s.re) * (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) / (s.re + 1) ≤ 1.5 / 12 * (7 : ℝ) ^ (-s.re) * (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ), ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by
  have hfac := LEAF_factor_bound_three_halves s hs0 hs1 ht0 ht1
  have hsum := LEAF_sum_bound_q7 χ hχ s hs0 hs1
  have hden := LEAF_denom_pos s hs0
  have hp := LEAF_pow_seven_nonneg s
  have hA := LEAF_weighted_sum_nonneg χ s
  have hL :
      ‖s‖ * ‖s + 1‖ / 12 * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) / (s.re + 1) =
        (‖s‖ * ‖s + 1‖ / (s.re + 1)) / 12 * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by
    field_simp [ne_of_gt hden]
  rw [hL]
  have hfac12 : ‖s‖ * ‖s + 1‖ / (s.re + 1) / 12 ≤ 1.5 / 12 :=
    div_le_div_of_nonneg_right hfac (by norm_num)
  have hstep1 :
      (‖s‖ * ‖s + 1‖ / (s.re + 1)) / 12 * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) ≤
        (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by
    calc
      (‖s‖ * ‖s + 1‖ / (s.re + 1)) / 12 * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) =
        ((‖s‖ * ‖s + 1‖ / (s.re + 1)) / 12) *
          ((7 : ℝ) ^ (-s.re) *
            (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
              ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))) := by ring
      _ ≤ (1.5 / 12) *
          ((7 : ℝ) ^ (-s.re) *
            (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
              ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1))) :=
        mul_le_mul_of_nonneg_right hfac12 (mul_nonneg hp hA)
      _ = (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by ring
  have hstep2 :
      (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) ≤
        (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by
    calc
      (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) =
        ((1.5 / 12) * (7 : ℝ) ^ (-s.re)) *
          (∑ a ∈ (Finset.Icc 1 7 : Finset ℕ),
            ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by ring
      _ ≤ ((1.5 / 12) * (7 : ℝ) ^ (-s.re)) *
          (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hp)
      _ = (1.5 / 12) * (7 : ℝ) ^ (-s.re) *
          (∑ a ∈ (Finset.Icc 1 6 : Finset ℕ),
            ((3 : ℝ) + (a : ℝ) / 7) ^ (-s.re - 1)) := by ring
  exact hstep1.trans hstep2

end LeanLab.HelfgottMajor.DecompF8919
