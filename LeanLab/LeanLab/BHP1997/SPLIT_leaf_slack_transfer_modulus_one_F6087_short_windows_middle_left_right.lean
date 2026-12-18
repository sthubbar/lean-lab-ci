/-
Split of the upper part of the middle short-window band into two consecutive pieces.
The target statement is unchanged, and the assembly does not use the target theorem.

The cut is `(11 * q * sieveQ ε x) / (24 * x^(11/20+ε))`, the midpoint of the target's
five-twelfths and one-half endpoints. The lower leaf adds the upper bound at this cut and
the upper leaf adds the matching lower bound. Their shift ranges meet at the cut and cover
the whole target range. Every other hypothesis is retained.

Checks at boundary values. The modulus bounds force `q = 1` and allow it. For large
positive `x`, the sieve scale is nonnegative and the denominator is positive; normalized
shifts `3/8` and `1/2` respectively satisfy the lower and upper leaf hypotheses together
with the original bounds. At a zero denominator real division gives zero, and zero sieve
scale admits zero shift. Taking the existential threshold at least one removes small and
negative `x` from the required estimate. Empty sums give nonnegative squared norms, and all
divisions here are ordinary real division.

The assembly uses the larger leaf constant and one. The extra one makes the eventual variable
at least one, so the factors in the final bound are nonnegative, and a midpoint case split
selects the appropriate leaf.
-/
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the lower part of the upper middle-band estimate, with the added shift bound
`z <= (11 * q * sieveQ ε x) / (24 * x^(11/20+ε))`. This is the mean-square estimate on the
shorter windows between five twelfths and eleven twenty-fourths of the sieve scale. For
positive scale, the normalized shift `7/16` satisfies this restriction and all bounds of the
target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_lower
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
        (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
        z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) →
        (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ (11 * q * sieveQ ε x : ℝ) / (24 * x ^ (11 / 20 + ε)) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ *
                ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
                    (1/4+(2*(1/16-1/10^5))/8-ε) +
                  upperDeletedIntegral ω ε + δ : ℝ) : ℂ) /
                  Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the upper part of the upper middle-band estimate, with the added shift bound
`(11 * q * sieveQ ε x) / (24 * x^(11/20+ε)) <= z`. This is the mean-square estimate on the
windows between eleven twenty-fourths and one half of the sieve scale. For positive scale,
the normalized shift `1/2` satisfies this restriction and all bounds of the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_upper
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
        (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
        z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) →
        (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) ≤ z →
        (11 * q * sieveQ ε x : ℝ) / (24 * x ^ (11 / 20 + ε)) ≤ z →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ *
                ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
                    (1/4+(2*(1/16-1/10^5))/8-ε) +
                  upperDeletedIntegral ω ε + δ : ℝ) : ℂ) /
                  Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assemble the two parts of the upper middle band using the larger constant and one.
The eventual variable is at least one, and the two shift restrictions cover the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_split
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
        (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
        z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) →
        (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) ≤ z →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ *
                ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) /
                    (1/4+(2*(1/16-1/10^5))/8-ε) +
                  upperDeletedIntegral ω ε + δ : ℝ) : ℂ) /
                  Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₁, h₁⟩ := leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_lower hδ lam hdist hA
  obtain ⟨C₂, h₂⟩ := leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_right_upper hδ lam hdist hA
  refine ⟨max (max C₁ C₂) 1, ?_⟩
  intro x hx q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf hz512
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hx
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_nonneg (le_trans (by norm_num) hx1) _
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hC₁ : C₁ ≤ max (max C₁ C₂) 1 :=
    le_trans (le_max_left C₁ C₂) (le_max_left _ 1)
  have hC₂ : C₂ ≤ max (max C₁ C₂) 1 :=
    le_trans (le_max_right C₁ C₂) (le_max_left _ 1)
  have hbound : ∀ C : ℝ, C ≤ max (max C₁ C₂) 1 →
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max C₁ C₂) 1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by
    intro C hC
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hY)
      (Real.rpow_nonneg hlog _)
  by_cases hcase : z ≤ (11 * q * sieveQ ε x : ℝ) / (24 * x ^ (11 / 20 + ε))
  · exact (h₁ x (le_trans hC₁ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf hz512 hcase).trans
      (hbound C₁ hC₁)
  · have hright : (11 * q * sieveQ ε x : ℝ) / (24 * x ^ (11 / 20 + ε)) ≤ z :=
      le_of_not_ge hcase
    exact (h₂ x (le_trans hC₂ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf hz512 hright).trans
      (hbound C₂ hC₂)

end LeanLab.BHP1997.DecompC165d
