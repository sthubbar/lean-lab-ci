/-
Split of the lower part of the left middle short-window band into two consecutive parts.
The target statement is unchanged, and the assembly does not use the target theorem.

The cut is `(3 * q * sieveQ ε x) / (8 * x^(11/20+ε))`, the midpoint of the target's
one-third and five-twelfths endpoints. The first leaf adds the upper bound at this cut and the
second adds the matching lower bound. Their shift ranges meet at the cut and cover the
whole target range. Every other hypothesis is retained.

Degenerate and small-case checks. The modulus bounds force `q = 1` and allow it. For large
positive `x`, the sieve scale is nonnegative and the denominator is positive; the normalized
shift `3/8` satisfies the added bound of each leaf, with equality at the cut, together with
every original bound. At a zero denominator real division gives zero, and zero sieve
scale admits zero shift. Taking the existential threshold at least one removes small and
negative `x` from the required estimate. Empty sums give nonnegative squared norms, and all
divisions here are ordinary real division.

The assembly uses the larger leaf constant and one. The extra one makes the eventual variable
at least one, so the factors in the final bound are nonnegative, and a midpoint case split
selects the appropriate leaf. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the lower part of the lower left middle-band estimate, with the added shift bound
`z <= (3 * q * sieveQ ε x) / (8 * x^(11/20+ε))`. This is one mean-square estimate on the
shorter windows between one third and three eighths of the sieve scale. For positive scale,
the normalized shift `3/8` satisfies this restriction and all bounds of the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_left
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
        z ≤ (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) →
        z ≤ (3 * q * sieveQ ε x : ℝ) / (8 * x ^ (11 / 20 + ε)) →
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

/-- LEAF: the upper part of the lower left middle-band estimate, with the added shift bound
`(3 * q * sieveQ ε x) / (8 * x^(11/20+ε)) <= z`. This is one mean-square estimate on the
windows between three eighths and five twelfths of the sieve scale. For positive scale, the
normalized shift `3/8` satisfies this restriction and all bounds of the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_right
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
        z ≤ (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) →
        (3 * q * sieveQ ε x : ℝ) / (8 * x ^ (11 / 20 + ε)) ≤ z →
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
  obtain ⟨C, hC⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left hδ lam hdist hA
  exact ⟨C, fun x hx q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf h512 _ =>
    hC x hx q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf h512⟩

/-- Assemble the two parts of the lower left middle band using the larger constant and one.
The eventual variable is at least one, and the two shift restrictions cover the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_split {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ) (hdist : Task308.ShortDistribution ε (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) → (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z → z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) → z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) → z ≤ (5 * q * sieveQ ε x : ℝ) / (12 * x ^ (11 / 20 + ε)) → ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₁, h₁⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_left hδ lam hdist hA
  obtain ⟨C₂, h₂⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left_left_right hδ lam hdist hA
  refine ⟨max (max C₁ C₂) 1, ?_⟩
  intro x hx q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf h512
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
  by_cases hcase : z ≤ (3 * q * sieveQ ε x : ℝ) / (8 * x ^ (11 / 20 + ε))
  · exact (h₁ x (le_trans hC₁ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf h512 hcase).trans
      (hbound C₁ hC₁)
  · have hcut : (3 * q * sieveQ ε x : ℝ) / (8 * x ^ (11 / 20 + ε)) ≤ z :=
      le_of_not_ge hcase
    exact (h₂ x (le_trans hC₂ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hzhalf h512 hcut).trans
      (hbound C₂ hC₂)

end LeanLab.BHP1997.DecompC165d
