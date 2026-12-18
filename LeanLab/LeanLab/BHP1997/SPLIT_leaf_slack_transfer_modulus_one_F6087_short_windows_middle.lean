/-
Split of `leaf_slack_transfer_modulus_one_F6087_short_windows_middle` in
`LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows` into two halves of
its middle shift band. The target statement stays unchanged and is not used by the assembly.

Where the cut is made. The target keeps `1 <= q <= 1` and restricts `z` to the middle third of
the short-window range,
`(q * sieveQ ε x) / (3 * x^(11/20+ε)) <= z <= (2 * q * sieveQ ε x) / (3 * x^(11/20+ε))`.
Cutting this band at its midpoint `(q * sieveQ ε x) / (2 * x^(11/20+ε))` gives two consecutive
sub-bands: the left leaf tightens only the upper bound at the midpoint, and the right leaf adds
only the matching lower bound. Their ranges meet at the cut and together cover the whole middle
band. Each leaf keeps every hypothesis of the target and restricts only `z`, so neither restates
the whole range and neither assumes the target.

Non-vacuity and small cases. The modulus bounds force `q = 1` and admit it. Since `sieveQ ε x`
is a natural number and `x^(11/20+ε) > 0` for `x >= 1`, the normalized shift `5/12` satisfies
the left leaf together with every original bound, and `7/12` does the same for the right leaf.
At zero denominator real division gives zero, the case `sieveQ ε x = 0` admits `z = 0`, small and
negative `x` are absorbed by the existential threshold, empty integer or character sums leave a
nonnegative squared norm, and all divisions are ordinary real division.

The assembly is the case split on the midpoint cut with the common constant
`max (max C1 C2) 1`, which makes the eventual `x` at least one so every factor in the final bound
is nonnegative. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087_short_windows

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF 1 of 2. Step: the lower half of the middle short-window band, where the moving window
spans between one and three halves of the sieve scale, with the added bound
`z <= (q * sieveQ ε x) / (2 * x^(11/20+ε))`. Keeps every hypothesis of the target and restricts
only `z` to this lower half; for positive scale the normalized shift `5/12` satisfies this leaf
and all original bounds. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left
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

/-- LEAF 2 of 2. Step: the upper half of the middle short-window band, with the added bound
`(q * sieveQ ε x) / (2 * x^(11/20+ε)) <= z`. Keeps every hypothesis of the target and restricts
only `z` to this upper half; for positive scale the normalized shift `7/12` satisfies this leaf
and all original bounds. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_right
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
        (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) ≤ z →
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

/-- Assemble the two halves of the middle band with the largest of their constants and one. The
extra one makes `x` at least one, so every factor of the final bound is nonnegative, and the two
leaves cover the middle band through the midpoint case split. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle_split {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ) (hdist : Task308.ShortDistribution ε (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) → (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z → z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) → ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C₁, h₁⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle_left hδ lam hdist hA
  obtain ⟨C₂, h₂⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle_right hδ lam hdist hA
  refine ⟨max (max C₁ C₂) 1, ?_⟩
  intro x hx q hq hq1 z hzl hzu hzmid hzthird hztwothird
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
  by_cases hcase : z ≤ (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε))
  · exact (h₁ x (le_trans hC₁ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hcase).trans
      (hbound C₁ hC₁)
  · have hright : (q * sieveQ ε x : ℝ) / (2 * x ^ (11 / 20 + ε)) ≤ z :=
      le_of_not_ge hcase
    exact (h₂ x (le_trans hC₂ hx) q hq hq1 z hzl hzu hzmid hzthird hztwothird hright).trans
      (hbound C₂ hC₂)

end LeanLab.BHP1997.DecompC165d
