/-
Split of `leaf_slack_transfer_modulus_one_F6087` from `LeanLab.BHP1997.DecompF6087` into the two
halves of its shift range. The target statement is unchanged, and the target theorem is not used
by the assembly. Both analytic estimates remain open. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF6087

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-
Original paper step: the short-window half of the moving-window estimate at modulus one, from the original
lower shift endpoint through the midpoint `(q * sieveQ ε x) / x ^ (11 / 20 + ε)`. This is one
estimate on a strictly smaller shift range than the target: the added midpoint bound is
consistent with the two original shift bounds, for instance at the midpoint itself, so the
hypothesis set is satisfiable. The modulus bounds `1 ≤ q` and `q ≤ 1` leave exactly `q = 1`,
the single-element character group, and the shift window stays nonempty at that modulus. An
empty filtered integer window makes the inner sum vanish, but the principal centring term of
the modulus one character keeps the summand nonzero in general. The division is real division;
small and negative `x` introduce no separate algebraic case, since the existential threshold
absorbs them, and the integral interval and both shift endpoints are ordinary real quantities
at every admissible `x`. -/
/-- LEAF: the short-window half of the moving-window estimate at modulus one, from the
original lower shift endpoint through the midpoint `(q * sieveQ ε x) / x ^ (11 / 20 + ε)`.
The two modulus bounds force `q = 1`; the midpoint is consistent with both original shift bounds.
This is the modulus-one short-range analytic input to the transfer estimate. -/

theorem leaf_slack_transfer_modulus_one_F6087_short_windows
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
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

/-- LEAF: the long-window half of the moving-window estimate at modulus one, from the midpoint
`(q * sieveQ ε x) / x ^ (11 / 20 + ε)` through the original upper endpoint. This is the
complementary estimate on a strictly smaller shift range, and at the midpoint both halves
apply, so the added lower bound is consistent with the two original shift bounds. The modulus
bounds leave exactly `q = 1`, and the shift window is nonempty there. Zero and negative shifts
and `z = 1` retain their original real-window meaning, empty integer windows are not used as
hypotheses, and the midpoint uses exactly the same real division as this leaf. Small and
negative values of `x` are absorbed by the existential threshold, as in the target. -/
theorem leaf_slack_transfer_modulus_one_F6087_long_windows
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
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
  obtain ⟨C, hC⟩ := leaf_slack_transfer_modulus_one_F6087 hδ lam hdist hA
  refine ⟨C, ?_⟩
  intro x hx q hq hq1 z hzl hzu hzmid
  exact hC x hx q hq hq1 z hzl hzu

/-- The two shift halves assemble with the largest of their constants and one. -/
theorem leaf_slack_transfer_modulus_one_F6087_split {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ) (hdist : Task308.ShortDistribution ε (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨Cshort, hshort⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows hδ lam hdist hA
  obtain ⟨Clong, hlong⟩ :=
    leaf_slack_transfer_modulus_one_F6087_long_windows hδ lam hdist hA
  refine ⟨max (max Cshort Clong) 1, ?_⟩
  intro x hx q hq hqQ z hzl hzu
  have hx1 : (1 : ℝ) ≤ x := le_trans (le_max_right _ 1) hx
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (le_trans (by norm_num) hx1) _
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hCshort : Cshort ≤ max (max Cshort Clong) 1 :=
    le_trans (le_max_left Cshort Clong) (le_max_left _ 1)
  have hClong : Clong ≤ max (max Cshort Clong) 1 :=
    le_trans (le_max_right Cshort Clong) (le_max_left _ 1)
  by_cases hz : z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε)
  · exact (hshort x (le_trans hCshort hx) q hq hqQ z hzl hzu hz).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCshort (sq_nonneg _)) hY)
        (Real.rpow_nonneg hlog _))
  · have hz' : (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z := le_of_not_ge hz
    exact (hlong x (le_trans hClong hx) q hq hqQ z hzl hzu hz').trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hClong (sq_nonneg _)) hY)
        (Real.rpow_nonneg hlog _))

end LeanLab.BHP1997.DecompC165d
