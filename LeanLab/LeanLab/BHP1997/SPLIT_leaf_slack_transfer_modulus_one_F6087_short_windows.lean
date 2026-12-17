/-
Split of `leaf_slack_transfer_modulus_one_F6087_short_windows` in
`LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087` into the three bands of its short
shift range. The target statement stays unchanged and is not used by the assembly.

Where the cut is made. The target fixes `1 <= q <= 1` and keeps `z` in the short half of the
moving-window range, `(q * sieveQ ε x) / (6 * x^(11/20+ε)) <= z <= (q * sieveQ ε x) / x^(11/20+ε)`.
The window `[y, y + y z]` has `y <= 3 x^(11/20+ε)`, so at the lower endpoint it spans at most
`(sieveQ ε x)/2`, at the cut `z = (q * sieveQ ε x) / (3 x^(11/20+ε))` at most `q * sieveQ ε x`,
at the cut `z = (2 q * sieveQ ε x) / (3 x^(11/20+ε))` at most `2 q * sieveQ ε x`, and at the
upper endpoint at most `3 q * sieveQ ε x`. The short half is therefore cut into three bands at
`(q * sieveQ ε x) / (3 x^(11/20+ε))` and `(2 q * sieveQ ε x) / (3 x^(11/20+ε))`: the lower band
spans at most one sieve cutoff, the middle band between one and two, and the upper band between
two and three. Each band is strictly easier than the target and the three bands cover the short
range exactly.

Each leaf keeps every hypothesis of the target unchanged and restricts only `z` to its band, so
no leaf restates the whole range and none assumes the target. Non-vacuity: the modulus bounds
force `q = 1` and admit it; for large `x` we have `sieveQ ε x >= 0` and `x^(11/20+ε) > 0`, and
the sample shifts `z = (q * sieveQ ε x) / (4 x^(11/20+ε))`,
`z = (q * sieveQ ε x) / (2 x^(11/20+ε))` and `z = (3 q * sieveQ ε x) / (4 x^(11/20+ε))` lie in
the lower, middle and upper bands respectively, while all three also satisfy the target shift
bounds. Small and negative `x` are absorbed by the existential threshold, empty character or
integer sums leave a nonnegative squared norm, and the divisions are ordinary real division.

The assembly is the case split on the two cut points together with one monotonicity step for the
common constant `max (max C1 C2) (max C3 1)`, and it leaves no goal open.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_slack_transfer_modulus_one_F6087

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF 1 of 3. Step: the lower band of the short shift range,
`z <= (q * sieveQ ε x) / (3 * x^(11/20+ε))`, where the window `[y, y + y z]` spans at most one
sieve cutoff `q * sieveQ ε x`. Keeps every hypothesis of the target and adds only this lower-band
restriction; the sample shift `z = (q * sieveQ ε x) / (4 x^(11/20+ε))` is admissible. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_lower
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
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

/-- LEAF 2 of 3. Step: the middle band of the short shift range,
`(q * sieveQ ε x) / (3 * x^(11/20+ε)) <= z <= (2 q * sieveQ ε x) / (3 * x^(11/20+ε))`, where
the window spans between one and two sieve cutoffs. Keeps every hypothesis of the target and adds
only this band restriction; the sample shift `z = (q * sieveQ ε x) / (2 x^(11/20+ε))` is
admissible. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_middle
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

/-- LEAF 3 of 3. Step: the upper band of the short shift range,
`(2 q * sieveQ ε x) / (3 * x^(11/20+ε)) <= z <= (q * sieveQ ε x) / x^(11/20+ε)`, where the
window spans between two and three sieve cutoffs. Keeps every hypothesis of the target and adds
only this band restriction; the sample shift `z = (3 q * sieveQ ε x) / (4 x^(11/20+ε))` is
admissible. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_upper
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam))
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
        (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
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

/-- The target statement, assembled from the three bands of the short shift range with no sorry.
The constant `max (max C1 C2) (max C3 1)` dominates the three band constants and keeps `x >= 1`;
the two case splits on the cut points send every admissible shift to its band, and one monotonicity
step moves the band constant up to the common one. No step uses the target theorem. -/
theorem leaf_slack_transfer_modulus_one_F6087_short_windows_split {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ) (hdist : Task308.ShortDistribution ε (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) → ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) + upperDeletedIntegral ω ε + δ : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, h1⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_lower hδ lam hdist hA
  obtain ⟨C2, h2⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_middle hδ lam hdist hA
  obtain ⟨C3, h3⟩ :=
    leaf_slack_transfer_modulus_one_F6087_short_windows_upper hδ lam hdist hA
  refine ⟨max (max C1 C2) (max C3 1), ?_⟩
  intro x hx q hq hq1 z hzl hzu hzmid
  have hx1 : (1 : ℝ) ≤ x :=
    le_trans (le_trans (le_max_right C3 1) (le_max_right (max C1 C2) (max C3 1))) hx
  have hY : (0 : ℝ) ≤ x ^ (11 / 20 + ε) :=
    Real.rpow_nonneg (le_trans (by norm_num) hx1) _
  have hlog : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx1
  have hsq : (0 : ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hlA : (0 : ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hC1K : C1 ≤ max (max C1 C2) (max C3 1) :=
    le_trans (le_max_left C1 C2) (le_max_left (max C1 C2) (max C3 1))
  have hC2K : C2 ≤ max (max C1 C2) (max C3 1) :=
    le_trans (le_max_right C1 C2) (le_max_left (max C1 C2) (max C3 1))
  have hC3K : C3 ≤ max (max C1 C2) (max C3 1) :=
    le_trans (le_max_left C3 1) (le_max_right (max C1 C2) (max C3 1))
  have hmono : ∀ C C' : ℝ, C ≤ C' →
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        C' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro C C' hCC'
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hsq) hY) hlA
  by_cases hc1 : z ≤ (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε))
  · exact le_trans
      (h1 x (le_trans hC1K hx) q hq hq1 z hzl hzu hzmid hc1)
      (hmono C1 (max (max C1 C2) (max C3 1)) hC1K)
  · have hc1' : (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z := le_of_not_ge hc1
    by_cases hc2 : z ≤ (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε))
    · exact le_trans
        (h2 x (le_trans hC2K hx) q hq hq1 z hzl hzu hzmid hc1' hc2)
        (hmono C2 (max (max C1 C2) (max C3 1)) hC2K)
    · have hc2' : (2 * q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z := le_of_not_ge hc2
      exact le_trans
        (h3 x (le_trans hC3K hx) q hq hq1 z hzl hzu hzmid hc2')
        (hmono C3 (max (max C1 C2) (max C3 1)) hC3K)

end LeanLab.BHP1997.DecompC165d
