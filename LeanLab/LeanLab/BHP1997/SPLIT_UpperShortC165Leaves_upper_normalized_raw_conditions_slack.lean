/-
P0069 pages 3 and 51 to 53. A split of the slack normalization on the AssemblyC165 route.
The nonprincipal part of display 1.8 uses the two terms in the page 53 density.
The principal part and display 1.9 use the same normalizer.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density
import LeanLab.BHP1997.UpperPrincipalWindowScale

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF, ROUTE STEP R-0004. P0069 pages 51 to 53, displays 5.17 and 5.21 read for b1.
The modulus one case of display 1.9 for the coefficient recentered by the positive
local profile: the short window mean square of the centered coefficient at the
scale of Q has every logarithmic saving. This is display 1.9 at q = 1.
CONDITIONAL on the paper inputs Theorem 4 and Lemma 9. -/
theorem upper_slack_window_modulus_one_t12456
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → 1 ≤ sieveQ ε x →
      ∀ z : ℝ, (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) -
              (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF, ROUTE STEP R-0004. P0069 pages 43 to 52, Lemmas 29, 33 and 34 and displays
5.18, 5.22 and 5.23 read for b1. The nonprincipal characters of display 1.9 for the
coefficient recentered by the positive local profile, outside an exceptional set of
the size allowed on page 3.
CONDITIONAL on the paper inputs Theorem 4 and Lemma 9. -/
theorem upper_slack_window_nonprincipal_t12456
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * (v : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF. Class MEDIUM. P0069 pages 43 to 53, Lemmas 29, 33 and 34, and displays
5.18 to 5.23. For the coefficient recentered by the positive local profile,
the moving window satisfies display 1.9 at moduli up to Q.
CONDITIONAL on the paper inputs Theorem 4 and Lemma 9. -/
theorem upper_slack_window_of_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ} (hc : 0 < c) (hD : ∀ x m, c ≤ D x m)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ n ∈ rightInterval ε x,
      |D x m - D x n| ≤ K * |(m : ℝ) - n| / x ^ (11 / 20 + ε))
    (hmain : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  exact upper_slack_window_of_modulus_one_and_nonprincipal hε hε8 hc hD
    (upper_slack_window_modulus_one_t12456 h4 h9 hε hε8 v hc hD hLip hmain)
    (upper_slack_window_nonprincipal_t12456 h4 h9 hε hε8 v hc hD hLip hmain)

/-- P0069 page 53 with displays 1.8 and 1.9. The two estimates use the
same local profile and the same normalization. -/
theorem upper_slack_conditions_of_profile
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) ∧
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  obtain ⟨D, c, K, hc, hD, hLip, hconv, hmain⟩ :=
    upslack_raw_local_density_of_leaves h4 h9 hω hz hε hε8
  let v := ω (1 / upperC4 ε) / upperC4 ε + upperDeletedIntegral ω ε + δ
  obtain ⟨hb, hlo⟩ := upper_slack_factor_exists (v := v) hc hD (hconv δ hδ)
  exact ⟨fun x m => v / D x m, |v| / c, hb, hlo,
    upper_slack_short_distribution_of_profile hε hε8 v hc hD hLip hmain,
    upper_slack_window_of_profile h4 h9 hε hε8 v hc hD hLip hmain⟩

end LeanLab.BHP1997.DecompC165d
