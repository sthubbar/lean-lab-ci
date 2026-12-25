/-
P0069 pages 3 and 51 to 53. A split of the slack normalization on the AssemblyC165 route.
The nonprincipal part of display 1.8 uses the two terms in the page 53 density.
The principal part and display 1.9 use the same normalizer.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upslack_raw_local_density
import LeanLab.BHP1997.SPLIT_P04_upper_slack

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF. Class MEDIUM. P0069 pages 43 to 53, Lemmas 29, 33 and 34, and displays
5.18 to 5.23. For the coefficient recentered by the positive local profile,
the moving window satisfies display 1.9 at moduli up to Q.
CONDITIONAL on the paper inputs Theorem 4 and Lemma 9. Since P04, 2026-12-25, proved from the
five leaves of SPLIT_P04_upper_slack, the four piece leaves of Lemmas 33, 34 and 29 and the
principal character leaf of page 52; the statement is unchanged. -/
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
    Task308.ShortMeanSquare ε v (upperNormCoeff ε (fun x m => v / D x m)) :=
  p04_upper_slack_window_of_profile h4 h9 hε hε8 v hc hD hLip hmain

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
