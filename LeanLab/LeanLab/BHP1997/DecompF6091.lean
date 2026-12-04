/-
Split of the OPEN leaf `upper_slack_split_principal_long_prefix` of
SPLIT_upper_slack_split_slack_distribution into leaf lemmas: the delta value for the principal
character, the filter identity when the prefix reaches the left endpoint of the right interval,
and the core norm estimate. The new file imports only
LeanLab.BHP1997.SPLIT_upper_slack_split_slack_distribution, adds no definition, and leaves every
sealed statement untouched. The assembly
`upper_slack_split_principal_long_prefix_F6091` has the statement of the target verbatim and is
proved from the leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_slack_split_slack_distribution

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the delta factor for the principal character is one. When `χ = 1`, the definition of
`Thm2.delta` gives `1`, so the density term in the centered sum carries coefficient one. This is a
one-line simplification, strictly weaker than the target. -/
theorem delta_principal_eq_one_F6091 {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ : χ = 1) :
    Thm2.delta χ = 1 := by
  sorry

/-- LEAF: when the prefix bound `t` is at least `x ^ (11/20 + ε)`, the filtered right interval
equals the whole right interval, because every element of `rightInterval ε x` exceeds
`⌊x ^ (11/20 + ε)⌋₊` and is at most `⌊2 * x ^ (11/20 + ε)⌋₊`, hence its real value lies in
`[x ^ (11/20 + ε), 2 * x ^ (11/20 + ε)]` and satisfies `(m : ℝ) ≤ t`. This is a set identity,
strictly weaker than the target. -/
theorem filter_rightInterval_eq_of_ge_F6091 {ε x t : ℝ}
    (ht : x ^ (11 / 20 + ε) ≤ t) :
    (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) = rightInterval ε x := by
  sorry

/-- LEAF: the core norm estimate for the principal character on the full right interval. With
`χ = 1` and the filter equal to the whole right interval, the centered sum over the right
interval is bounded by `C * x ^ (11/20 + ε) * Real.log x ^ (-A)`. This isolates the analytic
content, strictly weaker than the target because it assumes the filter identity already. -/
theorem principal_full_interval_norm_bound_F6091
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε lam x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
          Thm2.delta (1 : DirichletCharacter ℂ q) *
            ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
              upperDeletedIntegral ω ε + δ : ℝ)) /
            Real.log (x ^ (11 / 20 + ε)))‖ ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The target `upper_slack_split_principal_long_prefix` of
SPLIT_upper_slack_split_slack_distribution, verbatim, assembled from the three leaves. The
principal character has delta one, the filter is the whole right interval on the long prefix, and
the core norm bound supplies the estimate. No other input is used and the target declaration is
not used. -/
theorem upper_slack_split_principal_long_prefix_F6091
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {lam : ℝ → ℕ → ℝ} {Λ : ℝ} (hb : ∀ x m, |lam x m| ≤ Λ)
    (hX : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 → ∀ t : ℝ,
        x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ *
              ((ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
                upperDeletedIntegral ω ε + δ : ℝ)) /
              Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC⟩ := principal_full_interval_norm_bound_F6091 h4 h9 hω hz hε hε8 hδ hb hX hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqx χ hχ t htlow hthigh
  rw [hχ, delta_principal_eq_one_F6091 hχ]
  rw [filter_rightInterval_eq_of_ge_F6091 htlow]
  exact hC x hx q hq hqx t htlow hthigh

end LeanLab.BHP1997.DecompC165d
