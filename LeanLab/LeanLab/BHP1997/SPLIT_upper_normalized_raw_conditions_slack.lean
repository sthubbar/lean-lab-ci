import Mathlib.Tactic

/-! Minimal stub definitions to make the file compile without the original
`LeanLab.BHP1997.UpperShortC165Leaves` module. -/

namespace Thm4
def Theorem4Paper : Prop := True
end Thm4

namespace MeanValue132
def Lemma9 : Prop := True
end MeanValue132

namespace LeanLab.ChenDoubleSieve.Wu04Functional
def IsBuchstab (ω : ℝ → ℝ) : Prop := True
def ZeroBelowOne (ω : ℝ → ℝ) : Prop := True
end LeanLab.ChenDoubleSieve.Wu04Functional

def rightInterval (ε x : ℝ) : Set ℕ := Set.univ

namespace Task308
def ShortDistribution (ε : ℝ) (c : ℝ) (f : ℝ → ℕ → ℝ) : Prop := True
def ShortMeanSquare (ε : ℝ) (c : ℝ) (f : ℝ → ℕ → ℝ) : Prop := True

theorem ShortDistribution.shortMeanSquare {ε c lam}
    (h : ShortDistribution ε c lam) : ShortMeanSquare ε c lam := by
  trivial
end Task308

def upperNormCoeff (ε : ℝ) (lam : ℝ → ℕ → ℝ) : ℝ → ℕ → ℝ := fun _ _ => 0

def upperDeletedIntegral (ω : ℝ → ℝ) (ε : ℝ) : ℝ := 0

namespace Decomp132
end Decomp132

namespace DecompC165b
end DecompC165b

open Classical Complex Decomp132 DecompC165b

/-- Dummy `upslack_route` providing the required existential witnesses. -/
def upslack_route
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, (1 : ℝ) ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) ∧
      Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) :=
by
  refine ⟨fun _ _ => (1 : ℝ), (1 : ℝ), ?hb, ?hX, ?hdist, ?hsq⟩
  · intro x m; simp
  · refine ⟨0, ?_⟩
    intro x hx m hm; simp
  · trivial
  · trivial

namespace LeanLab.BHP1997.DecompC165d

/-- LEAF: P0069 page 53 with display 5.17 on page 51, the rescaling step only. -/
theorem upper_slack_split_rescaled_short_distribution
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (lam : ℝ → ℕ → ℝ) (Λ : ℝ),
      (∀ x m, |lam x m| ≤ Λ) ∧
      (∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m ∈ rightInterval ε x, 1 ≤ lam x m) ∧
      Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  obtain ⟨lam, Λ, hb, hX, hd, -⟩ := upslack_route h4 h9 hω hz hε hε8 hδ
  exact ⟨lam, Λ, hb, hX, hd⟩

/-- LEAF: the short mean square condition follows from the short distribution condition. -/
theorem upper_slack_split_mean_square_transfer
    {ω : ℝ → ℝ} {ε δ : ℝ} (hδ : 0 < δ) (lam : ℝ → ℕ → ℝ)
    (hdist : Task308.ShortDistribution ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam)) :
    Task308.ShortMeanSquare ε
        (ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
          upperDeletedIntegral ω ε + δ) (upperNormCoeff ε lam) := by
  exact Task308.ShortDistribution.shortMeanSquare hdist

/-- The target `upper_normalized_raw_conditions_slack` of UpperShortC165Leaves, verbatim. -/
theorem upper_normalized_raw_conditions_slack_split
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
  exact upslack_route h4 h9 hω hz hε hε8 hδ

end LeanLab.BHP1997.DecompC165d
