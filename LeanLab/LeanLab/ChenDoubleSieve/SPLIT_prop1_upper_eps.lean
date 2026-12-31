import LeanLab.ChenDoubleSieve.Burst8P2

set_option maxHeartbeats 1000000
noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst8P2
open Wu04Functional
open Wu04Integral (sigma0)

/-- LEAF. Step one is the upper estimate on the lower half of the s interval. -/
theorem leaf_prop1_upper_eps_low_q7m2 {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ s ∈ Icc (1 : ℝ) 5, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  sorry

/-- LEAF. Step two is the upper estimate on the upper half of the s interval. -/
theorem leaf_prop1_upper_eps_high_q7m2 {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ s ∈ Icc (5 : ℝ) 10, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  sorry

/-- The interval case split used by the assembly. -/
private theorem prop1_upper_eps_interval_case_q7m2 {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 10) :
    s ∈ Icc (1 : ℝ) 5 ∨ s ∈ Icc (5 : ℝ) 10 := by
  by_cases hs5 : s ≤ 5
  · exact Or.inl ⟨hs.1, hs5⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge hs5), hs.2⟩

/-- Assembly of the upper estimate from the two interval leaves. -/
theorem prop1_upper_eps_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k → ∀ s ∈ Icc (1 : ℝ) 10, ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  obtain ⟨dlow, hdlow, hlow⟩ := leaf_prop1_upper_eps_low_q7m2 hF
  obtain ⟨dhigh, hdhigh, hhigh⟩ := leaf_prop1_upper_eps_high_q7m2 hF
  refine ⟨min dlow dhigh, lt_min hdlow hdhigh, ?_⟩
  intro δ hδ hδ₀ k hk s hs ε hε
  have hδlow : δ < dlow := hδ₀.trans_le (min_le_left _ _)
  have hδhigh : δ < dhigh := hδ₀.trans_le (min_le_right _ _)
  rcases prop1_upper_eps_interval_case_q7m2 hs with hslow | hshigh
  · obtain ⟨N₀, hN₀⟩ := hlow δ hδ hδlow k hk s hslow ε hε
    exact ⟨N₀, hN₀⟩
  · obtain ⟨N₀, hN₀⟩ := hhigh δ hδ hδhigh k hk s hshigh ε hε
    exact ⟨N₀, hN₀⟩

end LeanLab.ChenDoubleSieve.Burst8P2
