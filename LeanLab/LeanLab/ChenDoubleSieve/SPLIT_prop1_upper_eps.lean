import LeanLab.ChenDoubleSieve.Burst8P2

set_option maxHeartbeats 1000000
noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst8P2
open Wu04Functional
open Wu04Integral (sigma0)

private theorem theta_nonneg_w6p4n {δ : ℝ} {k N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hδ : 0 < δ) (hδ14 : δ < 1 / 4) (hN2 : 2 ≤ N) (hN3 : 3 ≤ N)
    (hU : Wu04.UkData δ k N i V Δ) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  cases i with
  | zero =>
    unfold Wu04.Theta
    rw [Tset_zero N V Δ]
    simp only [Finset.sum_singleton, modulus_zero, Nat.cast_one, one_mul, div_one,
      Nat.totient_one]
    have hli : 0 ≤ Wu04.li (N : ℝ) :=
      (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le
    have hlog : 0 ≤ Real.log (Wu04.Q δ N) := by
      unfold Wu04.Q
      rw [Real.log_rpow (by exact_mod_cast (show 0 < N by omega))]
      apply mul_nonneg
      · linarith
      · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    have hCN : 0 ≤ CN N := (CN_pos N).le
    exact mul_nonneg (mul_nonneg (by norm_num) hli) (div_nonneg hCN hlog)
  | succ n =>
    unfold Wu04.Theta
    have hli : 0 ≤ Wu04.li (N : ℝ) :=
      (Wu04.li_positive (by exact_mod_cast (show 2 < N by omega))).le
    refine mul_nonneg (mul_nonneg (by norm_num) hli) ?_
    exact Finset.sum_nonneg fun t ht =>
      (Wu04.theta_summand_positive (n := n) hN2 hδ hU ht).le

private theorem upper_candidate_of_H_nonneg_w6p4n {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    {δ : ℝ} (hδ : 0 < δ) (hδ14 : δ < 1 / 4) {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : s ∈ Icc (1 : ℝ) 10) (hH : 0 ≤ Wu04.H F δ s) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  intro ε hε
  have hHk : (0 : EReal) ≤ Wu04.Hk F δ k s := by
    have hle : Wu04.H F δ s ≤ Wu04.Hk F δ k s := by
      have h := iInf_le (fun k0 : ℕ => Wu04.Hk F δ (k0 + 1) s) (k - 1)
      have hk' : (k - 1) + 1 = k := Nat.sub_add_cancel hk
      simpa [Wu04.H, hk'] using h
    exact le_trans hH hle
  have hex : ∃ N₀ : ℕ, ((-ε : ℝ) : EReal) < Wu04.Hkn F δ k N₀ s := by
    by_contra hcon
    have hall : ∀ N₀ : ℕ, Wu04.Hkn F δ k N₀ s ≤ ((-ε : ℝ) : EReal) := by
      intro N₀
      exact le_of_not_gt fun hlt => hcon ⟨N₀, hlt⟩
    have hsup : Wu04.Hk F δ k s ≤ ((-ε : ℝ) : EReal) := by
      unfold Wu04.Hk
      exact iSup_le hall
    have hneg : ((-ε : ℝ) : EReal) < (0 : EReal) := by
      exact_mod_cast (show -ε < (0 : ℝ) by linarith)
    exact not_lt_of_ge (le_trans hHk hsup) hneg
  obtain ⟨N₀, hN₀⟩ := hex
  obtain ⟨_, ⟨c', hc', rfl⟩, hlt⟩ := lt_sSup_iff.1 hN₀
  have hlt' : ((-ε : ℝ) : EReal) < (c' : EReal) := hlt
  have hc'gt : -ε < c' := by exact_mod_cast hlt'
  refine ⟨max N₀ 3, ?_⟩
  intro N hNmax hN2 hEven i V Δ hU
  have hN0le : N₀ ≤ N := le_trans (le_max_left _ _) hNmax
  have hN3 : 3 ≤ N := le_trans (le_max_right _ _) hNmax
  have h1 := hc' N hN0le hN2 hEven i V Δ hU
  have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
    theta_nonneg_w6p4n hδ hδ14 hN2 hN3 hU
  have hcoef : Wu04.normalized F s - c' ≤ Wu04.normalized F s - (-ε) := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right hcoef hTheta)

/-- LEAF. Step one is the upper estimate on the lower half of the s interval. -/
theorem leaf_prop1_upper_eps_low_q7m2 {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ s ∈ Icc (1 : ℝ) 5, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  obtain ⟨d0, hd0, hcorr⟩ := LeanLab.ChenDoubleSieve.Burst4Split.corrections_real hF
  obtain ⟨d1, hd1, hprop⟩ := LeanLab.ChenDoubleSieve.Burst4Split.proposition1 hF
  refine ⟨min (min d0 d1) (1 / 4), lt_min (lt_min hd0 hd1) (by norm_num), ?_⟩
  intro δ hδ hδlt k hk s hs ε hε
  have hδd0 : δ < d0 := (hδlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hδd1 : δ < d1 := (hδlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hδ14 : δ < 1 / 4 := hδlt.trans_le (min_le_right _ _)
  obtain ⟨H, h, hR⟩ := hcorr δ hδ hδd0
  have hHs : 0 ≤ H s := (hprop δ hδ hδd1 H h hR s (⟨hs.1, by linarith [hs.2]⟩ : s ∈ Icc (1 : ℝ) 10)).1
  have hH : 0 ≤ Wu04.H F δ s := by
    rw [← (hR s (⟨hs.1, by linarith [hs.2]⟩ : s ∈ Icc (1 : ℝ) 10)).1]
    exact_mod_cast hHs
  exact upper_candidate_of_H_nonneg_w6p4n hF hδ hδ14 hk ⟨hs.1, by linarith [hs.2]⟩ hH ε hε

/-- LEAF. Step two is the upper estimate on the upper half of the s interval. -/
theorem leaf_prop1_upper_eps_high_q7m2 {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k →
      ∀ s ∈ Icc (5 : ℝ) 10, ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, Wu04.UpperCandidate F δ k N₀ s (-ε) := by
  obtain ⟨d0, hd0, hcorr⟩ := LeanLab.ChenDoubleSieve.Burst4Split.corrections_real hF
  obtain ⟨d1, hd1, hprop⟩ := LeanLab.ChenDoubleSieve.Burst4Split.proposition1 hF
  refine ⟨min (min d0 d1) (1 / 4), lt_min (lt_min hd0 hd1) (by norm_num), ?_⟩
  intro δ hδ hδlt k hk s hs ε hε
  have hδd0 : δ < d0 := (hδlt.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hδd1 : δ < d1 := (hδlt.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hδ14 : δ < 1 / 4 := hδlt.trans_le (min_le_right _ _)
  obtain ⟨H, h, hR⟩ := hcorr δ hδ hδd0
  have hHs : 0 ≤ H s := (hprop δ hδ hδd1 H h hR s (⟨by linarith [hs.1], hs.2⟩ : s ∈ Icc (1 : ℝ) 10)).1
  have hH : 0 ≤ Wu04.H F δ s := by
    rw [← (hR s (⟨by linarith [hs.1], hs.2⟩ : s ∈ Icc (1 : ℝ) 10)).1]
    exact_mod_cast hHs
  exact upper_candidate_of_H_nonneg_w6p4n hF hδ hδ14 hk ⟨by linarith [hs.1], hs.2⟩ hH ε hε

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
