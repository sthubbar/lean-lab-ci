import LeanLab.ChenDoubleSieve.DecompF6307

/-!
# Split of `DecompF6307.leaf_lower_cand_F6307`

This file splits the lower candidate existence statement into four regime estimates:
the large level regime with `δ ≥ 1/2`, and for `0 < δ < 1/2` the three subintervals
of `s` in `[1, 10]` given by `[1, 2]`, `[2, 5]` and `[5, 10]`. The assembly combines
the four leaves by a case split on `δ` and on `s`, with no `sorry`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

/-- LEAF: the large level regime estimate, for every `δ` with `1 / 2 ≤ δ` and every
`s` in `[1, 10]`: some threshold makes the negative error a lower candidate. This is
the part of the target statement restricted to `δ ≥ 1 / 2`. -/
theorem leaf_lower_cand_F6307_large_delta {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ : 1 / 2 ≤ δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the small level regime estimate on the lower subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[1, 2]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_le_two {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the small level regime estimate on the middle subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[2, 5]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_mid {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (2 : ℝ) 5) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the small level regime estimate on the upper subinterval of `s`, for every
`δ` with `0 < δ < 1 / 2` and every `s` in `[5, 10]`: some threshold makes the negative
error a lower candidate. -/
theorem leaf_lower_cand_F6307_small_delta_s_high {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (5 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- Assembly of `DecompF6307.leaf_lower_cand_F6307` from the four regime leaves, with
the target statement unchanged. -/
theorem leaf_lower_cand_F6307_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  by_cases hδhalf : 1 / 2 ≤ δ
  · exact leaf_lower_cand_F6307_large_delta hF δ hδhalf k hk s hs ε hε
  · have hδlt : δ < 1 / 2 := lt_of_not_ge hδhalf
    by_cases hs2 : s ≤ 2
    · exact leaf_lower_cand_F6307_small_delta_s_le_two hF δ hδ hδlt k hk s
        ⟨hs.1, hs2⟩ ε hε
    · have hs2' : 2 ≤ s := le_of_lt (lt_of_not_ge hs2)
      by_cases hs5 : s ≤ 5
      · exact leaf_lower_cand_F6307_small_delta_s_mid hF δ hδ hδlt k hk s
          ⟨hs2', hs5⟩ ε hε
      · have hs5' : 5 ≤ s := le_of_lt (lt_of_not_ge hs5)
        exact leaf_lower_cand_F6307_small_delta_s_high hF δ hδ hδlt k hk s
          ⟨hs5', hs.2⟩ ε hε

end LeanLab.ChenDoubleSieve.DecompF6307
