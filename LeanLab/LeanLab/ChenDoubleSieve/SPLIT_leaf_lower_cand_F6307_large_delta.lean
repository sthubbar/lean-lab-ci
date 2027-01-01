import LeanLab.ChenDoubleSieve.SPLIT_leaf_lower_cand_F6307

/-!
# Split of the large delta lower candidate statement

This file splits `leaf_lower_cand_F6307_large_delta` into five smaller leaves:
the structural collapse of admissible tuples to the empty tuple when `δ ≥ 1 / 2`,
the nonnegativity of `Phi`, the vanishing of `Theta` at `δ = 1 / 2`, a lower
count bound for the sifted set, and an upper ratio bound for `Theta` against
`N / (2 log N)`. The assembly combines these leaves by a case split on whether
`1 / 2 < δ` or `δ = 1 / 2`.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

/-- LEAF: the structural step of the large delta regime. For `δ ≥ 1 / 2` and
`N ≥ 2`, the level constraint `V j ^ 2 ≤ Q δ N ≤ 1` and the lower constraint
`W δ k N ≤ V j` with `W δ k N > 1` rule out every positive tuple length `i`, so
an admissible tuple presentation has `i = 0`. -/
theorem leaf_F6307ld_index_zero {δ : ℝ} (hδ : (1 / 2 : ℝ) ≤ δ)
    {k N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hN : 2 ≤ N) (hU : Wu04.UkData δ k N i V Δ) : i = 0 := by
  sorry

/-- LEAF: the nonnegativity step for the tuple sum `Phi`. Every summand in
`Wu04.Phi δ N i V Δ s` is a cast of a natural number `Wu41.S`, hence the whole
finite sum is at least `0`. -/
theorem leaf_F6307ld_phi_nonneg (δ : ℝ) (s : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  sorry

/-- LEAF: the exact vanishing step at the critical level `δ = 1 / 2`. For the
empty tuple, `Q (1 / 2) N = 1` and `Tset` is a singleton with modulus `1`, so
the only summand of `Theta` has `log (1 / 1) = 0` in its denominator and the
value in Lean division is `0`. -/
theorem leaf_F6307ld_theta_zero_at_half (N : ℕ) (V : Fin 0 → ℝ) (Δ : ℝ) :
    Wu04.Theta (1 / 2 : ℝ) N 0 V Δ = 0 := by
  sorry

/-- LEAF: the lower count estimate for the sifted set in the regime `δ > 1 / 2`.
Since `Q δ N < 1` and `s ≥ 1`, the sifted set `S (A N) 1 N (Q δ N ^ (1 / s))`
equals the number of primes up to `N`, which exceeds `N / (2 log N)` for all
sufficiently large even `N`. -/
theorem leaf_F6307ld_sifted_lower_count {δ : ℝ} (hδ : (1 / 2 : ℝ) < δ)
    (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
      (N : ℝ) / (2 * Real.log N) ≤
        (Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) : ℝ) := by
  sorry

/-- LEAF: the upper ratio estimate for `Theta` in the regime `δ > 1 / 2`. For the
empty tuple `Theta δ N 0 V Δ` equals `4 * li N * CN N / log (Q δ N)`, which is
bounded in absolute value by `(N / (2 log N)) / |normalized f s - ε|` for all
sufficiently large even `N`, because `|log (Q δ N)|` grows like `(δ - 1 / 2) log N`
and dominates the bounded factor from `f` and `ε`. -/
theorem leaf_F6307ld_theta_ratio_bound {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ : (1 / 2 : ℝ) < δ) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → Even N →
      ∀ (V : Fin 0 → ℝ) (Δ : ℝ),
        |Wu04.normalized f s + -ε| * |Wu04.Theta δ N 0 V Δ| ≤
          (N : ℝ) / (2 * Real.log N) := by
  sorry

/-- Assembly of `leaf_lower_cand_F6307_large_delta` from the five leaves, with
the target statement unchanged. In the regime `δ > 1 / 2` the leaves reduce the
bound to the comparison between the absolute value of the product and the sifted
set count; at `δ = 1 / 2` the vanishing of `Theta` makes the left side zero. -/
theorem leaf_lower_cand_F6307_large_delta_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ : 1 / 2 ≤ δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  rcases lt_or_eq_of_le hδ with hδgt | hδeq
  · obtain ⟨N₁, hN₁⟩ := leaf_F6307ld_sifted_lower_count hδgt k hk s hs
    obtain ⟨N₂, hN₂⟩ := leaf_F6307ld_theta_ratio_bound hF δ hδgt k hk s hs ε hε
    refine ⟨max N₁ N₂, ?_⟩
    intro N hN hN2 hEven i V Δ hU
    have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
    have hi : i = 0 := leaf_F6307ld_index_zero hδgt.le hN2 hU
    cases i with
    | zero =>
      have hS := hN₁ N hN1 hN2 hEven
      have hT := hN₂ N hN2' hN2 hEven V Δ
      have hPhi : Wu04.Phi δ N 0 V Δ s =
          (Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) : ℝ) := by
        unfold Wu04.Phi
        rw [LeanLab.ChenDoubleSieve.Burst8P2.Tset_zero N V Δ]
        simp [Wu04.modulus]
      rw [hPhi]
      calc
        (Wu04.normalized f s + -ε) * Wu04.Theta δ N 0 V Δ
            ≤ |(Wu04.normalized f s + -ε) * Wu04.Theta δ N 0 V Δ| := le_abs_self _
        _ = |Wu04.normalized f s + -ε| * |Wu04.Theta δ N 0 V Δ| := abs_mul _ _
        _ ≤ (N : ℝ) / (2 * Real.log N) := hT
        _ ≤ (Wu41.S (Wu04.A N) 1 N (Wu04.Q δ N ^ (1 / s)) : ℝ) := hS
    | succ n => exact absurd hi (Nat.succ_ne_zero n)
  · have hδhalf : δ = (1 / 2 : ℝ) := hδeq.symm
    refine ⟨0, ?_⟩
    intro N _hN0 hN2 hEven i V Δ hU
    have hi : i = 0 := leaf_F6307ld_index_zero hδ hN2 hU
    cases i with
    | zero =>
      have hTheta : Wu04.Theta δ N 0 V Δ = 0 := by
        rw [hδhalf]
        exact leaf_F6307ld_theta_zero_at_half N V Δ
      have hPhi : 0 ≤ Wu04.Phi δ N 0 V Δ s :=
        leaf_F6307ld_phi_nonneg δ s N 0 V Δ
      rw [hTheta, mul_zero]
      exact hPhi
    | succ n => exact absurd hi (Nat.succ_ne_zero n)

end LeanLab.ChenDoubleSieve.DecompF6307
