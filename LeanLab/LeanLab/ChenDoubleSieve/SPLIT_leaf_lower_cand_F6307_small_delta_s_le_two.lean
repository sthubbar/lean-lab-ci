import LeanLab.ChenDoubleSieve.SPLIT_leaf_lower_cand_F6307

/-!
# Split of `leaf_lower_cand_F6307_small_delta_s_le_two`

This file splits the lower candidate statement on the lower subinterval `s ∈ [1, 2]`
into four leaves: nonnegativity of the tuple sum `Phi`, nonnegativity of the
weighted normalizer `Theta` along an admissible tuple, and the lower sieve
estimate on the two subintervals `[1, 3 / 2]` and `[3 / 2, 2]`, each under the
hypothesis that the error `ε` is smaller than the main term `Wu04.normalized f s`.
The assembly combines the two positivity leaves when `Wu04.normalized f s ≤ ε`
and the two estimate leaves otherwise, with no `sorry`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

/-- LEAF: nonnegativity of the tuple sum `Phi` on the lower subinterval of `s`.
Each summand of `Wu04.Phi δ N i V Δ s` is a cast of a counting function, hence
nonnegative, and an empty tuple sum is `0`. -/
theorem leaf_F6307s2_phi_nonneg (δ : ℝ) (s : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  sorry

/-- LEAF: nonnegativity of the weighted normalizer `Theta` for an admissible tuple
with `2 ≤ N` and `0 < δ < 1 / 2`. Each summand of `Theta` has a nonnegative
numerator, a positive totient and a nonnegative logarithm because the tuple
modulus does not exceed `Q δ N`; `li N` is nonnegative for `N ≥ 2`. -/
theorem leaf_F6307s2_theta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  sorry

/-- LEAF: the lower sieve estimate on the subinterval `[1, 3 / 2]` of `s` with the
error strictly smaller than the main term. This is the first analytic step of the
target proof on `[1, 2]`: for every admissible tuple at every sufficiently large
even `N`, the tuple sum dominates `(Wu04.normalized f s - ε) * Wu04.Theta`. -/
theorem leaf_F6307s2_sieve_lower_one_to_three_halves {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (1 : ℝ) (3 / 2)) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the lower sieve estimate on the subinterval `[3 / 2, 2]` of `s` with the
error strictly smaller than the main term. This is the second analytic step of the
target proof on `[1, 2]`, the complementary subinterval to `[1, 3 / 2]`. -/
theorem leaf_F6307s2_sieve_lower_three_halves_to_two {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (3 / 2 : ℝ) 2) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- Assembly of `leaf_lower_cand_F6307_small_delta_s_le_two` from the four leaves,
with the target statement unchanged. -/
theorem leaf_lower_cand_F6307_small_delta_s_le_two_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  by_cases hce : Wu04.normalized f s ≤ ε
  · refine ⟨2, ?_⟩
    intro N _hN h2 hEven i V Δ hU
    have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := leaf_F6307s2_phi_nonneg δ s N i V Δ
    have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
      leaf_F6307s2_theta_nonneg hδ0 hδ hk hU h2
    have h1 : Wu04.normalized f s + -ε ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg h1 hTheta
    linarith
  · push_neg at hce
    by_cases hs32 : s ≤ 3 / 2
    · exact leaf_F6307s2_sieve_lower_one_to_three_halves hF δ hδ0 hδ k hk s
        ⟨hs.1, hs32⟩ ε hε hce
    · have hs32' : 3 / 2 ≤ s := le_of_lt (lt_of_not_ge hs32)
      exact leaf_F6307s2_sieve_lower_three_halves_to_two hF δ hδ0 hδ k hk s
        ⟨hs32', hs.2⟩ ε hε hce

end LeanLab.ChenDoubleSieve.DecompF6307
