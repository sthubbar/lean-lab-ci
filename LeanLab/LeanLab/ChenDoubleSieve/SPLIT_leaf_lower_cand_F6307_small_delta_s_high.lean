import LeanLab.ChenDoubleSieve.SPLIT_leaf_lower_cand_F6307

/-!
# Split of the small-δ high-`s` lower candidate statement

This file splits the lower candidate existence statement on the upper subinterval of `s`
into four leaves: the nonnegativity of the tuple sum `Phi`, the nonnegativity of the
weighted normalizer `Theta` along an admissible tuple, and the high-s lower sieve
estimate on the sub-intervals `[5, 7]` and `[7, 10]`, the latter two under the hypothesis
that the error `ε` is smaller than the main term `Wu04.normalized f s`. The assembly
combines the two positivity leaves in the regime `normalized f s ≤ ε` and the two
estimate leaves otherwise, with no `sorry`.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

/-- LEAF: positivity of the tuple sum `Phi` in the small-δ high-s regime. This is the
nonnegativity step for `Phi δ N i V Δ s`: each summand is a cast of a counting
function, hence nonnegative. -/
theorem leaf_F6307sh_phi_nonneg {δ : ℝ} (s : ℝ) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ} :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  sorry

/-- LEAF: positivity of the weighted normalizer `Theta` along an admissible tuple in the
small-δ high-s regime. This is the nonnegativity step for `Theta δ N i V Δ`: each
summand is `CN (modulus * N) / (totient * log (Q / modulus))` with a nonnegative
numerator, a positive totient and a logarithm that is at least `0` because the tuple
modulus never exceeds `Q δ N`. -/
theorem leaf_F6307sh_theta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  sorry

/-- LEAF: the lower sieve estimate on the sub-interval `[5, 7]` of `s`, with the error
strictly smaller than the main term. This is the analytic step of the target proof on
`[5, 7]`: for every admissible tuple at every sufficiently large even `N`, the tuple
sum dominates `(normalized f s - ε) * Theta`. -/
theorem leaf_F6307sh_sieve_lower_lo {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (5 : ℝ) 7) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the lower sieve estimate on the sub-interval `[7, 10]` of `s`, with the error
strictly smaller than the main term. This is the analytic step of the target proof on
`[7, 10]`, the complementary sub-interval to `[5, 7]`. -/
theorem leaf_F6307sh_sieve_lower_hi {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (7 : ℝ) 10) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- Assembly of `leaf_lower_cand_F6307_small_delta_s_high` from the four leaves, with
the target statement unchanged. -/
theorem leaf_lower_cand_F6307_small_delta_s_high_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (5 : ℝ) 10) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  by_cases hce : Wu04.normalized f s ≤ ε
  · refine ⟨2, ?_⟩
    intro N hN h2 hEven i V Δ hU
    have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := leaf_F6307sh_phi_nonneg (δ := δ) s
    have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
      leaf_F6307sh_theta_nonneg hδ0 hδ hk hU h2
    have h1 : Wu04.normalized f s + -ε ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg h1 hTheta
    linarith
  · push_neg at hce
    by_cases hs7 : s ≤ 7
    · exact leaf_F6307sh_sieve_lower_lo hF δ hδ0 hδ k hk s ⟨hs.1, hs7⟩ ε hε hce
    · have hs7' : 7 ≤ s := le_of_lt (lt_of_not_ge hs7)
      exact leaf_F6307sh_sieve_lower_hi hF δ hδ0 hδ k hk s ⟨hs7', hs.2⟩ ε hε hce

end LeanLab.ChenDoubleSieve.DecompF6307
