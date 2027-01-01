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

private theorem phi_nonneg_z8k3 (δ : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ s : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  unfold Wu04.Phi
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem li_nonneg_z8k3 {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Wu04.li (N : ℝ) := by
  unfold Wu04.li
  apply intervalIntegral.integral_nonneg (by exact_mod_cast hN)
  intro t ht
  have ht2 : (2 : ℝ) ≤ t := ht.1
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

private theorem theta_nonneg_z8k3 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  have hli := li_nonneg_z8k3 hN
  unfold Wu04.Theta
  refine mul_nonneg (mul_nonneg (by norm_num) hli) ?_
  apply Finset.sum_nonneg
  intro t ht
  have hd : 0 < Wu04.modulus t := by
    unfold Wu04.modulus
    exact Finset.prod_pos fun j _ => (Wu41.T_prime ht j).pos
  have hphi : (0 : ℝ) < Nat.totient (Wu04.modulus t) := by
    exact_mod_cast Nat.totient_pos.mpr hd
  have hlog : 0 < Real.log (Wu04.Q δ N / Wu04.modulus t) := by
    by_cases hi : i = 0
    · subst hi
      have hm : Wu04.modulus t = 1 := by simp [Wu04.modulus]
      have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
      have hQ : 1 < Wu04.Q δ N := by
        unfold Wu04.Q
        exact Real.one_lt_rpow hNr (by linarith)
      rw [hm]
      simp only [Nat.cast_one, div_one]
      exact Real.log_pos hQ
    · obtain ⟨n, hn⟩ : ∃ n, i = n + 1 := Nat.exists_eq_succ_of_ne_zero hi
      subst hn
      have hW : 1 < Wu04.W δ k N := by
        unfold Wu04.W
        exact Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) (pow_pos hδ0 _)
      have hge : Wu04.W δ k N ≤ Wu04.Q δ N / Wu04.modulus t :=
        Wu04.residual_level_ge_W (by omega) hU ht
      exact Real.log_pos (hW.trans_le hge)
  exact div_nonneg (CN_pos _).le (mul_pos hphi hlog).le

/-- LEAF: positivity of the tuple sum `Phi` in the small-δ high-s regime. This is the
nonnegativity step for `Phi δ N i V Δ s`: each summand is a cast of a counting
function, hence nonnegative. -/
theorem leaf_F6307sh_phi_nonneg {δ : ℝ} (s : ℝ) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ} :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  exact phi_nonneg_z8k3 δ N i V Δ s

/-- LEAF: positivity of the weighted normalizer `Theta` along an admissible tuple in the
small-δ high-s regime. This is the nonnegativity step for `Theta δ N i V Δ`: each
summand is `CN (modulus * N) / (totient * log (Q / modulus))` with a nonnegative
numerator, a positive totient and a logarithm that is at least `0` because the tuple
modulus never exceeds `Q δ N`. -/
theorem leaf_F6307sh_theta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  exact theta_nonneg_z8k3 hδ0 hδ hU hN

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
