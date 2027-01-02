import LeanLab.ChenDoubleSieve.SPLIT_leaf_lower_cand_F6307

/-!
# Split of the middle small-delta lower candidate statement

This file splits `leaf_lower_cand_F6307_small_delta_s_mid` on the middle
subinterval `s ∈ [2, 5]` into five leaves: nonnegativity of the tuple sum `Phi`,
nonnegativity of the weighted normalizer `Theta` along an admissible tuple, and
the lower sieve estimate on the three subintervals `[2, 3]`, `[3, 4]` and
`[4, 5]`, each under the hypothesis that the error `ε` is smaller than the main
term `Wu04.normalized f s`. The assembly combines the two positivity leaves when
`Wu04.normalized f s ≤ ε` and the three estimate leaves otherwise, with no
`sorry`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

private theorem phi_nonneg_z4m9 (δ : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ s : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  unfold Wu04.Phi
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem li_nonneg_z4m9 {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Wu04.li (N : ℝ) := by
  unfold Wu04.li
  apply intervalIntegral.integral_nonneg (by exact_mod_cast hN)
  intro t ht
  have ht2 : (2 : ℝ) ≤ t := ht.1
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

private theorem theta_nonneg_small_z4m9 {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  have hli := li_nonneg_z4m9 hN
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

/-- LEAF: nonnegativity of the tuple sum `Phi` on the middle subinterval of `s`.
This is the positivity step for `Wu04.Phi δ N i V Δ s`: each summand is a cast of
a counting function, hence nonnegative. -/
theorem leaf_F6307sm_phi_nonneg (δ : ℝ) (s : ℝ) (N i : ℕ) (V : Fin i → ℝ) (Δ : ℝ) :
    0 ≤ Wu04.Phi δ N i V Δ s := by
  exact phi_nonneg_z4m9 δ N i V Δ s

/-- LEAF: nonnegativity of the weighted normalizer `Theta` for an admissible tuple
with `2 ≤ N` and `0 < δ < 1 / 2`. Each summand of `Theta δ N i V Δ` has a positive
numerator, a positive totient and a nonnegative logarithm, and `li N` is
nonnegative. -/
theorem leaf_F6307sm_theta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  exact theta_nonneg_small_z4m9 hδ0 hδ hU hN

/-- LEAF: the lower sieve estimate on the subinterval `[2, 3]` of `s` with the
error strictly smaller than the main term. This is the analytic step of the
target proof on `[2, 3]`: for every admissible tuple at every sufficiently large
even `N`, the tuple sum dominates `(Wu04.normalized f s - ε) * Wu04.Theta`. -/
theorem leaf_F6307sm_sieve_lower_two_to_three {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (2 : ℝ) 3) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the lower sieve estimate on the subinterval `[3, 4]` of `s` with the
error strictly smaller than the main term. This is the analytic step of the
target proof on `[3, 4]`, the second of the three subintervals of `[2, 5]`. -/
theorem leaf_F6307sm_sieve_lower_three_to_four {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (3 : ℝ) 4) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- LEAF: the lower sieve estimate on the subinterval `[4, 5]` of `s` with the
error strictly smaller than the main term. This is the analytic step of the
target proof on `[4, 5]`, the last of the three subintervals of `[2, 5]`. -/
theorem leaf_F6307sm_sieve_lower_four_to_five {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (4 : ℝ) 5) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  sorry

/-- Assembly of `leaf_lower_cand_F6307_small_delta_s_mid` from the five leaves,
with the target statement unchanged. -/
theorem leaf_lower_cand_F6307_small_delta_s_mid_split {F f : ℝ → ℝ} (hF : IsLinearSieve F f) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (2 : ℝ) 5) (ε : ℝ) (hε : 0 < ε) : ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  by_cases hce : Wu04.normalized f s ≤ ε
  · refine ⟨2, ?_⟩
    intro N _hN h2 hEven i V Δ hU
    have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s := leaf_F6307sm_phi_nonneg δ s N i V Δ
    have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
      leaf_F6307sm_theta_nonneg hδ0 hδ hk hU h2
    have h1 : Wu04.normalized f s + -ε ≤ 0 := by linarith
    have hmul := mul_nonpos_of_nonpos_of_nonneg h1 hTheta
    linarith
  · push_neg at hce
    by_cases hs3 : s ≤ 3
    · exact leaf_F6307sm_sieve_lower_two_to_three hF δ hδ0 hδ k hk s
        ⟨hs.1, hs3⟩ ε hε hce
    · have hs3' : 3 ≤ s := le_of_lt (lt_of_not_ge hs3)
      by_cases hs4 : s ≤ 4
      · exact leaf_F6307sm_sieve_lower_three_to_four hF δ hδ0 hδ k hk s
          ⟨hs3', hs4⟩ ε hε hce
      · have hs4' : 4 ≤ s := le_of_lt (lt_of_not_ge hs4)
        exact leaf_F6307sm_sieve_lower_four_to_five hF δ hδ0 hδ k hk s
          ⟨hs4', hs.2⟩ ε hε hce

end LeanLab.ChenDoubleSieve.DecompF6307
