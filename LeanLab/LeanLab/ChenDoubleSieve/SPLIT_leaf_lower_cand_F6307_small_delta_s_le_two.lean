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
  unfold Wu04.Phi
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem li_nonneg_q3v7 {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Wu04.li (N : ℝ) := by
  unfold Wu04.li
  apply intervalIntegral.integral_nonneg (by exact_mod_cast hN)
  intro t ht
  have ht2 : (2 : ℝ) ≤ t := ht.1
  exact inv_nonneg.mpr (Real.log_nonneg (by linarith))

/-- LEAF: nonnegativity of the weighted normalizer `Theta` for an admissible tuple
with `2 ≤ N` and `0 < δ < 1 / 2`. Each summand of `Theta` has a nonnegative
numerator, a positive totient and a nonnegative logarithm because the tuple
modulus does not exceed `Q δ N`; `li N` is nonnegative for `N ≥ 2`. -/
theorem leaf_F6307s2_theta_nonneg {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) {N i : ℕ} {V : Fin i → ℝ} {Δ : ℝ}
    (hU : Wu04.UkData δ k N i V Δ) (hN : 2 ≤ N) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  have hli := li_nonneg_q3v7 hN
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

/-- LEAF: the lower sieve estimate on the subinterval `[1, 3 / 2]` of `s` with the
error strictly smaller than the main term. This is the first analytic step of the
target proof on `[1, 2]`: for every admissible tuple at every sufficiently large
even `N`, the tuple sum dominates `(Wu04.normalized f s - ε) * Wu04.Theta`. -/
theorem leaf_F6307s2_sieve_lower_one_to_three_halves {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (1 : ℝ) (3 / 2)) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  have hf0 : f s = 0 := (hF.2.2.1 s (by linarith [hs.1]) (by linarith [hs.2])).2
  have hnorm : Wu04.normalized f s = 0 := by
    unfold Wu04.normalized
    rw [hf0]
    simp
  linarith

/-- LEAF: the lower sieve estimate on the subinterval `[3 / 2, 2]` of `s` with the
error strictly smaller than the main term. This is the second analytic step of the
target proof on `[1, 2]`, the complementary subinterval to `[1, 3 / 2]`. -/
theorem leaf_F6307s2_sieve_lower_three_halves_to_two {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (k : ℕ) (hk : 1 ≤ k)
    (s : ℝ) (hs : s ∈ Icc (3 / 2 : ℝ) 2) (ε : ℝ) (hε : 0 < ε)
    (hεs : ε < Wu04.normalized f s) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  have hf0 : f s = 0 := (hF.2.2.1 s (by linarith [hs.1]) hs.2).2
  have hnorm : Wu04.normalized f s = 0 := by
    unfold Wu04.normalized
    rw [hf0]
    simp
  linarith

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
