import LeanLab.ChenDoubleSieve.Burst8P2

/-!
# SPLIT of `Burst8P2.prop1_lower_eps`, FREE-nv-7 task6307

Target: Wu 2004 Proposition 1, page 10, lower half, as stated in
`LeanLab.ChenDoubleSieve.Burst8P2.prop1_lower_eps`. The statement is an existence of a
positive sieve parameter δ₀ followed by a uniform lower candidate statement for every
ε > 0. This file splits it into two leaves: the trivial positivity of δ₀ and the
analytic per-parameter lower candidate existence. The assembly
`prop1_lower_eps_F6307` copies the target statement character for character and is
proved from the leaves with no sorry.

AI wrote this Lean code. Binary Goldbach is OPEN; Proposition 1 is an input bound for D(N).
-/

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.DecompF6307
open Wu04Functional

/-- LEAF: first step of the split of `prop1_lower_eps`. The existence of a positive
threshold δ₀. This is the quantifier prefix of Wu 2004 Proposition 1 page 10; any
positive real, here 1, serves. -/
theorem leaf_pos_delta_F6307 : ∃ δ₀ : ℝ, 0 < δ₀ := by
  exact ⟨1, one_pos⟩

/-- The normalizer is nonnegative for an admissible tuple when the level of
 distribution satisfies `δ < 1 / 2`. The empty tuple is handled by its explicit
 normalizer formula. A nonempty tuple has a positive normalizer by the existing
 positivity theorem. -/
private theorem theta_nonneg_of_admissible_F6307 {δ k N i : ℕ} {V : Fin i → ℝ}
    {Δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hN : 3 ≤ N)
    (hU : Wu04.UkData δ k N i V Δ) :
    0 ≤ Wu04.Theta δ N i V Δ := by
  cases i with
  | zero =>
    have hQ : 1 < Wu04.Q δ N := by
      change 1 < (N : ℝ) ^ (1 / 2 - δ)
      exact Real.one_lt_rpow (by exact_mod_cast (show 0 < N by omega)) (by linarith)
    have hlogQ : 0 < Real.log (Wu04.Q δ N) := Real.log_pos hQ
    unfold Wu04.Theta
    rw [Burst8P2.Tset_zero, Finset.sum_singleton, Wu04.modulus_zero]
    simp only [Nat.cast_one, one_mul, div_one, Nat.totient_one]
    exact div_nonneg (Wu04.CN_pos N).le hlogQ.le
  | succ n =>
    by_cases hT : (Wu41.Tset N (n + 1) V Δ).Nonempty
    · exact (Wu04.Theta_positive hN hδ hU hT).le
    · have hempty : Wu41.Tset N (n + 1) V Δ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      simp [Wu04.Theta, hempty]

/-- LEAF: second step of the split of `prop1_lower_eps`. The analytic content of Wu 2004
Proposition 1 page 10, lower half, treated similarly on page 11: for every positive δ,
every k at least 1, every s in [1, 10] and every ε > 0, some threshold N₀ makes c = −ε
a lower candidate, that is Φ(N, σ, s) ≥ (a(s) − ε) Θ(N, σ) for all admissible tuples at
every even N ≥ N₀. This rests on the linear sieve lower bound of Lemma 2.2 and the
remainder estimate of display 3.13. -/
theorem leaf_lower_cand_F6307 {F f : ℝ → ℝ} (hF : IsLinearSieve F f)
    (δ : ℝ) (hδ : 0 < δ) (k : ℕ) (hk : 1 ≤ k) (s : ℝ) (hs : s ∈ Icc (1 : ℝ) 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  -- First dispose of the easy sign range. Below level `1 / 2` the normalizer is
  -- nonnegative, so a nonpositive normalized coefficient makes the candidate
  -- inequality immediate from nonnegativity of `Phi`.
  have hEasy : δ < 1 / 2 → Wu04.normalized f s - ε ≤ 0 →
      ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
    intro hδ' hcoeff
    refine ⟨0, ?_⟩
    intro N hN₀ hN hEven i V Δ hU
    have hTheta : 0 ≤ Wu04.Theta δ N i V Δ :=
      theta_nonneg_of_admissible_F6307 hδ hδ' (by omega) hU
    have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s :=
      Finset.sum_nonneg fun t _ => Nat.cast_nonneg _
    have hprod : (Wu04.normalized f s - ε) * Wu04.Theta δ N i V Δ ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hcoeff hTheta
    simpa [Wu04.LowerCandidate] using le_trans hprod hPhi
  rcases hEasy with ⟨N₀, hN₀⟩
  sorry

/-- Assembly of the split of `Burst8P2.prop1_lower_eps`, statement copied character for
character. Proved from `leaf_pos_delta_F6307` and `leaf_lower_cand_F6307`, no sorry. -/
theorem prop1_lower_eps_F6307 {F f : ℝ → ℝ} (hF : IsLinearSieve F f) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ k : ℕ, 1 ≤ k → ∀ s ∈ Icc (1 : ℝ) 10,
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, Wu04.LowerCandidate f δ k N₀ s (-ε) := by
  obtain ⟨δ₀, hδ₀⟩ := leaf_pos_delta_F6307
  refine ⟨δ₀, hδ₀, fun δ hδ _ k hk s hs ε hε =>
    leaf_lower_cand_F6307 hF δ hδ k hk s hs ε hε⟩

end LeanLab.ChenDoubleSieve.DecompF6307
