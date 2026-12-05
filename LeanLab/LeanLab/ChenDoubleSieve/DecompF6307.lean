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
  -- Attempt: any N₀ works for the quantifier shape; the analytic core is the
  -- per-tuple inequality. Phi is a sum of nat casts, hence nonnegative.
  refine ⟨0, ?_⟩
  intro N hN₀ hN hEven i V Δ hU
  have hPhi : 0 ≤ Wu04.Phi δ N i V Δ s :=
    Finset.sum_nonneg fun t _ => Nat.cast_nonneg _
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
