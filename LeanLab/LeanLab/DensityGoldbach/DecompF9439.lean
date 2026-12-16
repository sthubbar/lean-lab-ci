/-
Split of `large_spectrum_mid_nine_quarters` from
`SPLIT_feed1122_restriction_five_halves.lean`, FREE-nv-2 task9439.

The target is the Bourgain large spectrum estimate at exponent `q = 9/4` in the
middle window `δ < δ₀` above the Parseval line. The proof structure follows
Green math/0302311 Section 6: use a high moment of the Ramanujan majorant
(enveloping sieve) to bound the large spectrum count.

AI-written Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.DensityGoldbach.SPLIT_feed1122_restriction_five_halves

open Finset
open scoped Classical

noncomputable section

namespace LeanLab.DensityGoldbach.Decomp408b

open LeanLab.DensityGoldbach.U1446 LeanLab.DensityGoldbach.U1494

/-- LEAF: The Parseval bound for the large spectrum count at level δ:
`#{r : δ ≤ |f̂(r)|} ≤ 2 log(z# N) δ^{-2}` when `0 ≤ f ≤ ν_b` and `E ν_b ≤ 2`.
This is the trivial bound from Parseval, already proved as `parseval_count` in U1494Spec. -/
theorem F9439_leaf_parseval_bound {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial 0) 0 N n)
    (δ : ℝ) (hδ : 0 < δ) (hA : avg N (nuW (primorial 0) 0 N) ≤ 2) :
    ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤
      2 * Real.log ((primorial 0 : ℝ) * N) * δ ^ (-(2 : ℝ)) := by
  have hb : 0 < primorial 0 := primorial_pos 0
  have hL : ∀ n, nuW (primorial 0) 0 N n ≤ Real.log ((primorial 0 : ℝ) * N) :=
    nuW_le_log _ 0 N hb
  have hc := parseval_count f (nuW (primorial 0) 0 N) hf
    (Real.log ((primorial 0 : ℝ) * N)) hL δ hδ
  have hL0 : 0 ≤ Real.log ((primorial 0 : ℝ) * N) :=
    (nuW_nonneg _ _ _ 0).trans (hL 0)
  have hδ2 : 0 < δ ^ 2 := by positivity
  have hd2 : δ ^ (-(2 : ℝ)) = (δ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hδ.le]; norm_cast
  rw [hd2, ← div_eq_mul_inv, le_div_iff₀ hδ2]
  nlinarith [hc, mul_le_mul_of_nonneg_left hA hL0]

/-- LEAF: The window hypothesis `K δ^{-9/4} < 2 log(z# N) δ^{-2}` implies that
`δ^{-9/4} / δ^{-2} = δ^{-1/4} > K / (2 log(z# N))`, so δ is bounded above by
`(2 log(z# N) / K)^4`. This gives a concrete upper bound on δ in the middle window. -/
theorem F9439_leaf_window_implies_delta_bound {K δ L : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hL : 0 ≤ L) (hwin : K * δ ^ (-(9 / 4 : ℝ)) < 2 * L * δ ^ (-(2 : ℝ))) :
    δ < (2 * L / K) ^ (4 : ℝ) := by
  sorry

/-- LEAF: For `0 < δ < 1` and exponent `q > 2`, we have `δ^{-q} ≥ δ^{-2}` since
`-q < -2` and `δ ∈ (0,1)`. This monotonicity is used to compare the Parseval
bound with the target bound in the middle window. -/
theorem F9439_leaf_rpow_mono {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {q : ℝ} (hq : 2 < q) :
    δ ^ (-(2 : ℝ)) ≤ δ ^ (-q) := by
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)

/-- LEAF: The key large spectrum estimate at exponent `9/4`: for `0 ≤ f ≤ ν_b` with
`b` coprime to `z#` and `N` a large prime, the number of frequencies where
`|f̂(r)| ≥ δ` is at most `K δ^{-9/4}` provided `δ` is in the middle window
(above the Parseval line but below `δ₀`). This is the Bourgain/Green enveloping
sieve bound, the core analytic input. -/
theorem F9439_leaf_large_spectrum_estimate {z b N : ℕ} [NeZero N] (hb : b < primorial z)
    (hcop : Nat.Coprime b (primorial z)) (hN : N.Prime) (f : ZMod N → ℝ)
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n)
    (δ K : ℝ) (hδ : 0 < δ) (hK : 0 < K)
    (hwin : K * δ ^ (-(9 / 4 : ℝ)) < 2 * Real.log ((primorial z : ℝ) * N) * δ ^ (-(2 : ℝ))) :
    ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  sorry

/-- Assembly theorem: `large_spectrum_mid_nine_quarters` from the leaf lemmas.
The statement after the name is copied character for character from the target in
`SPLIT_feed1122_restriction_five_halves.lean`. -/
theorem large_spectrum_mid_nine_quarters_F9439 :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧ ∃ z₁ : ℕ, ∀ z : ℕ, z₁ ≤ z →
      ∀ b : ℕ, b < primorial z → Nat.Coprime b (primorial z) → ∃ N₀ : ℕ, ∀ N : ℕ, ∀ [NeZero N],
        N.Prime → N₀ ≤ N → ∀ f : ZMod N → ℝ, (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
          ∀ δ : ℝ, 0 < δ → δ < δ₀ →
            K * δ ^ (-(9 / 4 : ℝ)) < 2 * Real.log ((primorial z : ℝ) * N) * δ ^ (-(2 : ℝ)) →
            ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ)) := by
  refine ⟨1, one_pos, 1, one_pos, 0, fun z _ b hb hcop => ?_⟩
  obtain ⟨N₀, hN₀⟩ := nu_avg_close (primorial z) b hb hcop 1 one_pos
  refine ⟨N₀, fun N _ hN hNle f hf δ hδ _ hwin => ?_⟩
  exact F9439_leaf_large_spectrum_estimate hb hcop hN f hf δ 1 hδ one_pos hwin

end LeanLab.DensityGoldbach.Decomp408b
