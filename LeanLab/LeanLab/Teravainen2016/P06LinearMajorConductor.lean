/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, display 10.10, page 40.
This extends the conductor summation in PNTPort/BV/LCAux.lean to
arbitrary nonnegative primitive-character discrepancies.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.BV.LCAux

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

open LeanLab.PNTPort.BV

/-- CONDITIONAL on a primitive-character block bound. Dyadic conductor summation changes
the large-sieve weight to the reciprocal totient needed in display 10.10. -/
theorem linear_large_conductor_of_blocks
    (F : (Σ q : ℕ, DirichletCharacter ℂ q) → ℝ) (hF : ∀ p, 0 ≤ F p)
    (Q : ℕ) {U Y W C : ℝ} (hU : 1 ≤ U) (hY : 0 ≤ Y) (hW : 0 < W) (hC : 0 ≤ C)
    (hBlock : ∀ R : ℕ, R ≤ Q →
      ∑ p ∈ primSigma R, (p.1 : ℝ) / p.1.totient * F p ≤
        C * (Y + R * Y / W + (R : ℝ) ^ 2 * Real.sqrt Y)) :
    ∑ p ∈ (primSigma Q).filter (fun p => U < p.1), F p / (p.1.totient : ℝ) ≤
      ((Nat.log 2 Q + 1 : ℕ) : ℝ) *
        (C * (Y / U + 2 * Y / W + 2 * Q * Real.sqrt Y)) := by
  let S := (primSigma Q).filter (fun p => U < p.1)
  let J := Nat.log 2 Q + 1
  let B (j : ℕ) (p : Σ q : ℕ, DirichletCharacter ℂ q) : Prop :=
    U * 2 ^ j < (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ U * 2 ^ (j + 1)
  have hmem (p : Σ q : ℕ, DirichletCharacter ℂ q) (hp : p ∈ S) :
      U < (p.1 : ℝ) ∧ 1 ≤ p.1 ∧ p.1 ≤ Q ∧ p.2.IsPrimitive := by
    simp only [S, primSigma, mem_filter, mem_sigma, mem_Icc, mem_univ, true_and] at hp
    exact ⟨hp.2, hp.1.1.1, hp.1.1.2, hp.1.2⟩
  have hcov (p : Σ q : ℕ, DirichletCharacter ℂ q) (hp : p ∈ S) : ∃ j < J, B j p :=
    dyadic_exists hU (hmem p hp).1 (hmem p hp).2.2.1
  refine (sum_le_sum_blocks S (fun p => F p / (p.1.totient : ℝ))
    (fun p _ => div_nonneg (hF p) (Nat.cast_nonneg _)) J B hcov).trans ?_
  change _ ≤ (J : ℝ) * _
  rw [show (J : ℝ) * (C * (Y / U + 2 * Y / W + 2 * Q * Real.sqrt Y)) =
      ∑ _j ∈ range J, C * (Y / U + 2 * Y / W + 2 * Q * Real.sqrt Y) by
    rw [sum_const, card_range, nsmul_eq_mul]]
  apply sum_le_sum
  intro j _
  let V : ℝ := U * 2 ^ j
  let R := min Q ⌊U * (2 : ℝ) ^ (j + 1)⌋₊
  have hUV : U ≤ V := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hVp : 0 < V := by linarith
  have hRQ : R ≤ Q := min_le_left _ _
  have hRV : (R : ℝ) ≤ 2 * V := by
    have hRf : (R : ℝ) ≤ (⌊U * (2 : ℝ) ^ (j + 1)⌋₊ : ℕ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    exact hRf.trans ((Nat.floor_le (by positivity : 0 ≤ U * (2 : ℝ) ^ (j + 1))).trans_eq
      (by dsimp [V]; rw [pow_succ]; ring))
  have hsub : S.filter (B j) ⊆ primSigma R := by
    intro p hp
    obtain ⟨hpS, hpB⟩ := mem_filter.mp hp
    obtain ⟨_, hd, hdQ, hprim⟩ := hmem p hpS
    have hfloor : p.1 ≤ ⌊U * (2 : ℝ) ^ (j + 1)⌋₊ := Nat.le_floor hpB.2
    simp only [primSigma, mem_sigma, mem_Icc, mem_filter, mem_univ, true_and]
    exact ⟨⟨hd, le_min hdQ hfloor⟩, hprim⟩
  calc
    _ ≤ ∑ p ∈ S.filter (B j), ((p.1 : ℝ) / p.1.totient * F p) / V := by
      refine sum_le_sum fun p hp => ?_
      have hVp' : V ≤ (p.1 : ℝ) := (mem_filter.mp hp).2.1.le
      have hp0 : (0 : ℝ) < p.1 := hVp.trans_le hVp'
      have hφ : (0 : ℝ) < p.1.totient := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.cast_pos.mp hp0)
      calc
        _ = ((p.1 : ℝ) / p.1.totient * F p) / p.1 := by
          field_simp [hp0.ne', hφ.ne']
        _ ≤ _ :=
          div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hF p)) hVp hVp'
    _ ≤ ∑ p ∈ primSigma R, ((p.1 : ℝ) / p.1.totient * F p) / V :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        div_nonneg (mul_nonneg (by positivity) (hF p)) hVp.le
    _ ≤ (C * (Y + R * Y / W + (R : ℝ) ^ 2 * Real.sqrt Y)) / V := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (hBlock R hRQ) hVp.le
    _ = C * ((Y + R * Y / W + (R : ℝ) ^ 2 * Real.sqrt Y) / V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_block_arith hU hUV (Nat.cast_nonneg _) hRV (by exact_mod_cast hRQ)
        hY hW (Real.sqrt_nonneg _)) hC

/-- The primitive large-conductor part of a hyperbolically truncated product sum.
The coefficient bounds allow either factor to have additional support restrictions. -/
theorem linear_hyperbolic_large_conductor :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {Y W L c U : ℝ}, 2 ≤ Y → 0 < W → 1 ≤ L →
      0 ≤ c → 1 ≤ U → ∀ (Q : ℕ) (M₁ M₂ : ℤ) (N₁ N₂ : ℕ),
      0 ≤ M₁ → 0 ≤ M₂ → (N₁ : ℝ) * N₂ ≤ Y →
      (N₁ : ℝ) * W ≤ Y → (N₂ : ℝ) * W ≤ Y →
      1 + Real.log Y + Real.log (1 + N₁ + N₂ + M₁ + M₂ : ℝ) ≤ 3 * L →
      ∀ (a b : ℤ → ℂ),
      (∑ m ∈ Ioc M₁ (M₁ + N₁), ‖a m‖ ^ 2) ≤ 2 * c * L * N₁ →
      (∑ n ∈ Ioc M₂ (M₂ + N₂), ‖b n‖ ^ 2) ≤ 2 * N₂ * L ^ 3 →
      (∑ m ∈ Ioc M₁ (M₁ + N₁), ‖a m‖) ≤ 2 * c * N₁ →
      (∑ n ∈ Ioc M₂ (M₂ + N₂), ‖b n‖) ≤ 2 * N₂ * L ^ 3 →
      ∑ p ∈ (primSigma Q).filter (fun p => U < p.1),
        ‖∑ m ∈ Ioc M₁ (M₁ + N₁), ∑ n ∈ Ioc M₂ (M₂ + N₂),
          if ((m * n : ℤ) : ℝ) ≤ Y then a m * b n * p.2 ((m * n : ℤ) : ZMod p.1) else 0‖ /
            (p.1.totient : ℝ) ≤
        ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((24 * C₀ * Real.sqrt c + 4 * C₀ * c) * L ^ 3 *
          (Y / U + 2 * Y / Real.sqrt W + 2 * Q * Real.sqrt Y)) := by
  obtain ⟨C₀, hC₀, hhyp⟩ := hyperbolic_large_sieve
  refine ⟨C₀, hC₀, ?_⟩
  intro Y W L c U hY hW hL hc hU Q M₁ M₂ N₁ N₂ hM₁ hM₂ hMN hN₁ hN₂ hlog
    a b hSa hSb hA hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let C := (24 * C₀ * Real.sqrt c + 4 * C₀ * c) * L ^ 3
  let F (p : Σ q : ℕ, DirichletCharacter ℂ q) :=
    ‖∑ m ∈ Ioc M₁ (M₁ + N₁), ∑ n ∈ Ioc M₂ (M₂ + N₂),
      if ((m * n : ℤ) : ℝ) ≤ Y then a m * b n * p.2 ((m * n : ℤ) : ZMod p.1) else 0‖
  refine linear_large_conductor_of_blocks F (fun p => norm_nonneg _) Q hU
    (by linarith) (Real.sqrt_pos.2 hW) (by positivity : 0 ≤ C) ?_
  intro R _
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [primSigma] <;> positivity
  rw [← sum_primIdx_eq R (fun p => (p.1 : ℝ) / p.1.totient * F p)]
  have h := hhyp Y hY R hR M₁ M₂ N₁ N₂ hM₁ hM₂ a b
  simp only [F]
  exact h.trans (blk_arith hC₀ hc (by linarith) hL (Nat.cast_nonneg N₁)
    (Nat.cast_nonneg N₂) (Nat.cast_nonneg R) hW (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
    (sum_nonneg fun _ _ => norm_nonneg _) hSa hSb hA hB hMN hN₁ hN₂ hlog)

end LeanLab.Teravainen2016.P06
