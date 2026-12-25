/-
Audit of the two open leaves in `LeanLab/LeanLab/DensityGoldbach/DecompF9439.lean`,
without importing the false leaves.

Both open leaves are FALSE as stated:
1. `F9439_leaf_window_implies_delta_bound`: at `K = 1`, `L = 1`, `δ = 100`, all hypotheses
   hold while `100 < (2 * 1 / 1) ^ 4 = 16` fails. The window hypothesis gives a lower bound
   on `δ`, not an upper bound.
2. `F9439_leaf_large_spectrum_estimate`: `K > 0` is universally quantified while the window
   hypothesis only upper bounds `K`. At `z = 0`, `b = 0`, `N = 3`, `f = nuW (primorial 0) 0 3`,
   `δ = (1 / 3) * ∑ n, f n = Real.log 2 / 3 > 0`, and
   `K = (1 / 2) * min (δ ^ (9 / 4 : ℝ)) (2 * Real.log ((primorial 0 : ℝ) * 3) * δ ^ (1 / 4 : ℝ))`,
   all hypotheses hold while the filtered frequency set contains `0` so its cardinality is at
   least `1` and `K * δ ^ (-(9 / 4 : ℝ)) ≤ 1 / 2`.

This is a lab statement error in `DecompF9439.lean`, not a paper error.
AI-written Lean code. Binary Goldbach is OPEN.
-/
import Mathlib

open Finset
open scoped Classical

noncomputable section

namespace LeanLab.DensityGoldbach.AuditF9439_t317

/-- Counterexample showing `F9439_leaf_window_implies_delta_bound` is FALSE as stated:
at `K = 1`, `L = 1`, `δ = 100`, all hypotheses hold while `100 < 2 ^ 4 = 16` fails. -/
theorem F9439_leaf_window_implies_delta_bound_false_t317 :
    ¬ (∀ {K δ L : ℝ}, 0 < K → 0 < δ → 0 ≤ L →
      K * δ ^ (-(9 / 4 : ℝ)) < 2 * L * δ ^ (-(2 : ℝ)) →
      δ < (2 * L / K) ^ (4 : ℝ)) := by
  intro h
  have h1 : (1 : ℝ) * (100 : ℝ) ^ (-(9 / 4 : ℝ)) < 2 * 1 * (100 : ℝ) ^ (-(2 : ℝ)) := by
    have hlt : (100 : ℝ) ^ (-(9 / 4 : ℝ)) < (100 : ℝ) ^ (-(2 : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hpos : 0 < (100 : ℝ) ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hconcl := h (K := 1) (δ := 100) (L := 1) (by norm_num) (by norm_num) (by norm_num) h1
  have hpow : (2 * 1 / 1 : ℝ) ^ (4 : ℝ) = 16 := by
    rw [show (2 * 1 / 1 : ℝ) = 2 by norm_num, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  linarith

/-- Counterexample showing `F9439_leaf_large_spectrum_estimate` is FALSE as stated, using the
exact definitions of `U1446.hatE` and `U1446.nuW` from `U1446Thm12.lean`:
at `z = 0`, `b = 0`, `N = 3`, `f = nuW (primorial 0) 0 3`, `δ = (1 / 3) * ∑ n, f n`, and
`K = (1 / 2) * min (δ ^ (9 / 4)) (2 * log((primorial 0) * 3) * δ ^ (1 / 4))`,
all hypotheses hold while the spectrum count is at least `1` and `K * δ ^ (-9/4) ≤ 1/2`. -/
theorem F9439_leaf_large_spectrum_estimate_false_t317 :
    let hatE (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (r : ZMod N) : ℂ :=
      (1 / (N : ℂ)) * ∑ n : ZMod N, (f n : ℂ) * ZMod.stdAddChar (-(r * n))
    let nuW (W b N : ℕ) [NeZero N] (n : ZMod N) : ℝ :=
      if (W * n.val + b).Prime then (Nat.totient W : ℝ) / W * Real.log (W * n.val + b) else 0
    ¬ (∀ {z b N : ℕ} [NeZero N], b < primorial z →
      Nat.Coprime b (primorial z) → N.Prime → ∀ f : ZMod N → ℝ,
      (∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial z) b N n) →
      ∀ δ K : ℝ, 0 < δ → 0 < K →
      K * δ ^ (-(9 / 4 : ℝ)) < 2 * Real.log ((primorial z : ℝ) * N) * δ ^ (-(2 : ℝ)) →
      ((univ.filter (fun r => δ ≤ ‖hatE N f r‖)).card : ℝ) ≤ K * δ ^ (-(9 / 4 : ℝ))) := by
  intro hatE nuW h
  have hp0 : primorial 0 = 1 := primorial_zero
  have hb : 0 < primorial 0 := primorial_pos 0
  have hcop : Nat.Coprime 0 (primorial 0) := by
    rw [hp0]
    norm_num
  have hN : Nat.Prime 3 := Nat.prime_three
  set f : ZMod 3 → ℝ := nuW (primorial 0) 0 3
  have hnu_nonneg : ∀ n : ZMod 3, 0 ≤ f n := by
    intro n
    dsimp [f, nuW]
    split_ifs
    · exact mul_nonneg (by positivity) (by exact_mod_cast Real.log_natCast_nonneg _)
    · exact le_rfl
  have hf : ∀ n, 0 ≤ f n ∧ f n ≤ nuW (primorial 0) 0 3 n := fun n => ⟨hnu_nonneg n, le_rfl⟩
  have hf2 : f (2 : ZMod 3) = Real.log 2 := by
    dsimp [f, nuW]
    have hv : (2 : ZMod 3).val = 2 := by
      rw [show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by rfl, ZMod.val_natCast]
    rw [hp0, hv]
    simp [Nat.prime_two]
  have hf2_pos : 0 < f (2 : ZMod 3) := by
    rw [hf2]
    exact Real.log_pos (by norm_num)
  set δ : ℝ := (1 / (3 : ℝ)) * ∑ n : ZMod 3, f n
  have hδ : 0 < δ := by
    dsimp [δ]
    have hsum : f (2 : ZMod 3) ≤ ∑ n : ZMod 3, f n :=
      Finset.single_le_sum (fun n _ => hnu_nonneg n) (Finset.mem_univ (2 : ZMod 3))
    have : 0 < ∑ n : ZMod 3, f n := lt_of_lt_of_le hf2_pos hsum
    positivity
  set L : ℝ := Real.log ((primorial 0 : ℝ) * (3 : ℕ))
  have hL : 0 < L := by
    dsimp [L]
    rw [hp0]
    exact Real.log_pos (by norm_num)
  set K : ℝ := (1 / 2 : ℝ) * min (δ ^ (9 / 4 : ℝ)) (2 * L * δ ^ (1 / 4 : ℝ))
  have hδ94 : 0 < δ ^ (9 / 4 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hδ14 : 0 < δ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hδ _
  have hδm94 : 0 < δ ^ (-(9 / 4 : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hδm2 : 0 < δ ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hδ _
  have hK : 0 < K := by
    dsimp [K]
    have hmin : 0 < min (δ ^ (9 / 4 : ℝ)) (2 * L * δ ^ (1 / 4 : ℝ)) :=
      lt_min hδ94 (by positivity)
    positivity
  have hwin : K * δ ^ (-(9 / 4 : ℝ)) < 2 * L * δ ^ (-(2 : ℝ)) := by
    have hKle : K ≤ L * δ ^ (1 / 4 : ℝ) := by
      have hm := min_le_right (δ ^ (9 / 4 : ℝ)) (2 * L * δ ^ (1 / 4 : ℝ))
      calc K = (1 / 2 : ℝ) * min (δ ^ (9 / 4 : ℝ)) (2 * L * δ ^ (1 / 4 : ℝ)) := rfl
        _ ≤ (1 / 2 : ℝ) * (2 * L * δ ^ (1 / 4 : ℝ)) := by linarith
        _ = L * δ ^ (1 / 4 : ℝ) := by ring
    have hmul : K * δ ^ (-(9 / 4 : ℝ)) ≤ L * δ ^ (1 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hKle hδm94.le
    have hexp : δ ^ (1 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) = δ ^ (-(2 : ℝ)) := by
      rw [← Real.rpow_add hδ]
      norm_num
    have hLpos : 0 < L * δ ^ (-(2 : ℝ)) := mul_pos hL hδm2
    calc K * δ ^ (-(9 / 4 : ℝ))
        ≤ L * δ ^ (1 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) := hmul
      _ = L * (δ ^ (1 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ))) := by ring
      _ = L * δ ^ (-(2 : ℝ)) := by rw [hexp]
      _ < 2 * L * δ ^ (-(2 : ℝ)) := by rw [mul_assoc]; linarith
  have hKsmall : K * δ ^ (-(9 / 4 : ℝ)) ≤ 1 / 2 := by
    have hKle : K ≤ (1 / 2 : ℝ) * δ ^ (9 / 4 : ℝ) := by
      dsimp [K]
      have hm := min_le_left (δ ^ (9 / 4 : ℝ)) (2 * L * δ ^ (1 / 4 : ℝ))
      linarith
    have hmul : K * δ ^ (-(9 / 4 : ℝ)) ≤ (1 / 2 : ℝ) * δ ^ (9 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_right hKle hδm94.le
    have hexp : δ ^ (9 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) = 1 := by
      rw [← Real.rpow_add hδ]
      norm_num
    calc K * δ ^ (-(9 / 4 : ℝ))
        ≤ (1 / 2 : ℝ) * δ ^ (9 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ)) := hmul
      _ = (1 / 2 : ℝ) * (δ ^ (9 / 4 : ℝ) * δ ^ (-(9 / 4 : ℝ))) := by ring
      _ = 1 / 2 := by rw [hexp]; ring
  have hhat0 : hatE 3 f 0 = (δ : ℂ) := by
    simp [hatE, δ]
  have hmem : (0 : ZMod 3) ∈ univ.filter (fun r => δ ≤ ‖hatE 3 f r‖) := by
    simp only [mem_filter, mem_univ, true_and]
    rw [hhat0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hcard : (1 : ℝ) ≤ ((univ.filter (fun r => δ ≤ ‖hatE 3 f r‖)).card : ℝ) := by
    have h1 : 1 ≤ (univ.filter (fun r => δ ≤ ‖hatE 3 f r‖)).card :=
      Finset.one_le_card.mpr ⟨0, hmem⟩
    exact_mod_cast h1
  have hconcl := h (z := 0) (b := 0) (N := 3) hb hcop hN f hf δ K hδ hK hwin
  linarith

end LeanLab.DensityGoldbach.AuditF9439_t317
