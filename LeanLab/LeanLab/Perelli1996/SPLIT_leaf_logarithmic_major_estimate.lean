/-
Split of the logarithmic-window major-arc estimate into a pointwise
major-arc bound and a window mean-square bound for the major weights.
-/
import LeanLab.Perelli1996.SPLIT_theorem1_logarithmic_window

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- LEAF: the pointwise major-arc square bound. For positive arc parameters
`A`, `D`, `B` with `B ≤ D`, the squared error of the major-arc integral
against the singular series at every window integer is bounded by a
constant times `N ^ 2` times the sum of the two logarithmic error terms. -/
/-- Bridge from the logarithmic window to the unit power window: for large `N` the
logarithmic window exponent dominates the additive unit, so the power-window
leaves of `Decomp103` apply with `ε = 1`. -/
private theorem logwin_bridge_power_window (D : ℝ) (hD : 0 < D) (k : ℕ) (hk : 0 < k) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      N ^ (1 / (k : ℝ)) + 1 ≤ N ^ (1 / (k : ℝ)) * Real.log N ^ D := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨max 3 (Real.exp (2 ^ (1 / D))), le_max_left _ _, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by
    have h3 : (3 : ℝ) ≤ N := by
      have := le_trans (le_max_left _ _) hN
      exact_mod_cast this
    linarith
  have hE : Real.exp (2 ^ (1 / D)) ≤ N := le_trans (le_max_right _ _) hN
  have hL2 : 2 ^ (1 / D) ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos (2 ^ (1 / D))) hE
    rwa [Real.log_exp] at h
  have htwo : (2 ^ (1 / D) : ℝ) ^ D = 2 := by
    rw [Real.rpow_def_of_pos (show (0 : ℝ) < 2 by norm_num),
      Real.log_rpow (show (0 : ℝ) < 2 by norm_num)]
    have hE2 : (1 / D) * Real.log 2 * D = Real.log 2 := by field_simp
    rw [hE2, Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  have hLD : (2 : ℝ) ≤ Real.log N ^ D := by
    have h1 : (2 ^ (1 / D) : ℝ) ^ D ≤ Real.log N ^ D :=
      Real.rpow_le_rpow (by positivity) hL2 hD.le
    rwa [htwo] at h1
  have hx1 : 1 ≤ N ^ (1 / (k : ℝ)) := Real.one_le_rpow hN1 (by positivity)
  have hx0 : 0 ≤ N ^ (1 / (k : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hN1) _
  have hmul : N ^ (1 / (k : ℝ)) * 2 ≤ N ^ (1 / (k : ℝ)) * Real.log N ^ D :=
    mul_le_mul_of_nonneg_left hLD hx0
  linarith

theorem leaf_major_arc_pointwise_square_bound (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B)
    (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      ∀ n ∈ win F N H,
      ‖(∫ α in Set.Icc 0 1 ∩ majorArcs N B,
          coefficientIntegrand ⌊c * N⌋₊ (Fv F n).toNat α) -
        ((Fv F n : ℝ) * Sing (Fv F n).toNat : ℂ)‖ ^ 2 ≤
        C * N ^ 2 * (Real.log N ^ (-2 * B) * majorWeight (Fv F n).toNat N ^ 2 +
          Real.log N ^ (-A)) := by
  obtain ⟨C, N₀, hC, h3, hpow⟩ :=
    LeanLab.Perelli1996.Decomp103.leaf_major_pointwise F hF c hc A 1 hA
      (by norm_num : (0 : ℝ) < 1) hB
  obtain ⟨N₁, h3₁, hbridge⟩ :=
    logwin_bridge_power_window D hD (3 * F.natDegree) (by omega)
  refine ⟨C, max N₀ N₁, hC, le_trans h3 (le_max_left _ _), ?_⟩
  intro N H hN hH1 hH2 hcut
  exact hpow N H (le_trans (le_max_left _ _) hN)
    (le_trans (hbridge N (le_trans (le_max_right _ _) hN)) hH1) hH2 hcut

/-- LEAF: the window mean-square estimate for the major weights. There is a
nonnegative exponent `d` such that for every positive window exponent `D`
the sum of squared major weights over the window is at most a constant
times `H` times `Real.log N ^ d`. -/
theorem leaf_major_weight_window_mean_square (F : ℤ[X]) (hF : Admissible F) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ D : ℝ, 0 < D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, majorWeight (Fv F n).toNat N ^ 2 ≤
        C * H * Real.log N ^ d := by
  obtain ⟨d, hd, hmean⟩ := LeanLab.Perelli1996.Decomp103.leaf_nair_mean F hF
  refine ⟨d, hd, ?_⟩
  intro D hD
  obtain ⟨C, N₀, hC, h3, hpow⟩ := hmean 1 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N₁, h3₁, hbridge⟩ :=
    logwin_bridge_power_window D hD (3 * F.natDegree) (by omega)
  refine ⟨C, max N₀ N₁, hC, le_trans h3 (le_max_left _ _), ?_⟩
  intro N H hN hH1 hH2
  exact hpow N H (le_trans (le_max_left _ _) hN)
    (le_trans (hbridge N (le_trans (le_max_right _ _) hN)) hH1) hH2

/-- Assembly of the logarithmic-window major-arc estimate from the pointwise
major-arc square bound and the window mean-square bound. -/
theorem leaf_logarithmic_major_estimate_split (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ A D B : ℝ, 0 < A → 0 < D → 0 < B → B ≤ D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
        N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
        H ≤ N ^ (1 / (F.natDegree : ℝ)) →
        (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
        LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B ≤
          C * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := by
  obtain ⟨d, hd, hmean⟩ := leaf_major_weight_window_mean_square F hF
  refine ⟨d, hd, ?_⟩
  intro A D B hA hD hB hscale
  obtain ⟨CP, NP, hCP, hNP, hpoint⟩ :=
    leaf_major_arc_pointwise_square_bound F hF c hc A D B hA hD hB hscale
  obtain ⟨CM, NM, hCM, hNM, hmeanD⟩ := hmean D hD
  refine ⟨CP * (CM + 2), max NP NM, by positivity, hNP.trans (le_max_left _ _), ?_⟩
  intro N H hN hH hHu hcut
  have hNP' : NP ≤ N := (le_max_left NP NM).trans hN
  have hNM' : NM ≤ N := (le_max_right NP NM).trans hN
  have hN3 : 3 ≤ N := hNP.trans hNP'
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    linarith [Real.exp_one_lt_three]
  have hNa : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hlogpow : 1 ≤ Real.log N ^ D := Real.one_le_rpow hL1 hD.le
  have hHprod : 1 ≤ N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D := by
    have hprod := mul_le_mul hNa hlogpow zero_le_one (zero_le_one.trans hNa)
    simpa using hprod
  have hH1 : 1 ≤ H := hHprod.trans hH
  have hcard : ((win F N H).card : ℝ) ≤ 2 * H :=
    (card_win_le F hN0.le (by linarith)).trans (by linarith)
  have hsum := Finset.sum_le_sum (hpoint N H hNP' hH hHu hcut)
  have hm := hmeanD N H hNM' hH hHu
  unfold majorError
  calc
    _ ≤ ∑ n ∈ win F N H, CP * N ^ 2 *
        (Real.log N ^ (-2 * B) * majorWeight (Fv F n).toNat N ^ 2 + Real.log N ^ (-A)) := hsum
    _ = CP * N ^ 2 * (Real.log N ^ (-2 * B) *
        (∑ n ∈ win F N H, majorWeight (Fv F n).toNat N ^ 2) +
        ((win F N H).card : ℝ) * Real.log N ^ (-A)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    _ ≤ CP * N ^ 2 * (Real.log N ^ (-2 * B) * (CM * H * Real.log N ^ d) +
        (2 * H) * Real.log N ^ (-A)) := by gcongr
    _ = CP * CM * H * N ^ 2 * Real.log N ^ (-2 * B + d) +
        2 * CP * H * N ^ 2 * Real.log N ^ (-A) := by
      rw [show Real.log N ^ (-2 * B) * (CM * H * Real.log N ^ d) =
        CM * H * (Real.log N ^ (-2 * B) * Real.log N ^ d) by ring,
        ← Real.rpow_add hL]
      ring
    _ ≤ _ := by
      have h1 : CP * CM ≤ CP * (CM + 2) := by nlinarith
      have h2 : 2 * CP ≤ CP * (CM + 2) := by nlinarith
      rw [mul_add]
      gcongr

end LeanLab.Perelli1996.LogarithmicWindows
