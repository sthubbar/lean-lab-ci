/-
Matomäki and Shao, arXiv:1512.03213v2, Lemma B.4 on page 36.
The majorant prepares the quadratic-phase sum in Teräväinen's display 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Display71PhaseReplacement
import LeanLab.PNTPort.Vinogradov.Basic

open Finset
open LeanLab.PNTPort.Vinogradov (G G_le G_nonneg)

namespace LeanLab.Teravainen2016.P06

/-- The truncated reciprocal distance is bounded by a sum of nonnegative
Fejér kernels at the dyadic lengths up to the truncation scale. -/
theorem dyadic_fejer_majorizes_minor_kernel {Y : ℝ} (hY : 1 ≤ Y) (ξ : ℝ) :
    G Y ξ ≤ 64 * Real.pi *
      ∑ j ∈ range (Nat.log 2 ⌊Y⌋₊ + 1),
        ‖∑ n ∈ range (2 ^ j), eC ((n : ℝ) * ξ)‖ ^ 2 / ((2 ^ j : ℕ) : ℝ) := by
  let F (h : ℕ) := ‖∑ n ∈ range h, eC ((n : ℝ) * ξ)‖ ^ 2 / (h : ℝ)
  let J := Nat.log 2 ⌊Y⌋₊
  let total := ∑ j ∈ range (J + 1), F (2 ^ j)
  change G Y ξ ≤ 64 * Real.pi * total
  have hF (h : ℕ) : 0 ≤ F h := by dsimp [F]; positivity
  have hpoint (j : ℕ) (hj : j ≤ J) : F (2 ^ j) ≤ total :=
    Finset.single_le_sum (fun k _ => hF (2 ^ k)) (Finset.mem_range.mpr (by omega))
  have hF1 : F 1 = 1 := by simp [F, eC]
  have ht : 1 ≤ total := by simpa only [pow_zero, hF1] using hpoint 0 (Nat.zero_le _)
  by_cases hsmall : G Y ξ ≤ 8 * Real.pi
  · nlinarith only [hsmall, Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht)]
  let Z := G Y ξ / (4 * Real.pi)
  let k := ⌊Z⌋₊
  let j := Nat.log 2 k
  let H := 2 ^ j
  have hZ : 2 < Z := by
    apply (lt_div_iff₀ (by positivity)).mpr
    linarith only [lt_of_not_ge hsmall]
  have hk : 2 ≤ k := Nat.le_floor (le_of_lt hZ)
  have hH : 0 < H := by positivity
  have hHk : H ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hkH : k < 2 * H := by
    simpa only [Nat.succ_eq_add_one, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) k
  have hZY : Z ≤ Y := by
    have h₁ : (1 : ℝ) ≤ 4 * Real.pi := by linarith only [Real.pi_gt_three]
    exact (div_le_self (G_nonneg (zero_le_one.trans hY) _) h₁).trans (G_le Y ξ)
  have hj : j ≤ J := Nat.log_mono_right (Nat.floor_le_floor hZY)
  have hHZ : (H : ℝ) ≤ Z :=
    (show (H : ℝ) ≤ (k : ℝ) by exact_mod_cast hHk).trans (Nat.floor_le (by linarith))
  have hZ4H : Z < 4 * (H : ℝ) := by
    have hfloor : Z < (k : ℝ) + 1 := Nat.lt_floor_add_one Z
    have hkHR : (k : ℝ) < 2 * (H : ℝ) := by exact_mod_cast hkH
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hfloor, hkHR, hkR]
  have hdist : G Y ξ * distInt ξ ≤ 1 / 2 := by
    change G Y ξ * LeanLab.PNTPort.LargeSieve.dist0 ξ ≤ _
    unfold G
    split_ifs with hz
    · rw [hz, mul_zero]; norm_num
    · have hp := lt_of_le_of_ne (LeanLab.PNTPort.LargeSieve.dist0_nonneg ξ) (Ne.symm hz)
      calc
        _ ≤ (1 / (2 * LeanLab.PNTPort.LargeSieve.dist0 ξ)) *
            LeanLab.PNTPort.LargeSieve.dist0 ξ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le
        _ = _ := by field_simp
  have hclose : distInt ξ * (H : ℝ) ≤ 1 / (8 * Real.pi) := by
    calc
      _ ≤ distInt ξ * Z := mul_le_mul_of_nonneg_left hHZ (abs_nonneg _)
      _ = (G Y ξ * distInt ξ) / (4 * Real.pi) := by dsimp [Z]; ring
      _ ≤ (1 / 2) / (4 * Real.pi) := div_le_div_of_nonneg_right hdist (by positivity)
      _ = _ := by ring
  have hmass : (H : ℝ) / 2 ≤ ‖∑ n ∈ range H, eC ((n : ℝ) * ξ)‖ := by
    have h := display71_near_integer_phase_mass hclose (range H)
      (fun n hn => by
        have hn' : (n : ℝ) < H := by exact_mod_cast Finset.mem_range.mp hn
        linarith only [hn', (Nat.cast_nonneg H : (0 : ℝ) ≤ H)])
      (fun _ => 1) (fun _ _ => zero_le_one)
    simpa only [one_mul, Complex.ofReal_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using h
  have hFejer : (H : ℝ) / 4 ≤ F H := by
    have hHr : (0 : ℝ) < H := by exact_mod_cast hH
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (H : ℝ) / 2) hmass 2
    change (H : ℝ) / 4 ≤ _ / (H : ℝ)
    apply (le_div_iff₀ hHr).mpr
    nlinarith only [hs]
  have hGY : G Y ξ ≤ 16 * Real.pi * H := by
    have h := (div_lt_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hZ4H
    nlinarith only [h]
  calc
    _ ≤ 16 * Real.pi * H := hGY
    _ ≤ 64 * Real.pi * F H := by nlinarith only [mul_le_mul_of_nonneg_left hFejer Real.pi_pos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hpoint j hj) (by positivity)

end LeanLab.Teravainen2016.P06
