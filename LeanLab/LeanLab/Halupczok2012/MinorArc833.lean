import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Halupczok2012.U1495PPS
import LeanLab.Linnik1951.SPLIT_principal_arc_mass491

/-!
The von Mangoldt mass bound in Perelli Pintz 1993 page 44.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset Real
open scoped Classical

/-- Perelli Pintz 1993 page 44, the Brun Titchmarsh input to display 3.
The short window and the long prefix both have von Mangoldt mass at most
a fixed constant times the window length. -/
theorem leaf_B1_bt_proved_t833 : type_of% leaf_B1_bt := by
  obtain ⟨K, hK, hcount⟩ := LeanLab.Linnik1951.brun_titchmarsh_interval1129
  let C := 8 * K + 8
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_log_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 12)
  refine ⟨max 16 N0, ?_⟩
  intro N Y hN hY hYN
  have hN16 : 16 ≤ N := (le_max_left _ _).trans hN
  have hN0' : N0 ≤ N := (le_max_right _ _).trans hN
  have hNpos : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hY12 : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : (7 : ℝ) / 12 ≤ 7 / 12 + ε)).trans hY
  have hYhalf : N ^ (1 / 2 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)).trans hY12
  have hY4 : 4 ≤ Y := by
    have h := Real.sqrt_le_sqrt hN16
    rw [show Real.sqrt 16 = 4 by norm_num, Real.sqrt_eq_rpow] at h
    exact h.trans hYhalf
  have hY1 : 1 ≤ Y := by linarith
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by linarith)
  let S := kRange (N - Y) Y
  let a := ⌊N - Y⌋₊
  let b := ⌊N⌋₊
  let H := b - a
  have haN : a ≤ b := Nat.floor_mono (by linarith)
  have hb : a + H = b := by dsimp [H]; omega
  have ha0 : 0 ≤ N - Y := by linarith
  have haL : (a : ℝ) ≤ N - Y := Nat.floor_le ha0
  have haU : N - Y < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  have hbL : (b : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hbU : N < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcast : (a : ℝ) + H = b := by exact_mod_cast hb
  have hHlo : Y / 2 ≤ (H : ℝ) := by linarith
  have hHhi : (H : ℝ) ≤ 2 * Y := by linarith
  have hH2 : 2 ≤ H := by
    have hh : (2 : ℝ) ≤ H := by linarith
    exact_mod_cast hh
  have hHpos : (0 : ℝ) < H := by linarith
  have hlogH : L / 4 ≤ Real.log (H : ℝ) := by
    have hr : N ^ (1 / 2 : ℝ) / 2 ≤ (H : ℝ) := by linarith
    have hs := Real.log_le_log (show 0 < N ^ (1 / 2 : ℝ) / 2 by positivity) hr
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hNpos _)) two_ne_zero,
      Real.log_rpow hNpos] at hs
    have h16 := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hN16
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow] at h16
    dsimp [L]
    norm_num at h16
    linarith
  have hS : S = Ioc a b := by
    ext n
    simp only [S, kRange, mem_filter, mem_Icc, zero_le, true_and, mem_Ioc, a, b,
      show N - Y + Y = N by ring, Nat.floor_lt ha0, Nat.le_floor_iff hNpos.le]
    constructor
    · exact fun h => h.2
    · rintro ⟨hl, hr⟩
      exact ⟨Nat.cast_le.mp (hr.trans (Nat.le_ceil _)), hl, hr⟩
  have hprimes : ((S.filter Nat.Prime).card : ℝ) ≤ K * (H : ℝ) / Real.log (H : ℝ) := by
    have hs : S.filter Nat.Prime ⊆ (Icc a (a + H)).filter Nat.Prime := by
      rw [hS, hb]
      intro n hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hn).1).1.le,
        (mem_Ioc.mp (mem_filter.mp hn).1).2⟩, (mem_filter.mp hn).2⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (hcount a H hH2)
  have hprimeMass : (∑ p ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt p) ≤ 8 * K * Y := by
    calc
      _ ≤ ∑ _p ∈ S.filter Nat.Prime, L := by
        apply sum_le_sum
        intro p hp
        rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
        have hpN := (mem_filter.mp (mem_filter.mp hp).1).2.2
        exact Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.pos) (by linarith)
      _ = ((S.filter Nat.Prime).card : ℝ) * L := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (K * (H : ℝ) / Real.log (H : ℝ)) * L := mul_le_mul_of_nonneg_right hprimes hL.le
      _ ≤ 4 * K * (H : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have hh := mul_le_mul_of_nonneg_left hlogH (show 0 ≤ 4 * K * (H : ℝ) by positivity)
        linarith
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left hHhi (show 0 ≤ 4 * K by positivity)
        linarith
  have hnonprimeMass : (∑ p ∈ S.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt p) ≤ 2 * Y := by
    calc
      _ ≤ ∑ p ∈ (Ioc 0 ⌊N⌋₊).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt p := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        rw [hS]
        exact filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))
      _ = Chebyshev.psi N - Chebyshev.theta N := (Chebyshev.psi_sub_theta_eq_sum_not_prime N).symm
      _ ≤ 2 * Real.sqrt N * L := Chebyshev.psi_sub_theta_le hN1
      _ ≤ 2 * (N ^ (1 / 2 : ℝ) * N ^ (1 / 12 : ℝ)) := by
        have h := hN0 N hN0'
        rw [Real.rpow_one] at h
        rw [Real.sqrt_eq_rpow, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by norm_num)
      _ = 2 * N ^ (7 / 12 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hY12 (by norm_num)
  constructor
  · change (∑ h ∈ S, ArithmeticFunction.vonMangoldt h) ≤ _
    rw [← sum_filter_add_sum_filter_not S Nat.Prime]
    dsimp [C]
    linarith
  · have hset : kRange 0 Y = Ioc 0 ⌊Y⌋₊ := by
      ext n
      simp only [kRange, zero_add, mem_filter, mem_Icc, zero_le, true_and, mem_Ioc,
        Nat.le_floor_iff (show 0 ≤ Y by linarith)]
      constructor
      · rintro ⟨_, hn, hY'⟩
        exact ⟨by exact_mod_cast hn, hY'⟩
      · rintro ⟨hn, hY'⟩
        exact ⟨Nat.cast_le.mp (hY'.trans (Nat.le_ceil _)), by exact_mod_cast hn, hY'⟩
    rw [hset]
    change Chebyshev.psi Y ≤ C * Y
    have hLong := Chebyshev.psi_le_const_mul_self (x := Y) (by linarith)
    have hlog4 : Real.log 4 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hc : Real.log 4 + 4 ≤ C := by dsimp [C]; linarith
    exact hLong.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end LeanLab.Halupczok2012.Split398aMinor
