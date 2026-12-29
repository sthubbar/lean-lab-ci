import LeanLab.BS2022GRH.SchoenfeldThetaDigitsS76

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real
open LeanLab.Verifications.Top50.Bits
open LeanLab.BS2022GRH.SchoenfeldBitCount883
open LeanLab.LiuWang2002.P2M655.DusartCert
open LeanLab.BS2022GRH.SchoenfeldThetaDigitsS76

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option Elab.async false
theorem thetaBlock_11_z3v8 : (1000536.520825 : ℝ) ≤
    ∑ p ∈ (Ico 11000000 12000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 11000000 12000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000536.520826 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11000000) (b := 11200000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11200000) (b := 11400000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11400000) (b := 11600000) (c := 12000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 11600000) (b := 11800000) (c := 12000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 11000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 11000000 200000 = 12356 := by decide +kernel
  have hCfull0 : ((Ico 11000000 11200000).filter Nat.Prime).card = 12356 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (11200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 11000000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (14079273678017690434469453715574365737995488 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 11000000 11200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 11200000 ^ (5 - 1 - j) * (11200000 - p) ^ (j + 1)) = 14079273678017690434469453715574365737995488 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 11000000 11200000 14079273678017690434469453715574365737995488 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 11200000 1 (Nat.log2 11200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 11200000 1 (Nat.log2 11200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 11200000 1 (Nat.log2 11200000) = 16231424336265322682757557 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 11200000 1 (Nat.log2 11200000) = 16231424336265322964852712 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 11200000 1 (Nat.log2 11200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (11200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (11200000 : ℝ) ≤ (logHi 1000000000000000000000000 11200000 1 (Nat.log2 11200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 11000000 200000 11200000 12356 14079273678017690434469453715574365737995488
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (200444.632195813808223 : ℝ) ≤ ∑ p ∈ (Ico 11000000 11200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200444.632195813808223 : ℝ) ≤
        (12356 : ℝ) * ((16231424336265322682757557 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14079273678017690434469453715574365737995488 : ℝ) / ((720720 : ℝ) * (11200000 : ℝ) ^ 5)
          - (12356 : ℝ) * ((((200000 : ℝ) / (11200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 11000000 11200000).filter Nat.Prime, log (p : ℝ) ≤ (200444.632195949785067 : ℝ) := by
    have hcmp :
        (12356 : ℝ) * ((16231424336265322964852712 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14079273678017690434469453715574365737995488 : ℝ) / ((720720 : ℝ) * (11200000 : ℝ) ^ 5)
          + (12356 : ℝ) * ((((200000 : ℝ) / (11200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11200000 : ℝ)))) ≤ (200444.632195949785067 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 11200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 11200000 200000 = 12258 := by decide +kernel
  have hCfull1 : ((Ico 11200000 11400000).filter Nat.Prime).card = 12258 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (11400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 11200000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (15007899823330961125444233631833559304419104 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 11200000 11400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 11400000 ^ (5 - 1 - j) * (11400000 - p) ^ (j + 1)) = 15007899823330961125444233631833559304419104 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 11200000 11400000 15007899823330961125444233631833559304419104 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig1
  have hreg1 : redOK 11400000 1 (Nat.log2 11400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 11400000 1 (Nat.log2 11400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 11400000 1 (Nat.log2 11400000) = 16249123913364723600804779 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 11400000 1 (Nat.log2 11400000) = 16249123913364723882899934 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 11400000 1 (Nat.log2 11400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (11400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (11400000 : ℝ) ≤ (logHi 1000000000000000000000000 11400000 1 (Nat.log2 11400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 11200000 200000 11400000 12258 15007899823330961125444233631833559304419104
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (199073.610290519020655 : ℝ) ≤ ∑ p ∈ (Ico 11200000 11400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199073.610290519020655 : ℝ) ≤
        (12258 : ℝ) * ((16249123913364723600804779 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15007899823330961125444233631833559304419104 : ℝ) / ((720720 : ℝ) * (11400000 : ℝ) ^ 5)
          - (12258 : ℝ) * ((((200000 : ℝ) / (11400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 11200000 11400000).filter Nat.Prime, log (p : ℝ) ≤ (199073.610290640289278 : ℝ) := by
    have hcmp :
        (12258 : ℝ) * ((16249123913364723882899934 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15007899823330961125444233631833559304419104 : ℝ) / ((720720 : ℝ) * (11400000 : ℝ) ^ 5)
          + (12258 : ℝ) * ((((200000 : ℝ) / (11400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11400000 : ℝ)))) ≤ (199073.610290640289278 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 11400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 11400000 200000 = 12324 := by decide +kernel
  have hCfull2 : ((Ico 11400000 11600000).filter Nat.Prime).card = 12324 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (11600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 11400000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (16171602975455173448963702341659673410412416 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 11400000 11600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 11600000 ^ (5 - 1 - j) * (11600000 - p) ^ (j + 1)) = 16171602975455173448963702341659673410412416 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 11400000 11600000 16171602975455173448963702341659673410412416 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig2
  have hreg2 : redOK 11600000 1 (Nat.log2 11600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 11600000 1 (Nat.log2 11600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 11600000 1 (Nat.log2 11600000) = 16266515656076592786001011 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 11600000 1 (Nat.log2 11600000) = 16266515656076593068096166 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 11600000 1 (Nat.log2 11600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (11600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (11600000 : ℝ) ≤ (logHi 1000000000000000000000000 11600000 1 (Nat.log2 11600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 11400000 200000 11600000 12324 16171602975455173448963702341659673410412416
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (200361.708128240147798 : ℝ) ≤ ∑ p ∈ (Ico 11400000 11600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200361.708128240147798 : ℝ) ≤
        (12324 : ℝ) * ((16266515656076592786001011 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16171602975455173448963702341659673410412416 : ℝ) / ((720720 : ℝ) * (11600000 : ℝ) ^ 5)
          - (12324 : ℝ) * ((((200000 : ℝ) / (11600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 11400000 11600000).filter Nat.Prime, log (p : ℝ) ≤ (200361.708128349954631 : ℝ) := by
    have hcmp :
        (12324 : ℝ) * ((16266515656076593068096166 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16171602975455173448963702341659673410412416 : ℝ) / ((720720 : ℝ) * (11600000 : ℝ) ^ 5)
          + (12324 : ℝ) * ((((200000 : ℝ) / (11600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11600000 : ℝ)))) ≤ (200361.708128349954631 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 11600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 11600000 200000 = 12318 := by decide +kernel
  have hCfull3 : ((Ico 11600000 11800000).filter Nat.Prime).card = 12318 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (11800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 11600000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (17355467077674106584185269265204738157758112 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 11600000 11800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 11800000 ^ (5 - 1 - j) * (11800000 - p) ^ (j + 1)) = 17355467077674106584185269265204738157758112 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 11600000 11800000 17355467077674106584185269265204738157758112 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig3
  have hreg3 : redOK 11800000 1 (Nat.log2 11800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 11800000 1 (Nat.log2 11800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 11800000 1 (Nat.log2 11800000) = 16283610089435892900016558 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 11800000 1 (Nat.log2 11800000) = 16283610089435893182111713 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 11800000 1 (Nat.log2 11800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (11800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (11800000 : ℝ) ≤ (logHi 1000000000000000000000000 11800000 1 (Nat.log2 11800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 11600000 200000 11800000 12318 17355467077674106584185269265204738157758112
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (200476.249971126262616 : ℝ) ≤ ∑ p ∈ (Ico 11600000 11800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200476.249971126262616 : ℝ) ≤
        (12318 : ℝ) * ((16283610089435892900016558 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17355467077674106584185269265204738157758112 : ℝ) / ((720720 : ℝ) * (11800000 : ℝ) ^ 5)
          - (12318 : ℝ) * ((((200000 : ℝ) / (11800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 11600000 11800000).filter Nat.Prime, log (p : ℝ) ≤ (200476.249971225287910 : ℝ) := by
    have hcmp :
        (12318 : ℝ) * ((16283610089435893182111713 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17355467077674106584185269265204738157758112 : ℝ) / ((720720 : ℝ) * (11800000 : ℝ) ^ 5)
          + (12318 : ℝ) * ((((200000 : ℝ) / (11800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (11800000 : ℝ)))) ≤ (200476.249971225287910 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 11800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 11800000 200000 = 12287 := by decide +kernel
  have hCfull4 : ((Ico 11800000 12000000).filter Nat.Prime).card = 12287 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (12000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 11800000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (18454975260321548643406726989317869445263344 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 11800000 12000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 12000000 ^ (5 - 1 - j) * (12000000 - p) ^ (j + 1)) = 18454975260321548643406726989317869445263344 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 11800000 12000000 18454975260321548643406726989317869445263344 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig4
  have hreg4 : redOK 12000000 1 (Nat.log2 12000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 12000000 1 (Nat.log2 12000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 12000000 1 (Nat.log2 12000000) = 16300417207752274134230973 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 12000000 1 (Nat.log2 12000000) = 16300417207752274416326128 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 12000000 1 (Nat.log2 12000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (12000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (12000000 : ℝ) ≤ (logHi 1000000000000000000000000 12000000 1 (Nat.log2 12000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 11800000 200000 12000000 12287 18454975260321548643406726989317869445263344
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (200180.320239693333212 : ℝ) ≤ ∑ p ∈ (Ico 11800000 12000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200180.320239693333212 : ℝ) ≤
        (12287 : ℝ) * ((16300417207752274134230973 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18454975260321548643406726989317869445263344 : ℝ) / ((720720 : ℝ) * (12000000 : ℝ) ^ 5)
          - (12287 : ℝ) * ((((200000 : ℝ) / (12000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (12000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 11800000 12000000).filter Nat.Prime, log (p : ℝ) ≤ (200180.320239782608900 : ℝ) := by
    have hcmp :
        (12287 : ℝ) * ((16300417207752274416326128 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18454975260321548643406726989317869445263344 : ℝ) / ((720720 : ℝ) * (12000000 : ℝ) ^ 5)
          + (12287 : ℝ) * ((((200000 : ℝ) / (12000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (12000000 : ℝ)))) ≤ (200180.320239782608900 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (1000536.520825 : ℝ) ≤ ((200444.632195813808223 : ℝ) + ((199073.610290519020655 : ℝ) + ((200361.708128240147798 : ℝ) + ((200476.249971126262616 : ℝ) + (200180.320239693333212 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((200444.632195949785067 : ℝ) + ((199073.610290640289278 : ℝ) + ((200361.708128349954631 : ℝ) + ((200476.249971225287910 : ℝ) + (200180.320239782608900 : ℝ))))) ≤ (1000536.520826 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
