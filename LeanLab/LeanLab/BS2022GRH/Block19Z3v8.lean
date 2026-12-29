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
theorem thetaBlock_19_z3v8 : (999713.779467 : ℝ) ≤
    ∑ p ∈ (Ico 19000000 20000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 19000000 20000000).filter Nat.Prime, log (p : ℝ)) ≤ 999713.779468 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19000000) (b := 19500000) (c := 20000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 19000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 19000000 500000 = 29783 := by decide +kernel
  have hCfull0 : ((Ico 19000000 19500000).filter Nat.Prime).card = 29783 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (19500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 19000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (15248625081463579633243625006729136162125443249894920 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 19000000 19500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 19500000 ^ (5 - 1 - j) * (19500000 - p) ^ (j + 1)) = 15248625081463579633243625006729136162125443249894920 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 19000000 19500000 15248625081463579633243625006729136162125443249894920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 19500000 1 (Nat.log2 19500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 19500000 1 (Nat.log2 19500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 19500000 1 (Nat.log2 19500000) = 16785925023533974929854218 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 19500000 1 (Nat.log2 19500000) = 16785925023533975224214379 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 19500000 1 (Nat.log2 19500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (19500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (19500000 : ℝ) ≤ (logHi 1000000000000000000000000 19500000 1 (Nat.log2 19500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 19000000 500000 19500000 29783 15248625081463579633243625006729136162125443249894920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499550.386031028370936 : ℝ) ≤ ∑ p ∈ (Ico 19000000 19500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499550.386031028370936 : ℝ) ≤
        (29783 : ℝ) * ((16785925023533974929854218 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15248625081463579633243625006729136162125443249894920 : ℝ) / ((720720 : ℝ) * (19500000 : ℝ) ^ 5)
          - (29783 : ℝ) * ((((500000 : ℝ) / (19500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (19500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 19000000 19500000).filter Nat.Prime, log (p : ℝ) ≤ (499550.386031092019555 : ℝ) := by
    have hcmp :
        (29783 : ℝ) * ((16785925023533975224214379 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15248625081463579633243625006729136162125443249894920 : ℝ) / ((720720 : ℝ) * (19500000 : ℝ) ^ 5)
          + (29783 : ℝ) * ((((500000 : ℝ) / (19500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (19500000 : ℝ)))) ≤ (499550.386031092019555 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 19500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 19500000 500000 = 29774 := by decide +kernel
  have hCfull1 : ((Ico 19500000 20000000).filter Nat.Prime).card = 29774 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (20000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 19500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (17276552276224632032245214003476403085176304397904400 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 19500000 20000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 20000000 ^ (5 - 1 - j) * (20000000 - p) ^ (j + 1)) = 17276552276224632032245214003476403085176304397904400 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 19500000 20000000 17276552276224632032245214003476403085176304397904400 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 20000000 1 (Nat.log2 20000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 20000000 1 (Nat.log2 20000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 20000000 1 (Nat.log2 20000000) = 16811242831518264805257938 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 20000000 1 (Nat.log2 20000000) = 16811242831518265099618099 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 20000000 1 (Nat.log2 20000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (20000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (20000000 : ℝ) ≤ (logHi 1000000000000000000000000 20000000 1 (Nat.log2 20000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 19500000 500000 20000000 29774 17276552276224632032245214003476403085176304397904400
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500163.393436621597101 : ℝ) ≤ ∑ p ∈ (Ico 19500000 20000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500163.393436621597101 : ℝ) ≤
        (29774 : ℝ) * ((16811242831518264805257938 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17276552276224632032245214003476403085176304397904400 : ℝ) / ((720720 : ℝ) * (20000000 : ℝ) ^ 5)
          - (29774 : ℝ) * ((((500000 : ℝ) / (20000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (20000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 19500000 20000000).filter Nat.Prime, log (p : ℝ) ≤ (500163.393436674858929 : ℝ) := by
    have hcmp :
        (29774 : ℝ) * ((16811242831518265099618099 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17276552276224632032245214003476403085176304397904400 : ℝ) / ((720720 : ℝ) * (20000000 : ℝ) ^ 5)
          + (29774 : ℝ) * ((((500000 : ℝ) / (20000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (20000000 : ℝ)))) ≤ (500163.393436674858929 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999713.779467 : ℝ) ≤ ((499550.386031028370936 : ℝ) + (500163.393436621597101 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499550.386031092019555 : ℝ) + (500163.393436674858929 : ℝ)) ≤ (999713.779468 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
