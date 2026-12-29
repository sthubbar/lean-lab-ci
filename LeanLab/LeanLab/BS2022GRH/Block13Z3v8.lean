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
theorem thetaBlock_13_z3v8 : (998623.49208 : ℝ) ≤
    ∑ p ∈ (Ico 13000000 14000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 13000000 14000000).filter Nat.Prime, log (p : ℝ)) ≤ 998623.492081 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13000000) (b := 13200000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13200000) (b := 13400000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13400000) (b := 13600000) (c := 14000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 13600000) (b := 13800000) (c := 14000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 13000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 13000000 200000 = 12149 := by decide +kernel
  have hCfull0 : ((Ico 13000000 13200000).filter Nat.Prime).card = 12149 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (13200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 13000000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (26634721327491945182713012746752031241286256 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 13000000 13200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 13200000 ^ (5 - 1 - j) * (13200000 - p) ^ (j + 1)) = 26634721327491945182713012746752031241286256 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 13000000 13200000 26634721327491945182713012746752031241286256 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 13200000 1 (Nat.log2 13200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 13200000 1 (Nat.log2 13200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 13200000 1 (Nat.log2 13200000) = 16395727387556598994274908 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 13200000 1 (Nat.log2 13200000) = 16395727387556599276370082 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 13200000 1 (Nat.log2 13200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (13200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (13200000 : ℝ) ≤ (logHi 1000000000000000000000000 13200000 1 (Nat.log2 13200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 13000000 200000 13200000 12149 26634721327491945182713012746752031241286256
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (199099.474832306541453 : ℝ) ≤ ∑ p ∈ (Ico 13000000 13200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199099.474832306541453 : ℝ) ≤
        (12149 : ℝ) * ((16395727387556598994274908 : ℝ) / (1000000000000000000000000 : ℝ))
          - (26634721327491945182713012746752031241286256 : ℝ) / ((720720 : ℝ) * (13200000 : ℝ) ^ 5)
          - (12149 : ℝ) * ((((200000 : ℝ) / (13200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 13000000 13200000).filter Nat.Prime, log (p : ℝ) ≤ (199099.474832356294097 : ℝ) := by
    have hcmp :
        (12149 : ℝ) * ((16395727387556599276370082 : ℝ) / (1000000000000000000000000 : ℝ))
          - (26634721327491945182713012746752031241286256 : ℝ) / ((720720 : ℝ) * (13200000 : ℝ) ^ 5)
          + (12149 : ℝ) * ((((200000 : ℝ) / (13200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13200000 : ℝ)))) ≤ (199099.474832356294097 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 13200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 13200000 200000 = 12205 := by decide +kernel
  have hCfull1 : ((Ico 13200000 13400000).filter Nat.Prime).card = 12205 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (13400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 13200000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (28442331388165304565806046522624894429737904 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 13200000 13400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 13400000 ^ (5 - 1 - j) * (13400000 - p) ^ (j + 1)) = 28442331388165304565806046522624894429737904 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 13200000 13400000 28442331388165304565806046522624894429737904 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig1
  have hreg1 : redOK 13400000 1 (Nat.log2 13400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 13400000 1 (Nat.log2 13400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 13400000 1 (Nat.log2 13400000) = 16410765264921139509070524 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 13400000 1 (Nat.log2 13400000) = 16410765264921139791165734 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 13400000 1 (Nat.log2 13400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (13400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (13400000 : ℝ) ≤ (logHi 1000000000000000000000000 13400000 1 (Nat.log2 13400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 13200000 200000 13400000 12205 28442331388165304565806046522624894429737904
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (200202.047193935286679 : ℝ) ≤ ∑ p ∈ (Ico 13200000 13400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200202.047193935286679 : ℝ) ≤
        (12205 : ℝ) * ((16410765264921139509070524 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28442331388165304565806046522624894429737904 : ℝ) / ((720720 : ℝ) * (13400000 : ℝ) ^ 5)
          - (12205 : ℝ) * ((((200000 : ℝ) / (13400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 13200000 13400000).filter Nat.Prime, log (p : ℝ) ≤ (200202.047193980946199 : ℝ) := by
    have hcmp :
        (12205 : ℝ) * ((16410765264921139791165734 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28442331388165304565806046522624894429737904 : ℝ) / ((720720 : ℝ) * (13400000 : ℝ) ^ 5)
          + (12205 : ℝ) * ((((200000 : ℝ) / (13400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13400000 : ℝ)))) ≤ (200202.047193980946199 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 13400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 13400000 200000 = 12092 := by decide +kernel
  have hCfull2 : ((Ico 13400000 13600000).filter Nat.Prime).card = 12092 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (13600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 13400000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (29887240503701013166528050254846070431304096 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 13400000 13600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 13600000 ^ (5 - 1 - j) * (13600000 - p) ^ (j + 1)) = 29887240503701013166528050254846070431304096 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 13400000 13600000 29887240503701013166528050254846070431304096 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig2
  have hreg2 : redOK 13600000 1 (Nat.log2 13600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 13600000 1 (Nat.log2 13600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 13600000 1 (Nat.log2 13600000) = 16425580350706280148484357 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 13600000 1 (Nat.log2 13600000) = 16425580350706280430579661 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 13600000 1 (Nat.log2 13600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (13600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (13600000 : ℝ) ≤ (logHi 1000000000000000000000000 13600000 1 (Nat.log2 13600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 13400000 200000 13600000 12092 29887240503701013166528050254846070431304096
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (198528.987437338725201 : ℝ) ≤ ∑ p ∈ (Ico 13400000 13600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (198528.987437338725201 : ℝ) ≤
        (12092 : ℝ) * ((16425580350706280148484357 : ℝ) / (1000000000000000000000000 : ℝ))
          - (29887240503701013166528050254846070431304096 : ℝ) / ((720720 : ℝ) * (13600000 : ℝ) ^ 5)
          - (12092 : ℝ) * ((((200000 : ℝ) / (13600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 13400000 13600000).filter Nat.Prime, log (p : ℝ) ≤ (198528.987437380105472 : ℝ) := by
    have hcmp :
        (12092 : ℝ) * ((16425580350706280430579661 : ℝ) / (1000000000000000000000000 : ℝ))
          - (29887240503701013166528050254846070431304096 : ℝ) / ((720720 : ℝ) * (13600000 : ℝ) ^ 5)
          + (12092 : ℝ) * ((((200000 : ℝ) / (13600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13600000 : ℝ)))) ≤ (198528.987437380105472 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 13600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 13600000 200000 = 12240 := by decide +kernel
  have hCfull3 : ((Ico 13600000 13800000).filter Nat.Prime).card = 12240 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (13800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 13600000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (32219523282972636142542371487507832421818848 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 13600000 13800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 13800000 ^ (5 - 1 - j) * (13800000 - p) ^ (j + 1)) = 32219523282972636142542371487507832421818848 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 13600000 13800000 32219523282972636142542371487507832421818848 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig3
  have hreg3 : redOK 13800000 1 (Nat.log2 13800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 13800000 1 (Nat.log2 13800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 13800000 1 (Nat.log2 13800000) = 16440179150127432831602120 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 13800000 1 (Nat.log2 13800000) = 16440179150127433113697660 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 13800000 1 (Nat.log2 13800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (13800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (13800000 : ℝ) ≤ (logHi 1000000000000000000000000 13800000 1 (Nat.log2 13800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 13600000 200000 13800000 12240 32219523282972636142542371487507832421818848
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (201138.471071971563257 : ℝ) ≤ ∑ p ∈ (Ico 13600000 13800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (201138.471071971563257 : ℝ) ≤
        (12240 : ℝ) * ((16440179150127432831602120 : ℝ) / (1000000000000000000000000 : ℝ))
          - (32219523282972636142542371487507832421818848 : ℝ) / ((720720 : ℝ) * (13800000 : ℝ) ^ 5)
          - (12240 : ℝ) * ((((200000 : ℝ) / (13800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 13600000 13800000).filter Nat.Prime, log (p : ℝ) ≤ (201138.471072009929113 : ℝ) := by
    have hcmp :
        (12240 : ℝ) * ((16440179150127433113697660 : ℝ) / (1000000000000000000000000 : ℝ))
          - (32219523282972636142542371487507832421818848 : ℝ) / ((720720 : ℝ) * (13800000 : ℝ) ^ 5)
          + (12240 : ℝ) * ((((200000 : ℝ) / (13800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (13800000 : ℝ)))) ≤ (201138.471072009929113 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 13800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 13800000 200000 = 12139 := by decide +kernel
  have hCfull4 : ((Ico 13800000 14000000).filter Nat.Prime).card = 12139 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 13800000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (33912160057390879355872359320855199952097232 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 13800000 14000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14000000 ^ (5 - 1 - j) * (14000000 - p) ^ (j + 1)) = 33912160057390879355872359320855199952097232 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 13800000 14000000 33912160057390879355872359320855199952097232 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig4
  have hreg4 : redOK 14000000 1 (Nat.log2 14000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 14000000 1 (Nat.log2 14000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 14000000 1 (Nat.log2 14000000) = 16454567887579532438522901 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 14000000 1 (Nat.log2 14000000) = 16454567887579532720619009 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 14000000 1 (Nat.log2 14000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (14000000 : ℝ) ≤ (logHi 1000000000000000000000000 14000000 1 (Nat.log2 14000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 13800000 200000 14000000 12139 33912160057390879355872359320855199952097232
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (199654.511544506906571 : ℝ) ≤ ∑ p ∈ (Ico 13800000 14000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199654.511544506906571 : ℝ) ≤
        (12139 : ℝ) * ((16454567887579532438522901 : ℝ) / (1000000000000000000000000 : ℝ))
          - (33912160057390879355872359320855199952097232 : ℝ) / ((720720 : ℝ) * (14000000 : ℝ) ^ 5)
          - (12139 : ℝ) * ((((200000 : ℝ) / (14000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (14000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 13800000 14000000).filter Nat.Prime, log (p : ℝ) ≤ (199654.511544541801715 : ℝ) := by
    have hcmp :
        (12139 : ℝ) * ((16454567887579532720619009 : ℝ) / (1000000000000000000000000 : ℝ))
          - (33912160057390879355872359320855199952097232 : ℝ) / ((720720 : ℝ) * (14000000 : ℝ) ^ 5)
          + (12139 : ℝ) * ((((200000 : ℝ) / (14000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (14000000 : ℝ)))) ≤ (199654.511544541801715 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (998623.49208 : ℝ) ≤ ((199099.474832306541453 : ℝ) + ((200202.047193935286679 : ℝ) + ((198528.987437338725201 : ℝ) + ((201138.471071971563257 : ℝ) + (199654.511544506906571 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((199099.474832356294097 : ℝ) + ((200202.047193980946199 : ℝ) + ((198528.987437380105472 : ℝ) + ((201138.471072009929113 : ℝ) + (199654.511544541801715 : ℝ))))) ≤ (998623.492081 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
