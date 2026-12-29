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
theorem thetaBlock_14_z3v8 : (999703.426649 : ℝ) ≤
    ∑ p ∈ (Ico 14000000 15000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 14000000 15000000).filter Nat.Prime, log (p : ℝ)) ≤ 999703.426650 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14000000) (b := 14100000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14100000) (b := 14200000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14200000) (b := 14300000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14300000) (b := 14400000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14400000) (b := 14500000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14500000) (b := 14600000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14600000) (b := 14700000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14700000) (b := 14800000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14800000) (b := 14900000) (c := 15000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 14000000 100000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 14000000 100000 = 6070 := by decide +kernel
  have hCfull0 : ((Ico 14000000 14100000).filter Nat.Prime).card = 6070 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14100000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14000000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (613390813892482328070905264871943800 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 14000000 14100000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14100000 ^ (5 - 1 - j) * (14100000 - p) ^ (j + 1)) = 613390813892482328070905264871943800 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14000000 14100000 613390813892482328070905264871943800 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 14100000 1 (Nat.log2 14100000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 14100000 1 (Nat.log2 14100000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 14100000 1 (Nat.log2 14100000) = 16461685355348396418198000 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 14100000 1 (Nat.log2 14100000) = 16461685355348396700294631 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 14100000 1 (Nat.log2 14100000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14100000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (14100000 : ℝ) ≤ (logHi 1000000000000000000000000 14100000 1 (Nat.log2 14100000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 14000000 100000 14100000 6070 613390813892482328070905264871943800
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (99900.897617488366604 : ℝ) ≤ ∑ p ∈ (Ico 14000000 14100000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99900.897617488366604 : ℝ) ≤
        (6070 : ℝ) * ((16461685355348396418198000 : ℝ) / (1000000000000000000000000 : ℝ))
          - (613390813892482328070905264871943800 : ℝ) / ((720720 : ℝ) * (14100000 : ℝ) ^ 5)
          - (6070 : ℝ) * ((((100000 : ℝ) / (14100000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14100000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 14000000 14100000).filter Nat.Prime, log (p : ℝ) ≤ (99900.897617532246052 : ℝ) := by
    have hcmp :
        (6070 : ℝ) * ((16461685355348396700294631 : ℝ) / (1000000000000000000000000 : ℝ))
          - (613390813892482328070905264871943800 : ℝ) / ((720720 : ℝ) * (14100000 : ℝ) ^ 5)
          + (6070 : ℝ) * ((((100000 : ℝ) / (14100000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14100000 : ℝ)))) ≤ (99900.897617532246052 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 14100000 100000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 14100000 100000 = 6046 := by decide +kernel
  have hCfull1 : ((Ico 14100000 14200000).filter Nat.Prime).card = 6046 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14100000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (630097529496716608083737263304101080 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 14100000 14200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14200000 ^ (5 - 1 - j) * (14200000 - p) ^ (j + 1)) = 630097529496716608083737263304101080 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14100000 14200000 630097529496716608083737263304101080 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 14200000 1 (Nat.log2 14200000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 14200000 1 (Nat.log2 14200000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 14200000 1 (Nat.log2 14200000) = 16468752522571488870727704 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 14200000 1 (Nat.log2 14200000) = 16468752522571489152825124 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 14200000 1 (Nat.log2 14200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14200000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (14200000 : ℝ) ≤ (logHi 1000000000000000000000000 14200000 1 (Nat.log2 14200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 14100000 100000 14200000 6046 630097529496716608083737263304101080
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (99548.575307441197829 : ℝ) ≤ ∑ p ∈ (Ico 14100000 14200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99548.575307441197829 : ℝ) ≤
        (6046 : ℝ) * ((16468752522571488870727704 : ℝ) / (1000000000000000000000000 : ℝ))
          - (630097529496716608083737263304101080 : ℝ) / ((720720 : ℝ) * (14200000 : ℝ) ^ 5)
          - (6046 : ℝ) * ((((100000 : ℝ) / (14200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 14100000 14200000).filter Nat.Prime, log (p : ℝ) ≤ (99548.575307483384301 : ℝ) := by
    have hcmp :
        (6046 : ℝ) * ((16468752522571489152825124 : ℝ) / (1000000000000000000000000 : ℝ))
          - (630097529496716608083737263304101080 : ℝ) / ((720720 : ℝ) * (14200000 : ℝ) ^ 5)
          + (6046 : ℝ) * ((((100000 : ℝ) / (14200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14200000 : ℝ)))) ≤ (99548.575307483384301 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 14200000 100000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 14200000 100000 = 6100 := by decide +kernel
  have hCfull2 : ((Ico 14200000 14300000).filter Nat.Prime).card = 6100 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14300000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14200000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (643752787141765854111935536349389200 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 14200000 14300000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14300000 ^ (5 - 1 - j) * (14300000 - p) ^ (j + 1)) = 643752787141765854111935536349389200 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14200000 14300000 643752787141765854111935536349389200 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 14300000 1 (Nat.log2 14300000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 14300000 1 (Nat.log2 14300000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 14300000 1 (Nat.log2 14300000) = 16475770095230135420095273 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 14300000 1 (Nat.log2 14300000) = 16475770095230135702193872 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 14300000 1 (Nat.log2 14300000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14300000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (14300000 : ℝ) ≤ (logHi 1000000000000000000000000 14300000 1 (Nat.log2 14300000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 14200000 100000 14300000 6100 643752787141765854111935536349389200
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (100480.837229209882734 : ℝ) ≤ ∑ p ∈ (Ico 14200000 14300000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (100480.837229209882734 : ℝ) ≤
        (6100 : ℝ) * ((16475770095230135420095273 : ℝ) / (1000000000000000000000000 : ℝ))
          - (643752787141765854111935536349389200 : ℝ) / ((720720 : ℝ) * (14300000 : ℝ) ^ 5)
          - (6100 : ℝ) * ((((100000 : ℝ) / (14300000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14300000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 14200000 14300000).filter Nat.Prime, log (p : ℝ) ≤ (100480.837229250976460 : ℝ) := by
    have hcmp :
        (6100 : ℝ) * ((16475770095230135702193872 : ℝ) / (1000000000000000000000000 : ℝ))
          - (643752787141765854111935536349389200 : ℝ) / ((720720 : ℝ) * (14300000 : ℝ) ^ 5)
          + (6100 : ℝ) * ((((100000 : ℝ) / (14300000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14300000 : ℝ)))) ≤ (100480.837229250976460 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 14300000 100000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 14300000 100000 = 6148 := by decide +kernel
  have hCfull3 : ((Ico 14300000 14400000).filter Nat.Prime).card = 6148 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14300000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (660231831530447096580990667203506640 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 14300000 14400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14400000 ^ (5 - 1 - j) * (14400000 - p) ^ (j + 1)) = 660231831530447096580990667203506640 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14300000 14400000 660231831530447096580990667203506640 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 14400000 1 (Nat.log2 14400000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 14400000 1 (Nat.log2 14400000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 14400000 1 (Nat.log2 14400000) = 16482738764546228760437522 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 14400000 1 (Nat.log2 14400000) = 16482738764546229042537868 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 14400000 1 (Nat.log2 14400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14400000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (14400000 : ℝ) ≤ (logHi 1000000000000000000000000 14400000 1 (Nat.log2 14400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 14300000 100000 14400000 6148 660231831530447096580990667203506640
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (101314.573003971904077 : ℝ) ≤ ∑ p ∈ (Ico 14300000 14400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (101314.573003971904077 : ℝ) ≤
        (6148 : ℝ) * ((16482738764546228760437522 : ℝ) / (1000000000000000000000000 : ℝ))
          - (660231831530447096580990667203506640 : ℝ) / ((720720 : ℝ) * (14400000 : ℝ) ^ 5)
          - (6148 : ℝ) * ((((100000 : ℝ) / (14400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 14300000 14400000).filter Nat.Prime, log (p : ℝ) ≤ (101314.573004011901010 : ℝ) := by
    have hcmp :
        (6148 : ℝ) * ((16482738764546229042537868 : ℝ) / (1000000000000000000000000 : ℝ))
          - (660231831530447096580990667203506640 : ℝ) / ((720720 : ℝ) * (14400000 : ℝ) ^ 5)
          + (6148 : ℝ) * ((((100000 : ℝ) / (14400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14400000 : ℝ)))) ≤ (101314.573004011901010 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 14400000 100000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 14400000 100000 = 6014 := by decide +kernel
  have hCfull4 : ((Ico 14400000 14500000).filter Nat.Prime).card = 6014 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14400000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (662171114555704391179189517049300120 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 14400000 14500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14500000 ^ (5 - 1 - j) * (14500000 - p) ^ (j + 1)) = 662171114555704391179189517049300120 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14400000 14500000 662171114555704391179189517049300120 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 14500000 1 (Nat.log2 14500000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 14500000 1 (Nat.log2 14500000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 14500000 1 (Nat.log2 14500000) = 16489659207390802541759578 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 14500000 1 (Nat.log2 14500000) = 16489659207390802823862492 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 14500000 1 (Nat.log2 14500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14500000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (14500000 : ℝ) ≤ (logHi 1000000000000000000000000 14500000 1 (Nat.log2 14500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 14400000 100000 14500000 6014 662171114555704391179189517049300120
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (99148.026352853825832 : ℝ) ≤ ∑ p ∈ (Ico 14400000 14500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99148.026352853825832 : ℝ) ≤
        (6014 : ℝ) * ((16489659207390802541759578 : ℝ) / (1000000000000000000000000 : ℝ))
          - (662171114555704391179189517049300120 : ℝ) / ((720720 : ℝ) * (14500000 : ℝ) ^ 5)
          - (6014 : ℝ) * ((((100000 : ℝ) / (14500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 14400000 14500000).filter Nat.Prime, log (p : ℝ) ≤ (99148.026352891618576 : ℝ) := by
    have hcmp :
        (6014 : ℝ) * ((16489659207390802823862492 : ℝ) / (1000000000000000000000000 : ℝ))
          - (662171114555704391179189517049300120 : ℝ) / ((720720 : ℝ) * (14500000 : ℝ) ^ 5)
          + (6014 : ℝ) * ((((100000 : ℝ) / (14500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14500000 : ℝ)))) ≤ (99148.026352891618576 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  have hCw5 := windowCount_correct 14500000 100000 (by decide) (by decide) (by decide)
  have hCwq5 : windowCount 14500000 100000 = 6096 := by decide +kernel
  have hCfull5 : ((Ico 14500000 14600000).filter Nat.Prime).card = 6096 := hCw5.symm.trans hCwq5
  have hdig5 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14500000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (682876252061798429233190671728929280 : ℤ) := by
    decide +kernel
  have hK5 : (∑ p ∈ (Ico 14500000 14600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14600000 ^ (5 - 1 - j) * (14600000 - p) ^ (j + 1)) = 682876252061798429233190671728929280 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14500000 14600000 682876252061798429233190671728929280 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig5
  have hreg5 : redOK 14600000 1 (Nat.log2 14600000) = true := by decide +kernel
  have hlb5 := log_bounds 1000000000000000000000000 14600000 1 (Nat.log2 14600000) hreg5
  have hLQ5 : logLo 1000000000000000000000000 14600000 1 (Nat.log2 14600000) = 16496532086678564578481164 := by decide +kernel
  have hHQ5 : logHi 1000000000000000000000000 14600000 1 (Nat.log2 14600000) = 16496532086678564860587820 := by decide +kernel
  have hloglo5 : (logLo 1000000000000000000000000 14600000 1 (Nat.log2 14600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14600000 : ℝ) := by
    have h := hlb5.1
    rw [hLQ5] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi5 : log (14600000 : ℝ) ≤ (logHi 1000000000000000000000000 14600000 1 (Nat.log2 14600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb5.2
    rw [hHQ5] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb5 := theta_window_bound_gen 5 720720 1000000000000000000000000 14500000 100000 14600000 6096 682876252061798429233190671728929280
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull5 hK5 hloglo5 hloghi5
  rw [hLQ5, hHQ5] at hb5
  have hlow5 : (100542.006817907068684 : ℝ) ≤ ∑ p ∈ (Ico 14500000 14600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (100542.006817907068684 : ℝ) ≤
        (6096 : ℝ) * ((16496532086678564578481164 : ℝ) / (1000000000000000000000000 : ℝ))
          - (682876252061798429233190671728929280 : ℝ) / ((720720 : ℝ) * (14600000 : ℝ) ^ 5)
          - (6096 : ℝ) * ((((100000 : ℝ) / (14600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb5.1
  have hhigh5 : ∑ p ∈ (Ico 14500000 14600000).filter Nat.Prime, log (p : ℝ) ≤ (100542.006817944080953 : ℝ) := by
    have hcmp :
        (6096 : ℝ) * ((16496532086678564860587820 : ℝ) / (1000000000000000000000000 : ℝ))
          - (682876252061798429233190671728929280 : ℝ) / ((720720 : ℝ) * (14600000 : ℝ) ^ 5)
          + (6096 : ℝ) * ((((100000 : ℝ) / (14600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14600000 : ℝ)))) ≤ (100542.006817944080953 : ℝ) := by
      norm_num
    exact le_trans hb5.2 hcmp

  have hCw6 := windowCount_correct 14600000 100000 (by decide) (by decide) (by decide)
  have hCwq6 : windowCount 14600000 100000 = 6015 := by decide +kernel
  have hCfull6 : ((Ico 14600000 14700000).filter Nat.Prime).card = 6015 := hCw6.symm.trans hCwq6
  have hdig6 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14700000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14600000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (685405548360727726792164908008905900 : ℤ) := by
    decide +kernel
  have hK6 : (∑ p ∈ (Ico 14600000 14700000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14700000 ^ (5 - 1 - j) * (14700000 - p) ^ (j + 1)) = 685405548360727726792164908008905900 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14600000 14700000 685405548360727726792164908008905900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig6
  have hreg6 : redOK 14700000 1 (Nat.log2 14700000) = true := by decide +kernel
  have hlb6 := log_bounds 1000000000000000000000000 14700000 1 (Nat.log2 14700000) hreg6
  have hLQ6 : logLo 1000000000000000000000000 14700000 1 (Nat.log2 14700000) = 16503358051748964441572387 := by decide +kernel
  have hHQ6 : logHi 1000000000000000000000000 14700000 1 (Nat.log2 14700000) = 16503358051748964723684456 := by decide +kernel
  have hloglo6 : (logLo 1000000000000000000000000 14700000 1 (Nat.log2 14700000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14700000 : ℝ) := by
    have h := hlb6.1
    rw [hLQ6] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi6 : log (14700000 : ℝ) ≤ (logHi 1000000000000000000000000 14700000 1 (Nat.log2 14700000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb6.2
    rw [hHQ6] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb6 := theta_window_bound_gen 5 720720 1000000000000000000000000 14600000 100000 14700000 6015 685405548360727726792164908008905900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull6 hK6 hloglo6 hloghi6
  rw [hLQ6, hHQ6] at hb6
  have hlow6 : (99247.332401600627676 : ℝ) ≤ ∑ p ∈ (Ico 14600000 14700000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99247.332401600627676 : ℝ) ≤
        (6015 : ℝ) * ((16503358051748964441572387 : ℝ) / (1000000000000000000000000 : ℝ))
          - (685405548360727726792164908008905900 : ℝ) / ((720720 : ℝ) * (14700000 : ℝ) ^ 5)
          - (6015 : ℝ) * ((((100000 : ℝ) / (14700000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14700000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb6.1
  have hhigh6 : ∑ p ∈ (Ico 14600000 14700000).filter Nat.Prime, log (p : ℝ) ≤ (99247.332401635921142 : ℝ) := by
    have hcmp :
        (6015 : ℝ) * ((16503358051748964723684456 : ℝ) / (1000000000000000000000000 : ℝ))
          - (685405548360727726792164908008905900 : ℝ) / ((720720 : ℝ) * (14700000 : ℝ) ^ 5)
          + (6015 : ℝ) * ((((100000 : ℝ) / (14700000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14700000 : ℝ)))) ≤ (99247.332401635921142 : ℝ) := by
      norm_num
    exact le_trans hb6.2 hcmp

  have hCw7 := windowCount_correct 14700000 100000 (by decide) (by decide) (by decide)
  have hCwq7 : windowCount 14700000 100000 = 6085 := by decide +kernel
  have hCfull7 : ((Ico 14700000 14800000).filter Nat.Prime).card = 6085 := hCw7.symm.trans hCwq7
  have hdig7 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14700000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (712484629642813545278744530488641700 : ℤ) := by
    decide +kernel
  have hK7 : (∑ p ∈ (Ico 14700000 14800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14800000 ^ (5 - 1 - j) * (14800000 - p) ^ (j + 1)) = 712484629642813545278744530488641700 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14700000 14800000 712484629642813545278744530488641700 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig7
  have hreg7 : redOK 14800000 1 (Nat.log2 14800000) = true := by decide +kernel
  have hlb7 := log_bounds 1000000000000000000000000 14800000 1 (Nat.log2 14800000) hreg7
  have hLQ7 : logLo 1000000000000000000000000 14800000 1 (Nat.log2 14800000) = 16510137738734343203161264 := by decide +kernel
  have hHQ7 : logHi 1000000000000000000000000 14800000 1 (Nat.log2 14800000) = 16510137738734343485281103 := by decide +kernel
  have hloglo7 : (logLo 1000000000000000000000000 14800000 1 (Nat.log2 14800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14800000 : ℝ) := by
    have h := hlb7.1
    rw [hLQ7] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi7 : log (14800000 : ℝ) ≤ (logHi 1000000000000000000000000 14800000 1 (Nat.log2 14800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb7.2
    rw [hHQ7] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb7 := theta_window_bound_gen 5 720720 1000000000000000000000000 14700000 100000 14800000 6085 712484629642813545278744530488641700
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull7 hK7 hloglo7 hloghi7
  rw [hLQ7, hHQ7] at hb7
  have hlow7 : (100443.583640933734328 : ℝ) ≤ ∑ p ∈ (Ico 14700000 14800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (100443.583640933734328 : ℝ) ≤
        (6085 : ℝ) * ((16510137738734343203161264 : ℝ) / (1000000000000000000000000 : ℝ))
          - (712484629642813545278744530488641700 : ℝ) / ((720720 : ℝ) * (14800000 : ℝ) ^ 5)
          - (6085 : ℝ) * ((((100000 : ℝ) / (14800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb7.1
  have hhigh7 : ∑ p ∈ (Ico 14700000 14800000).filter Nat.Prime, log (p : ℝ) ≤ (100443.583640968246953 : ℝ) := by
    have hcmp :
        (6085 : ℝ) * ((16510137738734343485281103 : ℝ) / (1000000000000000000000000 : ℝ))
          - (712484629642813545278744530488641700 : ℝ) / ((720720 : ℝ) * (14800000 : ℝ) ^ 5)
          + (6085 : ℝ) * ((((100000 : ℝ) / (14800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14800000 : ℝ)))) ≤ (100443.583640968246953 : ℝ) := by
      norm_num
    exact le_trans hb7.2 hcmp

  have hCw8 := windowCount_correct 14800000 100000 (by decide) (by decide) (by decide)
  have hCwq8 : windowCount 14800000 100000 = 6044 := by decide +kernel
  have hCfull8 : ((Ico 14800000 14900000).filter Nat.Prime).card = 6044 := hCw8.symm.trans hCwq8
  have hdig8 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (14900000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14800000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (724790856982152673679614446054175920 : ℤ) := by
    decide +kernel
  have hK8 : (∑ p ∈ (Ico 14800000 14900000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 14900000 ^ (5 - 1 - j) * (14900000 - p) ^ (j + 1)) = 724790856982152673679614446054175920 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14800000 14900000 724790856982152673679614446054175920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig8
  have hreg8 : redOK 14900000 1 (Nat.log2 14900000) = true := by decide +kernel
  have hlb8 := log_bounds 1000000000000000000000000 14900000 1 (Nat.log2 14900000) hreg8
  have hLQ8 : logLo 1000000000000000000000000 14900000 1 (Nat.log2 14900000) = 16516871770915687280940117 := by decide +kernel
  have hHQ8 : logHi 1000000000000000000000000 14900000 1 (Nat.log2 14900000) = 16516871770915687563071029 := by decide +kernel
  have hloglo8 : (logLo 1000000000000000000000000 14900000 1 (Nat.log2 14900000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (14900000 : ℝ) := by
    have h := hlb8.1
    rw [hLQ8] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi8 : log (14900000 : ℝ) ≤ (logHi 1000000000000000000000000 14900000 1 (Nat.log2 14900000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb8.2
    rw [hHQ8] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb8 := theta_window_bound_gen 5 720720 1000000000000000000000000 14800000 100000 14900000 6044 724790856982152673679614446054175920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull8 hK8 hloglo8 hloghi8
  rw [hLQ8, hHQ8] at hb8
  have hlow8 : (99807.569653171308640 : ℝ) ≤ ∑ p ∈ (Ico 14800000 14900000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99807.569653171308640 : ℝ) ≤
        (6044 : ℝ) * ((16516871770915687280940117 : ℝ) / (1000000000000000000000000 : ℝ))
          - (724790856982152673679614446054175920 : ℝ) / ((720720 : ℝ) * (14900000 : ℝ) ^ 5)
          - (6044 : ℝ) * ((((100000 : ℝ) / (14900000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14900000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb8.1
  have hhigh8 : ∑ p ∈ (Ico 14800000 14900000).filter Nat.Prime, log (p : ℝ) ≤ (99807.569653204452266 : ℝ) := by
    have hcmp :
        (6044 : ℝ) * ((16516871770915687563071029 : ℝ) / (1000000000000000000000000 : ℝ))
          - (724790856982152673679614446054175920 : ℝ) / ((720720 : ℝ) * (14900000 : ℝ) ^ 5)
          + (6044 : ℝ) * ((((100000 : ℝ) / (14900000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (14900000 : ℝ)))) ≤ (99807.569653204452266 : ℝ) := by
      norm_num
    exact le_trans hb8.2 hcmp

  have hCw9 := windowCount_correct 14900000 100000 (by decide) (by decide) (by decide)
  have hCwq9 : windowCount 14900000 100000 = 6009 := by decide +kernel
  have hCfull9 : ((Ico 14900000 15000000).filter Nat.Prime).card = 6009 := hCw9.symm.trans hCwq9
  have hdig9 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (15000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((100000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 14900000 100000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (731625446137646841236253804195008820 : ℤ) := by
    decide +kernel
  have hK9 : (∑ p ∈ (Ico 14900000 15000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 15000000 ^ (5 - 1 - j) * (15000000 - p) ^ (j + 1)) = 731625446137646841236253804195008820 :=
    theta_K_from_digits_gen 5 720720 64 12 100000 14900000 15000000 731625446137646841236253804195008820 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig9
  have hreg9 : redOK 15000000 1 (Nat.log2 15000000) = true := by decide +kernel
  have hlb9 := log_bounds 1000000000000000000000000 15000000 1 (Nat.log2 15000000) hreg9
  have hLQ9 : logLo 1000000000000000000000000 15000000 1 (Nat.log2 15000000) = 16523560759066483889946093 := by decide +kernel
  have hHQ9 : logHi 1000000000000000000000000 15000000 1 (Nat.log2 15000000) = 16523560759066484172092676 := by decide +kernel
  have hloglo9 : (logLo 1000000000000000000000000 15000000 1 (Nat.log2 15000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (15000000 : ℝ) := by
    have h := hlb9.1
    rw [hLQ9] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi9 : log (15000000 : ℝ) ≤ (logHi 1000000000000000000000000 15000000 1 (Nat.log2 15000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb9.2
    rw [hHQ9] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb9 := theta_window_bound_gen 5 720720 1000000000000000000000000 14900000 100000 15000000 6009 731625446137646841236253804195008820
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull9 hK9 hloglo9 hloghi9
  rw [hLQ9, hHQ9] at hb9
  have hlow9 : (99270.024624490671890 : ℝ) ≤ ∑ p ∈ (Ico 14900000 15000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (99270.024624490671890 : ℝ) ≤
        (6009 : ℝ) * ((16523560759066483889946093 : ℝ) / (1000000000000000000000000 : ℝ))
          - (731625446137646841236253804195008820 : ℝ) / ((720720 : ℝ) * (15000000 : ℝ) ^ 5)
          - (6009 : ℝ) * ((((100000 : ℝ) / (15000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (15000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb9.1
  have hhigh9 : ∑ p ∈ (Ico 14900000 15000000).filter Nat.Prime, log (p : ℝ) ≤ (99270.024624522538364 : ℝ) := by
    have hcmp :
        (6009 : ℝ) * ((16523560759066484172092676 : ℝ) / (1000000000000000000000000 : ℝ))
          - (731625446137646841236253804195008820 : ℝ) / ((720720 : ℝ) * (15000000 : ℝ) ^ 5)
          + (6009 : ℝ) * ((((100000 : ℝ) / (15000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (100000 : ℝ) / (15000000 : ℝ)))) ≤ (99270.024624522538364 : ℝ) := by
      norm_num
    exact le_trans hb9.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (add_le_add (hlow4) (add_le_add (hlow5) (add_le_add (hlow6) (add_le_add (hlow7) (add_le_add (hlow8) (hlow9))))))))))
    have hc : (999703.426649 : ℝ) ≤ ((99900.897617488366604 : ℝ) + ((99548.575307441197829 : ℝ) + ((100480.837229209882734 : ℝ) + ((101314.573003971904077 : ℝ) + ((99148.026352853825832 : ℝ) + ((100542.006817907068684 : ℝ) + ((99247.332401600627676 : ℝ) + ((100443.583640933734328 : ℝ) + ((99807.569653171308640 : ℝ) + (99270.024624490671890 : ℝ)))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (add_le_add (hhigh4) (add_le_add (hhigh5) (add_le_add (hhigh6) (add_le_add (hhigh7) (add_le_add (hhigh8) (hhigh9))))))))))
    have hc : ((99900.897617532246052 : ℝ) + ((99548.575307483384301 : ℝ) + ((100480.837229250976460 : ℝ) + ((101314.573004011901010 : ℝ) + ((99148.026352891618576 : ℝ) + ((100542.006817944080953 : ℝ) + ((99247.332401635921142 : ℝ) + ((100443.583640968246953 : ℝ) + ((99807.569653204452266 : ℝ) + (99270.024624522538364 : ℝ)))))))))) ≤ (999703.426650 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
