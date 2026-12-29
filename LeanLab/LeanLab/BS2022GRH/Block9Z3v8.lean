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
theorem thetaBlock_9_z3v8 : (997553.74779 : ℝ) ≤
    ∑ p ∈ (Ico 9000000 10000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 9000000 10000000).filter Nat.Prime, log (p : ℝ)) ≤ 997553.747791 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9000000) (b := 9250000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9250000) (b := 9500000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9500000) (b := 9750000) (c := 10000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 9000000 250000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 9000000 250000 = 15568 := by decide +kernel
  have hCfull0 : ((Ico 9000000 9250000).filter Nat.Prime).card = 15568 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (9250000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 9000000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (95314395395650159991468391142753451970861978150720 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 9000000 9250000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 9250000 ^ (5 - 1 - j) * (9250000 - p) ^ (j + 1)) = 95314395395650159991468391142753451970861978150720 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 9000000 9250000 95314395395650159991468391142753451970861978150720 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 9250000 1 (Nat.log2 9250000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 9250000 1 (Nat.log2 9250000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 9250000 1 (Nat.log2 9250000) = 16040134109488607649534901 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 9250000 1 (Nat.log2 9250000) = 16040134109488607931630056 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 9250000 1 (Nat.log2 9250000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (9250000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (9250000 : ℝ) ≤ (logHi 1000000000000000000000000 9250000 1 (Nat.log2 9250000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 9000000 250000 9250000 15568 95314395395650159991468391142753451970861978150720
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (249501.681910122109474 : ℝ) ≤ ∑ p ∈ (Ico 9000000 9250000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249501.681910122109474 : ℝ) ≤
        (15568 : ℝ) * ((16040134109488607649534901 : ℝ) / (1000000000000000000000000 : ℝ))
          - (95314395395650159991468391142753451970861978150720 : ℝ) / ((720720 : ℝ) * (9250000 : ℝ) ^ 5)
          - (15568 : ℝ) * ((((250000 : ℝ) / (9250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9250000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 9000000 9250000).filter Nat.Prime, log (p : ℝ) ≤ (249501.681910170270036 : ℝ) := by
    have hcmp :
        (15568 : ℝ) * ((16040134109488607931630056 : ℝ) / (1000000000000000000000000 : ℝ))
          - (95314395395650159991468391142753451970861978150720 : ℝ) / ((720720 : ℝ) * (9250000 : ℝ) ^ 5)
          + (15568 : ℝ) * ((((250000 : ℝ) / (9250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9250000 : ℝ)))) ≤ (249501.681910170270036 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 9250000 250000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 9250000 250000 = 15521 := by decide +kernel
  have hCfull1 : ((Ico 9250000 9500000).filter Nat.Prime).card = 15521 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (9500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 9250000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (109385749164217434821246695488514203844054088301240 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 9250000 9500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 9500000 ^ (5 - 1 - j) * (9500000 - p) ^ (j + 1)) = 109385749164217434821246695488514203844054088301240 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 9250000 9500000 109385749164217434821246695488514203844054088301240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 9500000 1 (Nat.log2 9500000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 9500000 1 (Nat.log2 9500000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 9500000 1 (Nat.log2 9500000) = 16066802356570768974593063 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 9500000 1 (Nat.log2 9500000) = 16066802356570769256688218 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 9500000 1 (Nat.log2 9500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (9500000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (9500000 : ℝ) ≤ (logHi 1000000000000000000000000 9500000 1 (Nat.log2 9500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 9250000 250000 9500000 15521 109385749164217434821246695488514203844054088301240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (249166.371476622641364 : ℝ) ≤ ∑ p ∈ (Ico 9250000 9500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249166.371476622641364 : ℝ) ≤
        (15521 : ℝ) * ((16066802356570768974593063 : ℝ) / (1000000000000000000000000 : ℝ))
          - (109385749164217434821246695488514203844054088301240 : ℝ) / ((720720 : ℝ) * (9500000 : ℝ) ^ 5)
          - (15521 : ℝ) * ((((250000 : ℝ) / (9500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 9250000 9500000).filter Nat.Prime, log (p : ℝ) ≤ (249166.371476662451726 : ℝ) := by
    have hcmp :
        (15521 : ℝ) * ((16066802356570769256688218 : ℝ) / (1000000000000000000000000 : ℝ))
          - (109385749164217434821246695488514203844054088301240 : ℝ) / ((720720 : ℝ) * (9500000 : ℝ) ^ 5)
          + (15521 : ℝ) * ((((250000 : ℝ) / (9500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9500000 : ℝ)))) ≤ (249166.371476662451726 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 9500000 250000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 9500000 250000 = 15597 := by decide +kernel
  have hCfull2 : ((Ico 9500000 9750000).filter Nat.Prime).card = 15597 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (9750000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 9500000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (125027557892579931480311349888181124492146228272600 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 9500000 9750000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 9750000 ^ (5 - 1 - j) * (9750000 - p) ^ (j + 1)) = 125027557892579931480311349888181124492146228272600 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 9500000 9750000 125027557892579931480311349888181124492146228272600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 9750000 1 (Nat.log2 9750000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 9750000 1 (Nat.log2 9750000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 9750000 1 (Nat.log2 9750000) = 16092777842974029632615537 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 9750000 1 (Nat.log2 9750000) = 16092777842974029914710692 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 9750000 1 (Nat.log2 9750000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (9750000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (9750000 : ℝ) ≤ (logHi 1000000000000000000000000 9750000 1 (Nat.log2 9750000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 9500000 250000 9750000 15597 125027557892579931480311349888181124492146228272600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (250797.121071927199249 : ℝ) ≤ ∑ p ∈ (Ico 9500000 9750000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (250797.121071927199249 : ℝ) ≤
        (15597 : ℝ) * ((16092777842974029632615537 : ℝ) / (1000000000000000000000000 : ℝ))
          - (125027557892579931480311349888181124492146228272600 : ℝ) / ((720720 : ℝ) * (9750000 : ℝ) ^ 5)
          - (15597 : ℝ) * ((((250000 : ℝ) / (9750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9750000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 9500000 9750000).filter Nat.Prime, log (p : ℝ) ≤ (250797.121071960531077 : ℝ) := by
    have hcmp :
        (15597 : ℝ) * ((16092777842974029914710692 : ℝ) / (1000000000000000000000000 : ℝ))
          - (125027557892579931480311349888181124492146228272600 : ℝ) / ((720720 : ℝ) * (9750000 : ℝ) ^ 5)
          + (15597 : ℝ) * ((((250000 : ℝ) / (9750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (9750000 : ℝ)))) ≤ (250797.121071960531077 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 9750000 250000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 9750000 250000 = 15404 := by decide +kernel
  have hCfull3 : ((Ico 9750000 10000000).filter Nat.Prime).card = 15404 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (10000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 9750000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (140231986043766906241547084789516631656737747892640 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 9750000 10000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 10000000 ^ (5 - 1 - j) * (10000000 - p) ^ (j + 1)) = 140231986043766906241547084789516631656737747892640 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 9750000 10000000 140231986043766906241547084789516631656737747892640 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 10000000 1 (Nat.log2 10000000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 10000000 1 (Nat.log2 10000000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 10000000 1 (Nat.log2 10000000) = 16118095650958319508019257 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 10000000 1 (Nat.log2 10000000) = 16118095650958319790114412 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 10000000 1 (Nat.log2 10000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (10000000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (10000000 : ℝ) ≤ (logHi 1000000000000000000000000 10000000 1 (Nat.log2 10000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 9750000 250000 10000000 15404 140231986043766906241547084789516631656737747892640
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (248088.573332140376298 : ℝ) ≤ ∑ p ∈ (Ico 9750000 10000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (248088.573332140376298 : ℝ) ≤
        (15404 : ℝ) * ((16118095650958319508019257 : ℝ) / (1000000000000000000000000 : ℝ))
          - (140231986043766906241547084789516631656737747892640 : ℝ) / ((720720 : ℝ) * (10000000 : ℝ) ^ 5)
          - (15404 : ℝ) * ((((250000 : ℝ) / (10000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 9750000 10000000).filter Nat.Prime, log (p : ℝ) ≤ (248088.573332167931870 : ℝ) := by
    have hcmp :
        (15404 : ℝ) * ((16118095650958319790114412 : ℝ) / (1000000000000000000000000 : ℝ))
          - (140231986043766906241547084789516631656737747892640 : ℝ) / ((720720 : ℝ) * (10000000 : ℝ) ^ 5)
          + (15404 : ℝ) * ((((250000 : ℝ) / (10000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10000000 : ℝ)))) ≤ (248088.573332167931870 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (hlow3))))
    have hc : (997553.74779 : ℝ) ≤ ((249501.681910122109474 : ℝ) + ((249166.371476622641364 : ℝ) + ((250797.121071927199249 : ℝ) + (248088.573332140376298 : ℝ)))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (hhigh3))))
    have hc : ((249501.681910170270036 : ℝ) + ((249166.371476662451726 : ℝ) + ((250797.121071960531077 : ℝ) + (248088.573332167931870 : ℝ)))) ≤ (997553.747791 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
