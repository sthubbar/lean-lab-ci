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
theorem thetaBlock_64_z3v8 : (997434.444115 : ℝ) ≤
    ∑ p ∈ (Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 64000000 65000000).filter Nat.Prime, log (p : ℝ)) ≤ 997434.444116 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 64000000) (b := 64500000) (c := 65000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 64000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 64000000 500000 = 27812 := by decide +kernel
  have hCfull0 : ((Ico 64000000 64500000).filter Nat.Prime).card = 27812 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (64500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 64000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1347870502220740961772234785398125546960 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 64000000 64500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 64500000 ^ (5 - 1 - j) * (64500000 - p) ^ (j + 1)) = 1347870502220740961772234785398125546960 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 64000000 64500000 1347870502220740961772234785398125546960 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 64500000 1 (Nat.log2 64500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 64500000 1 (Nat.log2 64500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 64500000 1 (Nat.log2 64500000) = 17982175781766000603114904 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 64500000 1 (Nat.log2 64500000) = 17982175781766000911732631 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 64500000 1 (Nat.log2 64500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (64500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (64500000 : ℝ) ≤ (logHi 1000000000000000000000000 64500000 1 (Nat.log2 64500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 64000000 500000 64500000 27812 1347870502220740961772234785398125546960
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500012.218372554789907 : ℝ) ≤ ∑ p ∈ (Ico 64000000 64500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500012.218372554789907 : ℝ) ≤
        (27812 : ℝ) * ((17982175781766000603114904 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1347870502220740961772234785398125546960 : ℝ) / ((720720 : ℝ) * (64500000 : ℝ) ^ 5)
          - (27812 : ℝ) * ((((500000 : ℝ) / (64500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (64500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 64000000 64500000).filter Nat.Prime, log (p : ℝ) ≤ (500012.218372868649408 : ℝ) := by
    have hcmp :
        (27812 : ℝ) * ((17982175781766000911732631 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1347870502220740961772234785398125546960 : ℝ) / ((720720 : ℝ) * (64500000 : ℝ) ^ 5)
          + (27812 : ℝ) * ((((500000 : ℝ) / (64500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (64500000 : ℝ)))) ≤ (500012.218372868649408 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 64500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 64500000 500000 = 27656 := by decide +kernel
  have hCfull1 : ((Ico 64500000 65000000).filter Nat.Prime).card = 27656 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (65000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 64500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1368721315681966140959263916369722349280 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 64500000 65000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 65000000 ^ (5 - 1 - j) * (65000000 - p) ^ (j + 1)) = 1368721315681966140959263916369722349280 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 64500000 65000000 1368721315681966140959263916369722349280 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 65000000 1 (Nat.log2 65000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 65000000 1 (Nat.log2 65000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 65000000 1 (Nat.log2 65000000) = 17989897827859910907450634 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 65000000 1 (Nat.log2 65000000) = 17989897827859911216941915 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 65000000 1 (Nat.log2 65000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (65000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (65000000 : ℝ) ≤ (logHi 1000000000000000000000000 65000000 1 (Nat.log2 65000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 64500000 500000 65000000 27656 1368721315681966140959263916369722349280
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (497422.225742732018378 : ℝ) ≤ ∑ p ∈ (Ico 64500000 65000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497422.225742732018378 : ℝ) ≤
        (27656 : ℝ) * ((17989897827859910907450634 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1368721315681966140959263916369722349280 : ℝ) / ((720720 : ℝ) * (65000000 : ℝ) ^ 5)
          - (27656 : ℝ) * ((((500000 : ℝ) / (65000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (65000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 64500000 65000000).filter Nat.Prime, log (p : ℝ) ≤ (497422.225743032279166 : ℝ) := by
    have hcmp :
        (27656 : ℝ) * ((17989897827859911216941915 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1368721315681966140959263916369722349280 : ℝ) / ((720720 : ℝ) * (65000000 : ℝ) ^ 5)
          + (27656 : ℝ) * ((((500000 : ℝ) / (65000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (65000000 : ℝ)))) ≤ (497422.225743032279166 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (997434.444115 : ℝ) ≤ ((500012.218372554789907 : ℝ) + (497422.225742732018378 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500012.218372868649408 : ℝ) + (497422.225743032279166 : ℝ)) ≤ (997434.444116 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
