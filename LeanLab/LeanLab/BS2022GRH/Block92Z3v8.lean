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
theorem thetaBlock_92_z3v8 : (998650.587642 : ℝ) ≤
    ∑ p ∈ (Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ)) ≤ 998650.587643 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92000000) (b := 92500000) (c := 93000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 92000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 92000000 500000 = 27232 := by decide +kernel
  have hCfull0 : ((Ico 92000000 92500000).filter Nat.Prime).card = 27232 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (92500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 92000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3887462980025699713477973189033273655360 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 92000000 92500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 92500000 ^ (5 - 1 - j) * (92500000 - p) ^ (j + 1)) = 3887462980025699713477973189033273655360 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 92000000 92500000 3887462980025699713477973189033273655360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 92500000 1 (Nat.log2 92500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 92500000 1 (Nat.log2 92500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 92500000 1 (Nat.log2 92500000) = 18342719202482653297017235 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 92500000 1 (Nat.log2 92500000) = 18342719202482653615907408 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 92500000 1 (Nat.log2 92500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (92500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (92500000 : ℝ) ≤ (logHi 1000000000000000000000000 92500000 1 (Nat.log2 92500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 92000000 500000 92500000 27232 3887462980025699713477973189033273655360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499435.252181580140110 : ℝ) ≤ ∑ p ∈ (Ico 92000000 92500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499435.252181580140110 : ℝ) ≤
        (27232 : ℝ) * ((18342719202482653297017235 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3887462980025699713477973189033273655360 : ℝ) / ((720720 : ℝ) * (92500000 : ℝ) ^ 5)
          - (27232 : ℝ) * ((((500000 : ℝ) / (92500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (92500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 92000000 92500000).filter Nat.Prime, log (p : ℝ) ≤ (499435.252181630688743 : ℝ) := by
    have hcmp :
        (27232 : ℝ) * ((18342719202482653615907408 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3887462980025699713477973189033273655360 : ℝ) / ((720720 : ℝ) * (92500000 : ℝ) ^ 5)
          + (27232 : ℝ) * ((((500000 : ℝ) / (92500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (92500000 : ℝ)))) ≤ (499435.252181630688743 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 92500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 92500000 500000 = 27212 := by decide +kernel
  have hCfull1 : ((Ico 92500000 93000000).filter Nat.Prime).card = 27212 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (93000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 92500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3959159020050493437547838056168885864560 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 92500000 93000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 93000000 ^ (5 - 1 - j) * (93000000 - p) ^ (j + 1)) = 3959159020050493437547838056168885864560 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 92500000 93000000 3959159020050493437547838056168885864560 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 93000000 1 (Nat.log2 93000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 93000000 1 (Nat.log2 93000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 93000000 1 (Nat.log2 93000000) = 18348110051117529724790022 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 93000000 1 (Nat.log2 93000000) = 18348110051117530043680195 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 93000000 1 (Nat.log2 93000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (93000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (93000000 : ℝ) ≤ (logHi 1000000000000000000000000 93000000 1 (Nat.log2 93000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 92500000 500000 93000000 27212 3959159020050493437547838056168885864560
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499215.335461026767293 : ℝ) ≤ ∑ p ∈ (Ico 92500000 93000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499215.335461026767293 : ℝ) ≤
        (27212 : ℝ) * ((18348110051117529724790022 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3959159020050493437547838056168885864560 : ℝ) / ((720720 : ℝ) * (93000000 : ℝ) ^ 5)
          - (27212 : ℝ) * ((((500000 : ℝ) / (93000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (93000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 92500000 93000000).filter Nat.Prime, log (p : ℝ) ≤ (499215.335461075934282 : ℝ) := by
    have hcmp :
        (27212 : ℝ) * ((18348110051117530043680195 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3959159020050493437547838056168885864560 : ℝ) / ((720720 : ℝ) * (93000000 : ℝ) ^ 5)
          + (27212 : ℝ) * ((((500000 : ℝ) / (93000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (93000000 : ℝ)))) ≤ (499215.335461075934282 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (998650.587642 : ℝ) ≤ ((499435.252181580140110 : ℝ) + (499215.335461026767293 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499435.252181630688743 : ℝ) + (499215.335461075934282 : ℝ)) ≤ (998650.587643 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
