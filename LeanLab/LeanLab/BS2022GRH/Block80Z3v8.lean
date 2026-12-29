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
theorem thetaBlock_80_z3v8 : (1001698.698834 : ℝ) ≤
    ∑ p ∈ (Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001698.698835 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80000000) (b := 80500000) (c := 81000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 80000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 80000000 500000 = 27525 := by decide +kernel
  have hCfull0 : ((Ico 80000000 80500000).filter Nat.Prime).card = 27525 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (80500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 80000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2586557119593111557236227687120806388900 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 80000000 80500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 80500000 ^ (5 - 1 - j) * (80500000 - p) ^ (j + 1)) = 2586557119593111557236227687120806388900 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 80000000 80500000 2586557119593111557236227687120806388900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 80500000 1 (Nat.log2 80500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 80500000 1 (Nat.log2 80500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 80500000 1 (Nat.log2 80500000) = 18203767742388791473960488 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 80500000 1 (Nat.log2 80500000) = 18203767742388791792850661 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 80500000 1 (Nat.log2 80500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (80500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (80500000 : ℝ) ≤ (logHi 1000000000000000000000000 80500000 1 (Nat.log2 80500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 80000000 500000 80500000 27525 2586557119593111557236227687120806388900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500973.245320535478244 : ℝ) ≤ ∑ p ∈ (Ico 80000000 80500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500973.245320535478244 : ℝ) ≤
        (27525 : ℝ) * ((18203767742388791473960488 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2586557119593111557236227687120806388900 : ℝ) / ((720720 : ℝ) * (80500000 : ℝ) ^ 5)
          - (27525 : ℝ) * ((((500000 : ℝ) / (80500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (80500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 80000000 80500000).filter Nat.Prime, log (p : ℝ) ≤ (500973.245320637902084 : ℝ) := by
    have hcmp :
        (27525 : ℝ) * ((18203767742388791792850661 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2586557119593111557236227687120806388900 : ℝ) / ((720720 : ℝ) * (80500000 : ℝ) ^ 5)
          + (27525 : ℝ) * ((((500000 : ℝ) / (80500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (80500000 : ℝ)))) ≤ (500973.245320637902084 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 80500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 80500000 500000 = 27502 := by decide +kernel
  have hCfull1 : ((Ico 80500000 81000000).filter Nat.Prime).card = 27502 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (81000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 80500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2632703893313153186078565587361437209560 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 80500000 81000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 81000000 ^ (5 - 1 - j) * (81000000 - p) ^ (j + 1)) = 2632703893313153186078565587361437209560 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 80500000 81000000 2632703893313153186078565587361437209560 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 81000000 1 (Nat.log2 81000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 81000000 1 (Nat.log2 81000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 81000000 1 (Nat.log2 81000000) = 18209959712636712553046594 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 81000000 1 (Nat.log2 81000000) = 18209959712636712871936767 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 81000000 1 (Nat.log2 81000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (81000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (81000000 : ℝ) ≤ (logHi 1000000000000000000000000 81000000 1 (Nat.log2 81000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 80500000 500000 81000000 27502 2632703893313153186078565587361437209560
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500725.453513844992093 : ℝ) ≤ ∑ p ∈ (Ico 80500000 81000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500725.453513844992093 : ℝ) ≤
        (27502 : ℝ) * ((18209959712636712553046594 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2632703893313153186078565587361437209560 : ℝ) / ((720720 : ℝ) * (81000000 : ℝ) ^ 5)
          - (27502 : ℝ) * ((((500000 : ℝ) / (81000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (81000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 80500000 81000000).filter Nat.Prime, log (p : ℝ) ≤ (500725.453513944206955 : ℝ) := by
    have hcmp :
        (27502 : ℝ) * ((18209959712636712871936767 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2632703893313153186078565587361437209560 : ℝ) / ((720720 : ℝ) * (81000000 : ℝ) ^ 5)
          + (27502 : ℝ) * ((((500000 : ℝ) / (81000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (81000000 : ℝ)))) ≤ (500725.453513944206955 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1001698.698834 : ℝ) ≤ ((500973.245320535478244 : ℝ) + (500725.453513844992093 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500973.245320637902084 : ℝ) + (500725.453513944206955 : ℝ)) ≤ (1001698.698835 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
