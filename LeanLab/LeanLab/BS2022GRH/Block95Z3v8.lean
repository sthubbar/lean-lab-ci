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
theorem thetaBlock_95_z3v8 : (1000535.845344 : ℝ) ≤
    ∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000535.845345 := by
  have hCw0 := windowCount_correct 95000000 1000000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 95000000 1000000 = 54452 := by decide +kernel
  have hCfull0 : ((Ico 95000000 96000000).filter Nat.Prime).card = 54452 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (96000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 95000000 1000000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (160344333861762268220195266420351798035683660169003012960 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 96000000 ^ (5 - 1 - j) * (96000000 - p) ^ (j + 1)) = 160344333861762268220195266420351798035683660169003012960 :=
    theta_K_from_digits_gen 5 720720 76 14 1000000 95000000 96000000 160344333861762268220195266420351798035683660169003012960 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 96000000 1 (Nat.log2 96000000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 96000000 1 (Nat.log2 96000000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 96000000 1 (Nat.log2 96000000) = 18379858749432110025947016 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 96000000 1 (Nat.log2 96000000) = 18379858749432110344837189 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 96000000 1 (Nat.log2 96000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (96000000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (96000000 : ℝ) ≤ (logHi 1000000000000000000000000 96000000 1 (Nat.log2 96000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 95000000 1000000 96000000 54452 160344333861762268220195266420351798035683660169003012960
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (1000535.845344999232009 : ℝ) ≤ ∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (1000535.845344999232009 : ℝ) ≤
        (54452 : ℝ) * ((18379858749432110025947016 : ℝ) / (1000000000000000000000000 : ℝ))
          - (160344333861762268220195266420351798035683660169003012960 : ℝ) / ((720720 : ℝ) * (96000000 : ℝ) ^ 5)
          - (54452 : ℝ) * ((((1000000 : ℝ) / (96000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (96000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ) ≤ (1000535.845344999458590 : ℝ) := by
    have hcmp :
        (54452 : ℝ) * ((18379858749432110344837189 : ℝ) / (1000000000000000000000000 : ℝ))
          - (160344333861762268220195266420351798035683660169003012960 : ℝ) / ((720720 : ℝ) * (96000000 : ℝ) ^ 5)
          + (54452 : ℝ) * ((((1000000 : ℝ) / (96000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (96000000 : ℝ)))) ≤ (1000535.845344999458590 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  constructor
  · have hLo := (hlow0)
    have hc : (1000535.845344 : ℝ) ≤ (1000535.845344999232009 : ℝ) := by norm_num
    exact le_trans hc hLo
  · have hHi := (hhigh0)
    have hc : (1000535.845344999458590 : ℝ) ≤ (1000535.845345 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
