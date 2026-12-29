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
theorem thetaBlock_54_z3v8 : (997513.915074 : ℝ) ≤
    ∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ)) ≤ 997513.915075 := by
  have hCw0 := windowCount_correct 54000000 1000000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 54000000 1000000 = 55997 := by decide +kernel
  have hCfull0 : ((Ico 54000000 55000000).filter Nat.Prime).card = 55997 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (55000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 54000000 1000000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (185667682143267040867863848448959058174422252592 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 55000000 ^ (5 - 1 - j) * (55000000 - p) ^ (j + 1)) = 185667682143267040867863848448959058174422252592 :=
    theta_K_from_digits_gen 5 720720 76 14 1000000 54000000 55000000 185667682143267040867863848448959058174422252592 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 55000000 1 (Nat.log2 55000000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 55000000 1 (Nat.log2 55000000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 55000000 1 (Nat.log2 55000000) = 17822843743196744718306562 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 55000000 1 (Nat.log2 55000000) = 17822843743196745024932034 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 55000000 1 (Nat.log2 55000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (55000000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (55000000 : ℝ) ≤ (logHi 1000000000000000000000000 55000000 1 (Nat.log2 55000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 54000000 1000000 55000000 55997 185667682143267040867863848448959058174422252592
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (997513.915074143681151 : ℝ) ≤ ∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (997513.915074143681151 : ℝ) ≤
        (55997 : ℝ) * ((17822843743196744718306562 : ℝ) / (1000000000000000000000000 : ℝ))
          - (185667682143267040867863848448959058174422252592 : ℝ) / ((720720 : ℝ) * (55000000 : ℝ) ^ 5)
          - (55997 : ℝ) * ((((1000000 : ℝ) / (55000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (55000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ) ≤ (997513.915074830507829 : ℝ) := by
    have hcmp :
        (55997 : ℝ) * ((17822843743196745024932034 : ℝ) / (1000000000000000000000000 : ℝ))
          - (185667682143267040867863848448959058174422252592 : ℝ) / ((720720 : ℝ) * (55000000 : ℝ) ^ 5)
          + (55997 : ℝ) * ((((1000000 : ℝ) / (55000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (55000000 : ℝ)))) ≤ (997513.915074830507829 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  constructor
  · have hLo := (hlow0)
    have hc : (997513.915074 : ℝ) ≤ (997513.915074143681151 : ℝ) := by norm_num
    exact le_trans hc hLo
  · have hHi := (hhigh0)
    have hc : (997513.915074830507829 : ℝ) ≤ (997513.915075 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
