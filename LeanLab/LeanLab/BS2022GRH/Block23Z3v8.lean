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
theorem thetaBlock_23_z3v8 : (999692.131078 : ℝ) ≤
    ∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ)) ≤ 999692.131079 := by
  have hCw0 := windowCount_correct 23000000 1000000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 23000000 1000000 = 58901 := by decide +kernel
  have hCfull0 : ((Ico 23000000 24000000).filter Nat.Prime).card = 58901 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (24000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((1000000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 23000000 1000000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (4118085132675531168678232370563237592784859048531812703656240 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 24000000 ^ (5 - 1 - j) * (24000000 - p) ^ (j + 1)) = 4118085132675531168678232370563237592784859048531812703656240 :=
    theta_K_from_digits_gen 5 720720 64 12 1000000 23000000 24000000 4118085132675531168678232370563237592784859048531812703656240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 24000000 1 (Nat.log2 24000000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 24000000 1 (Nat.log2 24000000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 24000000 1 (Nat.log2 24000000) = 16993564388312219431469654 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 24000000 1 (Nat.log2 24000000) = 16993564388312219725829815 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 24000000 1 (Nat.log2 24000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (24000000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (24000000 : ℝ) ≤ (logHi 1000000000000000000000000 24000000 1 (Nat.log2 24000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 23000000 1000000 24000000 58901 4118085132675531168678232370563237592784859048531812703656240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (999692.131078847609605 : ℝ) ≤ ∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (999692.131078847609605 : ℝ) ≤
        (58901 : ℝ) * ((16993564388312219431469654 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4118085132675531168678232370563237592784859048531812703656240 : ℝ) / ((720720 : ℝ) * (24000000 : ℝ) ^ 5)
          - (58901 : ℝ) * ((((1000000 : ℝ) / (24000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (24000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ) ≤ (999692.131078987217536 : ℝ) := by
    have hcmp :
        (58901 : ℝ) * ((16993564388312219725829815 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4118085132675531168678232370563237592784859048531812703656240 : ℝ) / ((720720 : ℝ) * (24000000 : ℝ) ^ 5)
          + (58901 : ℝ) * ((((1000000 : ℝ) / (24000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (1000000 : ℝ) / (24000000 : ℝ)))) ≤ (999692.131078987217536 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  constructor
  · have hLo := (hlow0)
    have hc : (999692.131078 : ℝ) ≤ (999692.131078847609605 : ℝ) := by norm_num
    exact le_trans hc hLo
  · have hHi := (hhigh0)
    have hc : (999692.131078987217536 : ℝ) ≤ (999692.131079 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
