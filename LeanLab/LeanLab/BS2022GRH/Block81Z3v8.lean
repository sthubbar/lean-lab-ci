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
theorem thetaBlock_81_z3v8 : (1002267.875728 : ℝ) ≤
    ∑ p ∈ (Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002267.875729 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81000000) (b := 81500000) (c := 82000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 81000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 81000000 500000 = 27618 := by decide +kernel
  have hCfull0 : ((Ico 81000000 81500000).filter Nat.Prime).card = 27618 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (81500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 81000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2704795286516200562898583489698808068840 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 81000000 81500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 81500000 ^ (5 - 1 - j) * (81500000 - p) ^ (j + 1)) = 2704795286516200562898583489698808068840 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 81000000 81500000 2704795286516200562898583489698808068840 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 81500000 1 (Nat.log2 81500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 81500000 1 (Nat.log2 81500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 81500000 1 (Nat.log2 81500000) = 18216113578211090812113314 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 81500000 1 (Nat.log2 81500000) = 18216113578211091131003487 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 81500000 1 (Nat.log2 81500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (81500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (81500000 : ℝ) ≤ (logHi 1000000000000000000000000 81500000 1 (Nat.log2 81500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 81000000 500000 81500000 27618 2704795286516200562898583489698808068840
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (503007.562449976904982 : ℝ) ≤ ∑ p ∈ (Ico 81000000 81500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (503007.562449976904982 : ℝ) ≤
        (27618 : ℝ) * ((18216113578211090812113314 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2704795286516200562898583489698808068840 : ℝ) / ((720720 : ℝ) * (81500000 : ℝ) ^ 5)
          - (27618 : ℝ) * ((((500000 : ℝ) / (81500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (81500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 81000000 81500000).filter Nat.Prime, log (p : ℝ) ≤ (503007.562450073515939 : ℝ) := by
    have hcmp :
        (27618 : ℝ) * ((18216113578211091131003487 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2704795286516200562898583489698808068840 : ℝ) / ((720720 : ℝ) * (81500000 : ℝ) ^ 5)
          + (27618 : ℝ) * ((((500000 : ℝ) / (81500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (81500000 : ℝ)))) ≤ (503007.562450073515939 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 81500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 81500000 500000 = 27403 := by decide +kernel
  have hCfull1 : ((Ico 81500000 82000000).filter Nat.Prime).card = 27403 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (82000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 81500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2719247330872476313704187074906854770140 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 81500000 82000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 82000000 ^ (5 - 1 - j) * (82000000 - p) ^ (j + 1)) = 2719247330872476313704187074906854770140 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 81500000 82000000 2719247330872476313704187074906854770140 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 82000000 1 (Nat.log2 82000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 82000000 1 (Nat.log2 82000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 82000000 1 (Nat.log2 82000000) = 18222229805228526900749610 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 82000000 1 (Nat.log2 82000000) = 18222229805228527219639783 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 82000000 1 (Nat.log2 82000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (82000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (82000000 : ℝ) ≤ (logHi 1000000000000000000000000 82000000 1 (Nat.log2 82000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 81500000 500000 82000000 27403 2719247330872476313704187074906854770140
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499260.313278373301937 : ℝ) ≤ ∑ p ∈ (Ico 81500000 82000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499260.313278373301937 : ℝ) ≤
        (27403 : ℝ) * ((18222229805228526900749610 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2719247330872476313704187074906854770140 : ℝ) / ((720720 : ℝ) * (82000000 : ℝ) ^ 5)
          - (27403 : ℝ) * ((((500000 : ℝ) / (82000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (82000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 81500000 82000000).filter Nat.Prime, log (p : ℝ) ≤ (499260.313278466270460 : ℝ) := by
    have hcmp :
        (27403 : ℝ) * ((18222229805228527219639783 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2719247330872476313704187074906854770140 : ℝ) / ((720720 : ℝ) * (82000000 : ℝ) ^ 5)
          + (27403 : ℝ) * ((((500000 : ℝ) / (82000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (82000000 : ℝ)))) ≤ (499260.313278466270460 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1002267.875728 : ℝ) ≤ ((503007.562449976904982 : ℝ) + (499260.313278373301937 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((503007.562450073515939 : ℝ) + (499260.313278466270460 : ℝ)) ≤ (1002267.875729 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
