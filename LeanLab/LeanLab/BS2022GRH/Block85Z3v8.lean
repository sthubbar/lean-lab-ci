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
theorem thetaBlock_85_z3v8 : (999754.421682 : ℝ) ≤
    ∑ p ∈ (Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 85000000 86000000).filter Nat.Prime, log (p : ℝ)) ≤ 999754.421683 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 85000000) (b := 85500000) (c := 86000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 85000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 85000000 500000 = 27380 := by decide +kernel
  have hCfull0 : ((Ico 85000000 85500000).filter Nat.Prime).card = 27380 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (85500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 85000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3079881373887150153185550504536817699600 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 85000000 85500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 85500000 ^ (5 - 1 - j) * (85500000 - p) ^ (j + 1)) = 3079881373887150153185550504536817699600 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 85000000 85500000 3079881373887150153185550504536817699600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 85500000 1 (Nat.log2 85500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 85500000 1 (Nat.log2 85500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 85500000 1 (Nat.log2 85500000) = 18264026933906988320847896 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 85500000 1 (Nat.log2 85500000) = 18264026933906988639738069 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 85500000 1 (Nat.log2 85500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (85500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (85500000 : ℝ) ≤ (logHi 1000000000000000000000000 85500000 1 (Nat.log2 85500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 85000000 500000 85500000 27380 3079881373887150153185550504536817699600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499989.091895205217007 : ℝ) ≤ ∑ p ∈ (Ico 85000000 85500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499989.091895205217007 : ℝ) ≤
        (27380 : ℝ) * ((18264026933906988320847896 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3079881373887150153185550504536817699600 : ℝ) / ((720720 : ℝ) * (85500000 : ℝ) ^ 5)
          - (27380 : ℝ) * ((((500000 : ℝ) / (85500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (85500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 85000000 85500000).filter Nat.Prime, log (p : ℝ) ≤ (499989.091895280571717 : ℝ) := by
    have hcmp :
        (27380 : ℝ) * ((18264026933906988639738069 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3079881373887150153185550504536817699600 : ℝ) / ((720720 : ℝ) * (85500000 : ℝ) ^ 5)
          + (27380 : ℝ) * ((((500000 : ℝ) / (85500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (85500000 : ℝ)))) ≤ (499989.091895280571717 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 85500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 85500000 500000 = 27359 := by decide +kernel
  have hCfull1 : ((Ico 85500000 86000000).filter Nat.Prime).card = 27359 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (86000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 85500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3142533945972355436829741693211578866220 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 85500000 86000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 86000000 ^ (5 - 1 - j) * (86000000 - p) ^ (j + 1)) = 3142533945972355436829741693211578866220 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 85500000 86000000 3142533945972355436829741693211578866220 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 86000000 1 (Nat.log2 86000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 86000000 1 (Nat.log2 86000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 86000000 1 (Nat.log2 86000000) = 18269857854217781520355689 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 86000000 1 (Nat.log2 86000000) = 18269857854217781839245862 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 86000000 1 (Nat.log2 86000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (86000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (86000000 : ℝ) ≤ (logHi 1000000000000000000000000 86000000 1 (Nat.log2 86000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 85500000 500000 86000000 27359 3142533945972355436829741693211578866220
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499765.329787329844589 : ℝ) ≤ ∑ p ∈ (Ico 85500000 86000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499765.329787329844589 : ℝ) ≤
        (27359 : ℝ) * ((18269857854217781520355689 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3142533945972355436829741693211578866220 : ℝ) / ((720720 : ℝ) * (86000000 : ℝ) ^ 5)
          - (27359 : ℝ) * ((((500000 : ℝ) / (86000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (86000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 85500000 86000000).filter Nat.Prime, log (p : ℝ) ≤ (499765.329787402975694 : ℝ) := by
    have hcmp :
        (27359 : ℝ) * ((18269857854217781839245862 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3142533945972355436829741693211578866220 : ℝ) / ((720720 : ℝ) * (86000000 : ℝ) ^ 5)
          + (27359 : ℝ) * ((((500000 : ℝ) / (86000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (86000000 : ℝ)))) ≤ (499765.329787402975694 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999754.421682 : ℝ) ≤ ((499989.091895205217007 : ℝ) + (499765.329787329844589 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499989.091895280571717 : ℝ) + (499765.329787402975694 : ℝ)) ≤ (999754.421683 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
