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
theorem thetaBlock_71_z3v8 : (999839.751854 : ℝ) ≤
    ∑ p ∈ (Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ)) ≤ 999839.751855 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71000000) (b := 71500000) (c := 72000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 71000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 71000000 500000 = 27710 := by decide +kernel
  have hCfull0 : ((Ico 71000000 71500000).filter Nat.Prime).card = 27710 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (71500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 71000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1826899754103020987224690942267453872600 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 71000000 71500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 71500000 ^ (5 - 1 - j) * (71500000 - p) ^ (j + 1)) = 1826899754103020987224690942267453872600 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 71000000 71500000 1826899754103020987224690942267453872600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 71500000 1 (Nat.log2 71500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 71500000 1 (Nat.log2 71500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 71500000 1 (Nat.log2 71500000) = 18085208007664235758163814 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 71500000 1 (Nat.log2 71500000) = 18085208007664236077053987 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 71500000 1 (Nat.log2 71500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (71500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (71500000 : ℝ) ≤ (logHi 1000000000000000000000000 71500000 1 (Nat.log2 71500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 71000000 500000 71500000 27710 1826899754103020987224690942267453872600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (501044.124558490840892 : ℝ) ≤ ∑ p ∈ (Ico 71000000 71500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501044.124558490840892 : ℝ) ≤
        (27710 : ℝ) * ((18085208007664235758163814 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1826899754103020987224690942267453872600 : ℝ) / ((720720 : ℝ) * (71500000 : ℝ) ^ 5)
          - (27710 : ℝ) * ((((500000 : ℝ) / (71500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (71500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 71000000 71500000).filter Nat.Prime, log (p : ℝ) ≤ (501044.124558677515214 : ℝ) := by
    have hcmp :
        (27710 : ℝ) * ((18085208007664236077053987 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1826899754103020987224690942267453872600 : ℝ) / ((720720 : ℝ) * (71500000 : ℝ) ^ 5)
          + (27710 : ℝ) * ((((500000 : ℝ) / (71500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (71500000 : ℝ)))) ≤ (501044.124558677515214 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 71500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 71500000 500000 = 27575 := by decide +kernel
  have hCfull1 : ((Ico 71500000 72000000).filter Nat.Prime).card = 27575 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (72000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 71500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1862178586013216377741619172997827117900 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 71500000 72000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 72000000 ^ (5 - 1 - j) * (72000000 - p) ^ (j + 1)) = 1862178586013216377741619172997827117900 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 71500000 72000000 1862178586013216377741619172997827117900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 72000000 1 (Nat.log2 72000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 72000000 1 (Nat.log2 72000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 72000000 1 (Nat.log2 72000000) = 18092176676980329098507801 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 72000000 1 (Nat.log2 72000000) = 18092176676980329417397974 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 72000000 1 (Nat.log2 72000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (72000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (72000000 : ℝ) ≤ (logHi 1000000000000000000000000 72000000 1 (Nat.log2 72000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 71500000 500000 72000000 27575 1862178586013216377741619172997827117900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (498795.627296061166378 : ℝ) ≤ ∑ p ∈ (Ico 71500000 72000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498795.627296061166378 : ℝ) ≤
        (27575 : ℝ) * ((18092176676980329098507801 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1862178586013216377741619172997827117900 : ℝ) / ((720720 : ℝ) * (72000000 : ℝ) ^ 5)
          - (27575 : ℝ) * ((((500000 : ℝ) / (72000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (72000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 71500000 72000000).filter Nat.Prime, log (p : ℝ) ≤ (498795.627296240561569 : ℝ) := by
    have hcmp :
        (27575 : ℝ) * ((18092176676980329417397974 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1862178586013216377741619172997827117900 : ℝ) / ((720720 : ℝ) * (72000000 : ℝ) ^ 5)
          + (27575 : ℝ) * ((((500000 : ℝ) / (72000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (72000000 : ℝ)))) ≤ (498795.627296240561569 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999839.751854 : ℝ) ≤ ((501044.124558490840892 : ℝ) + (498795.627296061166378 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((501044.124558677515214 : ℝ) + (498795.627296240561569 : ℝ)) ≤ (999839.751855 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
