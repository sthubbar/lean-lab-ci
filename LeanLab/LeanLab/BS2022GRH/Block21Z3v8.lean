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
theorem thetaBlock_21_z3v8 : (1001494.439986 : ℝ) ≤
    ∑ p ∈ (Ico 21000000 22000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 21000000 22000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001494.439987 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 21000000) (b := 21500000) (c := 22000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 21000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 21000000 500000 = 29688 := by decide +kernel
  have hCfull0 : ((Ico 21000000 21500000).filter Nat.Prime).card = 29688 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (21500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 21000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (24737173841627002056927687019503669793706721177574080 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 21000000 21500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 21500000 ^ (5 - 1 - j) * (21500000 - p) ^ (j + 1)) = 24737173841627002056927687019503669793706721177574080 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 21000000 21500000 24737173841627002056927687019503669793706721177574080 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 21500000 1 (Nat.log2 21500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 21500000 1 (Nat.log2 21500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 21500000 1 (Nat.log2 21500000) = 16883563493097890925878327 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 21500000 1 (Nat.log2 21500000) = 16883563493097891220238488 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 21500000 1 (Nat.log2 21500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (21500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (21500000 : ℝ) ≤ (logHi 1000000000000000000000000 21500000 1 (Nat.log2 21500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 21000000 500000 21500000 29688 24737173841627002056927687019503669793706721177574080
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500891.734632358979264 : ℝ) ≤ ∑ p ∈ (Ico 21000000 21500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500891.734632358979264 : ℝ) ≤
        (29688 : ℝ) * ((16883563493097890925878327 : ℝ) / (1000000000000000000000000 : ℝ))
          - (24737173841627002056927687019503669793706721177574080 : ℝ) / ((720720 : ℝ) * (21500000 : ℝ) ^ 5)
          - (29688 : ℝ) * ((((500000 : ℝ) / (21500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (21500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 21000000 21500000).filter Nat.Prime, log (p : ℝ) ≤ (500891.734632390936680 : ℝ) := by
    have hcmp :
        (29688 : ℝ) * ((16883563493097891220238488 : ℝ) / (1000000000000000000000000 : ℝ))
          - (24737173841627002056927687019503669793706721177574080 : ℝ) / ((720720 : ℝ) * (21500000 : ℝ) ^ 5)
          + (29688 : ℝ) * ((((500000 : ℝ) / (21500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (21500000 : ℝ)))) ≤ (500891.734632390936680 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 21500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 21500000 500000 = 29630 := by decide +kernel
  have hCfull1 : ((Ico 21500000 22000000).filter Nat.Prime).card = 29630 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (22000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 21500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (27657344927038617263231952338646887922098339032336080 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 21500000 22000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 22000000 ^ (5 - 1 - j) * (22000000 - p) ^ (j + 1)) = 27657344927038617263231952338646887922098339032336080 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 21500000 22000000 27657344927038617263231952338646887922098339032336080 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 22000000 1 (Nat.log2 22000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 22000000 1 (Nat.log2 22000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 22000000 1 (Nat.log2 22000000) = 16906553011322589665301890 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 22000000 1 (Nat.log2 22000000) = 16906553011322589959662051 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 22000000 1 (Nat.log2 22000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (22000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (22000000 : ℝ) ≤ (logHi 1000000000000000000000000 22000000 1 (Nat.log2 22000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 21500000 500000 22000000 29630 27657344927038617263231952338646887922098339032336080
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500602.705353689034400 : ℝ) ≤ ∑ p ∈ (Ico 21500000 22000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500602.705353689034400 : ℝ) ≤
        (29630 : ℝ) * ((16906553011322589665301890 : ℝ) / (1000000000000000000000000 : ℝ))
          - (27657344927038617263231952338646887922098339032336080 : ℝ) / ((720720 : ℝ) * (22000000 : ℝ) ^ 5)
          - (29630 : ℝ) * ((((500000 : ℝ) / (22000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (22000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 21500000 22000000).filter Nat.Prime, log (p : ℝ) ≤ (500602.705353716174953 : ℝ) := by
    have hcmp :
        (29630 : ℝ) * ((16906553011322589959662051 : ℝ) / (1000000000000000000000000 : ℝ))
          - (27657344927038617263231952338646887922098339032336080 : ℝ) / ((720720 : ℝ) * (22000000 : ℝ) ^ 5)
          + (29630 : ℝ) * ((((500000 : ℝ) / (22000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (22000000 : ℝ)))) ≤ (500602.705353716174953 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1001494.439986 : ℝ) ≤ ((500891.734632358979264 : ℝ) + (500602.705353689034400 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500891.734632390936680 : ℝ) + (500602.705353716174953 : ℝ)) ≤ (1001494.439987 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
