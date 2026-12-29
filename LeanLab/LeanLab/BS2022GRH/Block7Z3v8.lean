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
theorem thetaBlock_7_z3v8 : (999305.247756 : ℝ) ≤
    ∑ p ∈ (Ico 7000000 8000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 7000000 8000000).filter Nat.Prime, log (p : ℝ)) ≤ 999305.247757 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7000000) (b := 7250000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7250000) (b := 7500000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7500000) (b := 7750000) (c := 8000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 7000000 250000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 7000000 250000 = 15846 := by decide +kernel
  have hCfull0 : ((Ico 7000000 7250000).filter Nat.Prime).card = 15846 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (7250000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 7000000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (28973312336771637098215429719894756300676931371920 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 7000000 7250000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 7250000 ^ (5 - 1 - j) * (7250000 - p) ^ (j + 1)) = 28973312336771637098215429719894756300676931371920 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 7000000 7250000 28973312336771637098215429719894756300676931371920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 7250000 1 (Nat.log2 7250000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 7250000 1 (Nat.log2 7250000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 7250000 1 (Nat.log2 7250000) = 15796512026830857244520897 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 7250000 1 (Nat.log2 7250000) = 15796512026830857514358805 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 7250000 1 (Nat.log2 7250000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (7250000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (7250000 : ℝ) ≤ (logHi 1000000000000000000000000 7250000 1 (Nat.log2 7250000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 7000000 250000 7250000 15846 28973312336771637098215429719894756300676931371920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (250034.705707617346958 : ℝ) ≤ ∑ p ∈ (Ico 7000000 7250000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (250034.705707617346958 : ℝ) ≤
        (15846 : ℝ) * ((15796512026830857244520897 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28973312336771637098215429719894756300676931371920 : ℝ) / ((720720 : ℝ) * (7250000 : ℝ) ^ 5)
          - (15846 : ℝ) * ((((250000 : ℝ) / (7250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7250000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 7000000 7250000).filter Nat.Prime, log (p : ℝ) ≤ (250034.705707889186369 : ℝ) := by
    have hcmp :
        (15846 : ℝ) * ((15796512026830857514358805 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28973312336771637098215429719894756300676931371920 : ℝ) / ((720720 : ℝ) * (7250000 : ℝ) ^ 5)
          + (15846 : ℝ) * ((((250000 : ℝ) / (7250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7250000 : ℝ)))) ≤ (250034.705707889186369 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 7250000 250000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 7250000 250000 = 15767 := by decide +kernel
  have hCfull1 : ((Ico 7250000 7500000).filter Nat.Prime).card = 15767 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (7500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 7250000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (34141037330128765046439224191525454135815395310920 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 7250000 7500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 7500000 ^ (5 - 1 - j) * (7500000 - p) ^ (j + 1)) = 34141037330128765046439224191525454135815395310920 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 7250000 7500000 34141037330128765046439224191525454135815395310920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 7500000 1 (Nat.log2 7500000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 7500000 1 (Nat.log2 7500000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 7500000 1 (Nat.log2 7500000) = 15830413578506538592707412 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 7500000 1 (Nat.log2 7500000) = 15830413578506538862588989 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 7500000 1 (Nat.log2 7500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (7500000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (7500000 : ℝ) ≤ (logHi 1000000000000000000000000 7500000 1 (Nat.log2 7500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 7250000 250000 7500000 15767 34141037330128765046439224191525454135815395310920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (249331.971032967196003 : ℝ) ≤ ∑ p ∈ (Ico 7250000 7500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249331.971032967196003 : ℝ) ≤
        (15767 : ℝ) * ((15830413578506538592707412 : ℝ) / (1000000000000000000000000 : ℝ))
          - (34141037330128765046439224191525454135815395310920 : ℝ) / ((720720 : ℝ) * (7500000 : ℝ) ^ 5)
          - (15767 : ℝ) * ((((250000 : ℝ) / (7500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 7250000 7500000).filter Nat.Prime, log (p : ℝ) ≤ (249331.971033180286543 : ℝ) := by
    have hcmp :
        (15767 : ℝ) * ((15830413578506538862588989 : ℝ) / (1000000000000000000000000 : ℝ))
          - (34141037330128765046439224191525454135815395310920 : ℝ) / ((720720 : ℝ) * (7500000 : ℝ) ^ 5)
          + (15767 : ℝ) * ((((250000 : ℝ) / (7500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7500000 : ℝ)))) ≤ (249331.971033180286543 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 7500000 250000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 7500000 250000 = 15765 := by decide +kernel
  have hCfull2 : ((Ico 7500000 7750000).filter Nat.Prime).card = 15765 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (7750000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 7500000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (40183966046104864670870965123910801741503175620440 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 7500000 7750000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 7750000 ^ (5 - 1 - j) * (7750000 - p) ^ (j + 1)) = 40183966046104864670870965123910801741503175620440 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 7500000 7750000 40183966046104864670870965123910801741503175620440 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 7750000 1 (Nat.log2 7750000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 7750000 1 (Nat.log2 7750000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 7750000 1 (Nat.log2 7750000) = 15863203401329529462989660 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 7750000 1 (Nat.log2 7750000) = 15863203401329529733106240 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 7750000 1 (Nat.log2 7750000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (7750000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (7750000 : ℝ) ≤ (logHi 1000000000000000000000000 7750000 1 (Nat.log2 7750000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 7500000 250000 7750000 15765 40183966046104864670870965123910801741503175620440
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (249826.080160459480976 : ℝ) ≤ ∑ p ∈ (Ico 7500000 7750000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249826.080160459480976 : ℝ) ≤
        (15765 : ℝ) * ((15863203401329529462989660 : ℝ) / (1000000000000000000000000 : ℝ))
          - (40183966046104864670870965123910801741503175620440 : ℝ) / ((720720 : ℝ) * (7750000 : ℝ) ^ 5)
          - (15765 : ℝ) * ((((250000 : ℝ) / (7750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7750000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 7500000 7750000).filter Nat.Prime, log (p : ℝ) ≤ (249826.080160628659584 : ℝ) := by
    have hcmp :
        (15765 : ℝ) * ((15863203401329529733106240 : ℝ) / (1000000000000000000000000 : ℝ))
          - (40183966046104864670870965123910801741503175620440 : ℝ) / ((720720 : ℝ) * (7750000 : ℝ) ^ 5)
          + (15765 : ℝ) * ((((250000 : ℝ) / (7750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (7750000 : ℝ)))) ≤ (249826.080160628659584 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 7750000 250000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 7750000 250000 = 15751 := by decide +kernel
  have hCfull3 : ((Ico 7750000 8000000).filter Nat.Prime).card = 15751 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (8000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 7750000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (47025217215886233684754027684993924434279771464520 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 7750000 8000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 8000000 ^ (5 - 1 - j) * (8000000 - p) ^ (j + 1)) = 47025217215886233684754027684993924434279771464520 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 7750000 8000000 47025217215886233684754027684993924434279771464520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 8000000 1 (Nat.log2 8000000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 8000000 1 (Nat.log2 8000000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 8000000 1 (Nat.log2 8000000) = 15894952099644109763065330 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 8000000 1 (Nat.log2 8000000) = 15894952099644110034270039 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 8000000 1 (Nat.log2 8000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (8000000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (8000000 : ℝ) ≤ (logHi 1000000000000000000000000 8000000 1 (Nat.log2 8000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 7750000 250000 8000000 15751 47025217215886233684754027684993924434279771464520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (250112.490855080808985 : ℝ) ≤ ∑ p ∈ (Ico 7750000 8000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (250112.490855080808985 : ℝ) ≤
        (15751 : ℝ) * ((15894952099644109763065330 : ℝ) / (1000000000000000000000000 : ℝ))
          - (47025217215886233684754027684993924434279771464520 : ℝ) / ((720720 : ℝ) * (8000000 : ℝ) ^ 5)
          - (15751 : ℝ) * ((((250000 : ℝ) / (8000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (8000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 7750000 8000000).filter Nat.Prime, log (p : ℝ) ≤ (250112.490855216013828 : ℝ) := by
    have hcmp :
        (15751 : ℝ) * ((15894952099644110034270039 : ℝ) / (1000000000000000000000000 : ℝ))
          - (47025217215886233684754027684993924434279771464520 : ℝ) / ((720720 : ℝ) * (8000000 : ℝ) ^ 5)
          + (15751 : ℝ) * ((((250000 : ℝ) / (8000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (8000000 : ℝ)))) ≤ (250112.490855216013828 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (hlow3))))
    have hc : (999305.247756 : ℝ) ≤ ((250034.705707617346958 : ℝ) + ((249331.971032967196003 : ℝ) + ((249826.080160459480976 : ℝ) + (250112.490855080808985 : ℝ)))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (hhigh3))))
    have hc : ((250034.705707889186369 : ℝ) + ((249331.971033180286543 : ℝ) + ((249826.080160628659584 : ℝ) + (250112.490855216013828 : ℝ)))) ≤ (999305.247757 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
