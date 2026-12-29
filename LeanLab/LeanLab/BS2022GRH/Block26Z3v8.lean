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
theorem thetaBlock_26_z3v8 : (1000566.757792 : ℝ) ≤
    ∑ p ∈ (Ico 26000000 27000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 26000000 27000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000566.757793 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26000000) (b := 26200000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26200000) (b := 26400000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26400000) (b := 26600000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26600000) (b := 26800000) (c := 27000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 26000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 26000000 200000 = 11675 := by decide +kernel
  have hCfull0 : ((Ico 26000000 26200000).filter Nat.Prime).card = 11675 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (26200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 26000000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (15201671705454269736010174513795446300 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 26000000 26200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 26200000 ^ (5 - 1 - j) * (26200000 - p) ^ (j + 1)) = 15201671705454269736010174513795446300 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 26000000 26200000 15201671705454269736010174513795446300 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 26200000 1 (Nat.log2 26200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 26200000 1 (Nat.log2 26200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 26200000 1 (Nat.log2 26200000) = 17081269968731324981371368 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 26200000 1 (Nat.log2 26200000) = 17081269968731325275731540 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 26200000 1 (Nat.log2 26200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (26200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (26200000 : ℝ) ≤ (logHi 1000000000000000000000000 26200000 1 (Nat.log2 26200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 26000000 200000 26200000 11675 15201671705454269736010174513795446300
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (199379.063841070550249 : ℝ) ≤ ∑ p ∈ (Ico 26000000 26200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199379.063841070550249 : ℝ) ≤
        (11675 : ℝ) * ((17081269968731324981371368 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15201671705454269736010174513795446300 : ℝ) / ((720720 : ℝ) * (26200000 : ℝ) ^ 5)
          - (11675 : ℝ) * ((((200000 : ℝ) / (26200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 26000000 26200000).filter Nat.Prime, log (p : ℝ) ≤ (199379.063841192533607 : ℝ) := by
    have hcmp :
        (11675 : ℝ) * ((17081269968731325275731540 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15201671705454269736010174513795446300 : ℝ) / ((720720 : ℝ) * (26200000 : ℝ) ^ 5)
          + (11675 : ℝ) * ((((200000 : ℝ) / (26200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26200000 : ℝ)))) ≤ (199379.063841192533607 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 26200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 26200000 200000 = 11709 := by decide +kernel
  have hCfull1 : ((Ico 26200000 26400000).filter Nat.Prime).card = 11709 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (26400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 26200000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (15541779035684183702008740669680182020 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 26200000 26400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 26400000 ^ (5 - 1 - j) * (26400000 - p) ^ (j + 1)) = 15541779035684183702008740669680182020 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 26200000 26400000 15541779035684183702008740669680182020 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 26400000 1 (Nat.log2 26400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 26400000 1 (Nat.log2 26400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 26400000 1 (Nat.log2 26400000) = 17088874568116544291513589 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 26400000 1 (Nat.log2 26400000) = 17088874568116544585873769 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 26400000 1 (Nat.log2 26400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (26400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (26400000 : ℝ) ≤ (logHi 1000000000000000000000000 26400000 1 (Nat.log2 26400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 26200000 200000 26400000 11709 15541779035684183702008740669680182020
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (200049.238913857996824 : ℝ) ≤ ∑ p ∈ (Ico 26200000 26400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200049.238913857996824 : ℝ) ≤
        (11709 : ℝ) * ((17088874568116544291513589 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15541779035684183702008740669680182020 : ℝ) / ((720720 : ℝ) * (26400000 : ℝ) ^ 5)
          - (11709 : ℝ) * ((((200000 : ℝ) / (26400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 26200000 26400000).filter Nat.Prime, log (p : ℝ) ≤ (200049.238913975764333 : ℝ) := by
    have hcmp :
        (11709 : ℝ) * ((17088874568116544585873769 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15541779035684183702008740669680182020 : ℝ) / ((720720 : ℝ) * (26400000 : ℝ) ^ 5)
          + (11709 : ℝ) * ((((200000 : ℝ) / (26400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26400000 : ℝ)))) ≤ (200049.238913975764333 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 26400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 26400000 200000 = 11779 := by decide +kernel
  have hCfull2 : ((Ico 26400000 26600000).filter Nat.Prime).card = 11779 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (26600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 26400000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (16033143966439181893044478902541604220 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 26400000 26600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 26600000 ^ (5 - 1 - j) * (26600000 - p) ^ (j + 1)) = 16033143966439181893044478902541604220 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 26400000 26600000 16033143966439181893044478902541604220 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 26600000 1 (Nat.log2 26600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 26600000 1 (Nat.log2 26600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 26600000 1 (Nat.log2 26600000) = 17096421773751927202336301 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 26600000 1 (Nat.log2 26600000) = 17096421773751927496696495 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 26600000 1 (Nat.log2 26600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (26600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (26600000 : ℝ) ≤ (logHi 1000000000000000000000000 26600000 1 (Nat.log2 26600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 26400000 200000 26600000 11779 16033143966439181893044478902541604220
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (201334.317033339272433 : ℝ) ≤ ∑ p ∈ (Ico 26400000 26600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (201334.317033339272433 : ℝ) ≤
        (11779 : ℝ) * ((17096421773751927202336301 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16033143966439181893044478902541604220 : ℝ) / ((720720 : ℝ) * (26600000 : ℝ) ^ 5)
          - (11779 : ℝ) * ((((200000 : ℝ) / (26600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 26400000 26600000).filter Nat.Prime, log (p : ℝ) ≤ (201334.317033453350229 : ℝ) := by
    have hcmp :
        (11779 : ℝ) * ((17096421773751927496696495 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16033143966439181893044478902541604220 : ℝ) / ((720720 : ℝ) * (26600000 : ℝ) ^ 5)
          + (11779 : ℝ) * ((((200000 : ℝ) / (26600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26600000 : ℝ)))) ≤ (201334.317033453350229 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 26600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 26600000 200000 = 11640 := by decide +kernel
  have hCfull3 : ((Ico 26600000 26800000).filter Nat.Prime).card = 11640 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (26800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 26600000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (16195200946169454473439814196164807200 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 26600000 26800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 26800000 ^ (5 - 1 - j) * (26800000 - p) ^ (j + 1)) = 16195200946169454473439814196164807200 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 26600000 26800000 16195200946169454473439814196164807200 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 26800000 1 (Nat.log2 26800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 26800000 1 (Nat.log2 26800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 26800000 1 (Nat.log2 26800000) = 17103912445481084806309205 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 26800000 1 (Nat.log2 26800000) = 17103912445481085100669421 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 26800000 1 (Nat.log2 26800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (26800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (26800000 : ℝ) ≤ (logHi 1000000000000000000000000 26800000 1 (Nat.log2 26800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 26600000 200000 26800000 11640 16195200946169454473439814196164807200
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (199045.981595538674172 : ℝ) ≤ ∑ p ∈ (Ico 26600000 26800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199045.981595538674172 : ℝ) ≤
        (11640 : ℝ) * ((17103912445481084806309205 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16195200946169454473439814196164807200 : ℝ) / ((720720 : ℝ) * (26800000 : ℝ) ^ 5)
          - (11640 : ℝ) * ((((200000 : ℝ) / (26800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 26600000 26800000).filter Nat.Prime, log (p : ℝ) ≤ (199045.981595647255675 : ℝ) := by
    have hcmp :
        (11640 : ℝ) * ((17103912445481085100669421 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16195200946169454473439814196164807200 : ℝ) / ((720720 : ℝ) * (26800000 : ℝ) ^ 5)
          + (11640 : ℝ) * ((((200000 : ℝ) / (26800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (26800000 : ℝ)))) ≤ (199045.981595647255675 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 26800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 26800000 200000 = 11735 := by decide +kernel
  have hCfull4 : ((Ico 26800000 27000000).filter Nat.Prime).card = 11735 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (27000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 26800000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (16663526235649345587907711944022317900 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 26800000 27000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 27000000 ^ (5 - 1 - j) * (27000000 - p) ^ (j + 1)) = 16663526235649345587907711944022317900 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 26800000 27000000 16663526235649345587907711944022317900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 27000000 1 (Nat.log2 27000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 27000000 1 (Nat.log2 27000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 27000000 1 (Nat.log2 27000000) = 17111347423968602886008358 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 27000000 1 (Nat.log2 27000000) = 17111347423968603180368610 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 27000000 1 (Nat.log2 27000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (27000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (27000000 : ℝ) ≤ (logHi 1000000000000000000000000 27000000 1 (Nat.log2 27000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 26800000 200000 27000000 11735 16663526235649345587907711944022317900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (200758.156408546729119 : ℝ) ≤ ∑ p ∈ (Ico 26800000 27000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200758.156408546729119 : ℝ) ≤
        (11735 : ℝ) * ((17111347423968602886008358 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16663526235649345587907711944022317900 : ℝ) / ((720720 : ℝ) * (27000000 : ℝ) ^ 5)
          - (11735 : ℝ) * ((((200000 : ℝ) / (27000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (27000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 26800000 27000000).filter Nat.Prime, log (p : ℝ) ≤ (200758.156408652196325 : ℝ) := by
    have hcmp :
        (11735 : ℝ) * ((17111347423968603180368610 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16663526235649345587907711944022317900 : ℝ) / ((720720 : ℝ) * (27000000 : ℝ) ^ 5)
          + (11735 : ℝ) * ((((200000 : ℝ) / (27000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (27000000 : ℝ)))) ≤ (200758.156408652196325 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (1000566.757792 : ℝ) ≤ ((199379.063841070550249 : ℝ) + ((200049.238913857996824 : ℝ) + ((201334.317033339272433 : ℝ) + ((199045.981595538674172 : ℝ) + (200758.156408546729119 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((199379.063841192533607 : ℝ) + ((200049.238913975764333 : ℝ) + ((201334.317033453350229 : ℝ) + ((199045.981595647255675 : ℝ) + (200758.156408652196325 : ℝ))))) ≤ (1000566.757793 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
