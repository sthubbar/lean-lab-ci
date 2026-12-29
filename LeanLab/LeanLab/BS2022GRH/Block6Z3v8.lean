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
theorem thetaBlock_6_z3v8 : (1000768.206536 : ℝ) ≤
    ∑ p ∈ (Ico 6000000 7000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 6000000 7000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000768.206537 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6000000) (b := 6050000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6050000) (b := 6100000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6100000) (b := 6150000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6150000) (b := 6200000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6200000) (b := 6250000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6250000) (b := 6300000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6300000) (b := 6350000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6350000) (b := 6400000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6400000) (b := 6450000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6450000) (b := 6500000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6500000) (b := 6550000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6550000) (b := 6600000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6600000) (b := 6650000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6650000) (b := 6700000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6700000) (b := 6750000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6750000) (b := 6800000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6800000) (b := 6850000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6850000) (b := 6900000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6900000) (b := 6950000) (c := 7000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 6000000 50000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 6000000 50000 = 3191 := by decide +kernel
  have hCfull0 : ((Ico 6000000 6050000).filter Nat.Prime).card = 3191 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6050000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6000000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (12930732804125551789918875302151180 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 6000000 6050000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6050000 ^ (5 - 1 - j) * (6050000 - p) ^ (j + 1)) = 12930732804125551789918875302151180 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6000000 6050000 12930732804125551789918875302151180 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 6050000 1 (Nat.log2 6050000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 6050000 1 (Nat.log2 6050000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 6050000 1 (Nat.log2 6050000) = 15615568830007023930868479 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 6050000 1 (Nat.log2 6050000) = 15615568830007024200698628 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 6050000 1 (Nat.log2 6050000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6050000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (6050000 : ℝ) ≤ (logHi 1000000000000000000000000 6050000 1 (Nat.log2 6050000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 6000000 50000 6050000 3191 12930732804125551789918875302151180
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (49815.888456464011712 : ℝ) ≤ ∑ p ∈ (Ico 6000000 6050000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49815.888456464011712 : ℝ) ≤
        (3191 : ℝ) * ((15615568830007023930868479 : ℝ) / (1000000000000000000000000 : ℝ))
          - (12930732804125551789918875302151180 : ℝ) / ((720720 : ℝ) * (6050000 : ℝ) ^ 5)
          - (3191 : ℝ) * ((((50000 : ℝ) / (6050000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6050000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 6000000 6050000).filter Nat.Prime, log (p : ℝ) ≤ (49815.888456513633409 : ℝ) := by
    have hcmp :
        (3191 : ℝ) * ((15615568830007024200698628 : ℝ) / (1000000000000000000000000 : ℝ))
          - (12930732804125551789918875302151180 : ℝ) / ((720720 : ℝ) * (6050000 : ℝ) ^ 5)
          + (3191 : ℝ) * ((((50000 : ℝ) / (6050000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6050000 : ℝ)))) ≤ (49815.888456513633409 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 6050000 50000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 6050000 50000 = 3206 := by decide +kernel
  have hCfull1 : ((Ico 6050000 6100000).filter Nat.Prime).card = 3206 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6100000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6050000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (13183151384672891340295194710372280 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 6050000 6100000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6100000 ^ (5 - 1 - j) * (6100000 - p) ^ (j + 1)) = 13183151384672891340295194710372280 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6050000 6100000 13183151384672891340295194710372280 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 6100000 1 (Nat.log2 6100000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 6100000 1 (Nat.log2 6100000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 6100000 1 (Nat.log2 6100000) = 15623799329143539400913214 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 6100000 1 (Nat.log2 6100000) = 15623799329143539670743363 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 6100000 1 (Nat.log2 6100000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6100000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (6100000 : ℝ) ≤ (logHi 1000000000000000000000000 6100000 1 (Nat.log2 6100000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 6050000 50000 6100000 3206 13183151384672891340295194710372280
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (50076.689721222667968 : ℝ) ≤ ∑ p ∈ (Ico 6050000 6100000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50076.689721222667968 : ℝ) ≤
        (3206 : ℝ) * ((15623799329143539400913214 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13183151384672891340295194710372280 : ℝ) / ((720720 : ℝ) * (6100000 : ℝ) ^ 5)
          - (3206 : ℝ) * ((((50000 : ℝ) / (6100000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6100000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 6050000 6100000).filter Nat.Prime, log (p : ℝ) ≤ (50076.689721270509677 : ℝ) := by
    have hcmp :
        (3206 : ℝ) * ((15623799329143539670743363 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13183151384672891340295194710372280 : ℝ) / ((720720 : ℝ) * (6100000 : ℝ) ^ 5)
          + (3206 : ℝ) * ((((50000 : ℝ) / (6100000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6100000 : ℝ)))) ≤ (50076.689721270509677 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 6100000 50000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 6100000 50000 = 3203 := by decide +kernel
  have hCfull2 : ((Ico 6100000 6150000).filter Nat.Prime).card = 3203 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6150000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6100000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (13490291942400471230065383670860540 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 6100000 6150000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6150000 ^ (5 - 1 - j) * (6150000 - p) ^ (j + 1)) = 13490291942400471230065383670860540 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6100000 6150000 13490291942400471230065383670860540 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 6150000 1 (Nat.log2 6150000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 6150000 1 (Nat.log2 6150000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 6150000 1 (Nat.log2 6150000) = 15631962639782700338006603 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 6150000 1 (Nat.log2 6150000) = 15631962639782700607836752 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 6150000 1 (Nat.log2 6150000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6150000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (6150000 : ℝ) ≤ (logHi 1000000000000000000000000 6150000 1 (Nat.log2 6150000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 6100000 50000 6150000 3203 13490291942400471230065383670860540
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (50056.091920169326685 : ℝ) ≤ ∑ p ∈ (Ico 6100000 6150000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50056.091920169326685 : ℝ) ≤
        (3203 : ℝ) * ((15631962639782700338006603 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13490291942400471230065383670860540 : ℝ) / ((720720 : ℝ) * (6150000 : ℝ) ^ 5)
          - (3203 : ℝ) * ((((50000 : ℝ) / (6150000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6150000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 6100000 6150000).filter Nat.Prime, log (p : ℝ) ≤ (50056.091920215208950 : ℝ) := by
    have hcmp :
        (3203 : ℝ) * ((15631962639782700607836752 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13490291942400471230065383670860540 : ℝ) / ((720720 : ℝ) * (6150000 : ℝ) ^ 5)
          + (3203 : ℝ) * ((((50000 : ℝ) / (6150000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6150000 : ℝ)))) ≤ (50056.091920215208950 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 6150000 50000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 6150000 50000 = 3199 := by decide +kernel
  have hCfull3 : ((Ico 6150000 6200000).filter Nat.Prime).card = 3199 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6150000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (13790610317678616140484038468215020 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 6150000 6200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6200000 ^ (5 - 1 - j) * (6200000 - p) ^ (j + 1)) = 13790610317678616140484038468215020 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6150000 6200000 13790610317678616140484038468215020 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 6200000 1 (Nat.log2 6200000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 6200000 1 (Nat.log2 6200000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 6200000 1 (Nat.log2 6200000) = 15640059850015319707508219 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 6200000 1 (Nat.log2 6200000) = 15640059850015319977338368 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 6200000 1 (Nat.log2 6200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6200000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (6200000 : ℝ) ≤ (logHi 1000000000000000000000000 6200000 1 (Nat.log2 6200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 6150000 50000 6200000 3199 13790610317678616140484038468215020
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (50019.602045010573891 : ℝ) ≤ ∑ p ∈ (Ico 6150000 6200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50019.602045010573891 : ℝ) ≤
        (3199 : ℝ) * ((15640059850015319707508219 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13790610317678616140484038468215020 : ℝ) / ((720720 : ℝ) * (6200000 : ℝ) ^ 5)
          - (3199 : ℝ) * ((((50000 : ℝ) / (6200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 6150000 6200000).filter Nat.Prime, log (p : ℝ) ≤ (50019.602045054577764 : ℝ) := by
    have hcmp :
        (3199 : ℝ) * ((15640059850015319977338368 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13790610317678616140484038468215020 : ℝ) / ((720720 : ℝ) * (6200000 : ℝ) ^ 5)
          + (3199 : ℝ) * ((((50000 : ℝ) / (6200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6200000 : ℝ)))) ≤ (50019.602045054577764 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 6200000 50000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 6200000 50000 = 3168 := by decide +kernel
  have hCfull4 : ((Ico 6200000 6250000).filter Nat.Prime).card = 3168 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6250000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6200000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (13958419611125551665194541324114240 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 6200000 6250000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6250000 ^ (5 - 1 - j) * (6250000 - p) ^ (j + 1)) = 13958419611125551665194541324114240 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6200000 6250000 13958419611125551665194541324114240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 6250000 1 (Nat.log2 6250000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 6250000 1 (Nat.log2 6250000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 6250000 1 (Nat.log2 6250000) = 15648092021712583966546870 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 6250000 1 (Nat.log2 6250000) = 15648092021712584236377019 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 6250000 1 (Nat.log2 6250000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6250000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (6250000 : ℝ) ≤ (logHi 1000000000000000000000000 6250000 1 (Nat.log2 6250000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 6200000 50000 6250000 3168 13958419611125551665194541324114240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (49560.462953618533823 : ℝ) ≤ ∑ p ∈ (Ico 6200000 6250000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49560.462953618533823 : ℝ) ≤
        (3168 : ℝ) * ((15648092021712583966546870 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13958419611125551665194541324114240 : ℝ) / ((720720 : ℝ) * (6250000 : ℝ) ^ 5)
          - (3168 : ℝ) * ((((50000 : ℝ) / (6250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6250000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 6200000 6250000).filter Nat.Prime, log (p : ℝ) ≤ (49560.462953660393156 : ℝ) := by
    have hcmp :
        (3168 : ℝ) * ((15648092021712584236377019 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13958419611125551665194541324114240 : ℝ) / ((720720 : ℝ) * (6250000 : ℝ) ^ 5)
          + (3168 : ℝ) * ((((50000 : ℝ) / (6250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6250000 : ℝ)))) ≤ (49560.462953660393156 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  have hCw5 := windowCount_correct 6250000 50000 (by decide) (by decide) (by decide)
  have hCwq5 : windowCount 6250000 50000 = 3257 := by decide +kernel
  have hCfull5 : ((Ico 6250000 6300000).filter Nat.Prime).card = 3257 := hCw5.symm.trans hCwq5
  have hdig5 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6300000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6250000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (14655216730030379433900588381022260 : ℤ) := by
    decide +kernel
  have hK5 : (∑ p ∈ (Ico 6250000 6300000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6300000 ^ (5 - 1 - j) * (6300000 - p) ^ (j + 1)) = 14655216730030379433900588381022260 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6250000 6300000 14655216730030379433900588381022260 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig5
  have hreg5 : redOK 6300000 1 (Nat.log2 6300000) = true := by decide +kernel
  have hlb5 := log_bounds 1000000000000000000000000 6300000 1 (Nat.log2 6300000) hreg5
  have hLQ5 : logLo 1000000000000000000000000 6300000 1 (Nat.log2 6300000) = 15656060191361760840057667 := by decide +kernel
  have hHQ5 : logHi 1000000000000000000000000 6300000 1 (Nat.log2 6300000) = 15656060191361761109887816 := by decide +kernel
  have hloglo5 : (logLo 1000000000000000000000000 6300000 1 (Nat.log2 6300000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6300000 : ℝ) := by
    have h := hlb5.1
    rw [hLQ5] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi5 : log (6300000 : ℝ) ≤ (logHi 1000000000000000000000000 6300000 1 (Nat.log2 6300000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb5.2
    rw [hHQ5] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb5 := theta_window_bound_gen 5 720720 1000000000000000000000000 6250000 50000 6300000 3257 14655216730030379433900588381022260
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull5 hK5 hloglo5 hloghi5
  rw [hLQ5, hHQ5] at hb5
  have hlow5 : (50978.879908991564733 : ℝ) ≤ ∑ p ∈ (Ico 6250000 6300000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50978.879908991564733 : ℝ) ≤
        (3257 : ℝ) * ((15656060191361760840057667 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14655216730030379433900588381022260 : ℝ) / ((720720 : ℝ) * (6300000 : ℝ) ^ 5)
          - (3257 : ℝ) * ((((50000 : ℝ) / (6300000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6300000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb5.1
  have hhigh5 : ∑ p ∈ (Ico 6250000 6300000).filter Nat.Prime, log (p : ℝ) ≤ (50978.879909032916569 : ℝ) := by
    have hcmp :
        (3257 : ℝ) * ((15656060191361761109887816 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14655216730030379433900588381022260 : ℝ) / ((720720 : ℝ) * (6300000 : ℝ) ^ 5)
          + (3257 : ℝ) * ((((50000 : ℝ) / (6300000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6300000 : ℝ)))) ≤ (50978.879909032916569 : ℝ) := by
      norm_num
    exact le_trans hb5.2 hcmp

  have hCw6 := windowCount_correct 6300000 50000 (by decide) (by decide) (by decide)
  have hCwq6 : windowCount 6300000 50000 = 3192 := by decide +kernel
  have hCfull6 : ((Ico 6300000 6350000).filter Nat.Prime).card = 3192 := hCw6.symm.trans hCwq6
  have hdig6 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6350000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6300000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (14840261325963612455591295369708960 : ℤ) := by
    decide +kernel
  have hK6 : (∑ p ∈ (Ico 6300000 6350000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6350000 ^ (5 - 1 - j) * (6350000 - p) ^ (j + 1)) = 14840261325963612455591295369708960 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6300000 6350000 14840261325963612455591295369708960 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig6
  have hreg6 : redOK 6350000 1 (Nat.log2 6350000) = true := by decide +kernel
  have hlb6 := log_bounds 1000000000000000000000000 6350000 1 (Nat.log2 6350000) hreg6
  have hLQ6 : logLo 1000000000000000000000000 6350000 1 (Nat.log2 6350000) = 15663965370868874115792032 := by decide +kernel
  have hHQ6 : logHi 1000000000000000000000000 6350000 1 (Nat.log2 6350000) = 15663965370868874385622182 := by decide +kernel
  have hloglo6 : (logLo 1000000000000000000000000 6350000 1 (Nat.log2 6350000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6350000 : ℝ) := by
    have h := hlb6.1
    rw [hLQ6] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi6 : log (6350000 : ℝ) ≤ (logHi 1000000000000000000000000 6350000 1 (Nat.log2 6350000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb6.2
    rw [hHQ6] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb6 := theta_window_bound_gen 5 720720 1000000000000000000000000 6300000 50000 6350000 3192 14840261325963612455591295369708960
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull6 hK6 hloglo6 hloghi6
  rw [hLQ6, hHQ6] at hb6
  have hlow6 : (49986.713196345518988 : ℝ) ≤ ∑ p ∈ (Ico 6300000 6350000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49986.713196345518988 : ℝ) ≤
        (3192 : ℝ) * ((15663965370868874115792032 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14840261325963612455591295369708960 : ℝ) / ((720720 : ℝ) * (6350000 : ℝ) ^ 5)
          - (3192 : ℝ) * ((((50000 : ℝ) / (6350000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6350000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb6.1
  have hhigh6 : ∑ p ∈ (Ico 6300000 6350000).filter Nat.Prime, log (p : ℝ) ≤ (49986.713196384472540 : ℝ) := by
    have hcmp :
        (3192 : ℝ) * ((15663965370868874385622182 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14840261325963612455591295369708960 : ℝ) / ((720720 : ℝ) * (6350000 : ℝ) ^ 5)
          + (3192 : ℝ) * ((((50000 : ℝ) / (6350000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6350000 : ℝ)))) ≤ (49986.713196384472540 : ℝ) := by
      norm_num
    exact le_trans hb6.2 hcmp

  have hCw7 := windowCount_correct 6350000 50000 (by decide) (by decide) (by decide)
  have hCwq7 : windowCount 6350000 50000 = 3145 := by decide +kernel
  have hCfull7 : ((Ico 6350000 6400000).filter Nat.Prime).card = 3145 := hCw7.symm.trans hCwq7
  have hdig7 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6350000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (14849458697966587887334052345334900 : ℤ) := by
    decide +kernel
  have hK7 : (∑ p ∈ (Ico 6350000 6400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6400000 ^ (5 - 1 - j) * (6400000 - p) ^ (j + 1)) = 14849458697966587887334052345334900 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6350000 6400000 14849458697966587887334052345334900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig7
  have hreg7 : redOK 6400000 1 (Nat.log2 6400000) = true := by decide +kernel
  have hlb7 := log_bounds 1000000000000000000000000 6400000 1 (Nat.log2 6400000) hreg7
  have hLQ7 : logLo 1000000000000000000000000 6400000 1 (Nat.log2 6400000) = 15671808548329900008665215 := by decide +kernel
  have hHQ7 : logHi 1000000000000000000000000 6400000 1 (Nat.log2 6400000) = 15671808548329900278495366 := by decide +kernel
  have hloglo7 : (logLo 1000000000000000000000000 6400000 1 (Nat.log2 6400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6400000 : ℝ) := by
    have h := hlb7.1
    rw [hLQ7] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi7 : log (6400000 : ℝ) ≤ (logHi 1000000000000000000000000 6400000 1 (Nat.log2 6400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb7.2
    rw [hHQ7] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb7 := theta_window_bound_gen 5 720720 1000000000000000000000000 6350000 50000 6400000 3145 14849458697966587887334052345334900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull7 hK7 hloglo7 hloghi7
  rw [hLQ7, hHQ7] at hb7
  have hlow7 : (49275.557155336017959 : ℝ) ≤ ∑ p ∈ (Ico 6350000 6400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49275.557155336017959 : ℝ) ≤
        (3145 : ℝ) * ((15671808548329900008665215 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14849458697966587887334052345334900 : ℝ) / ((720720 : ℝ) * (6400000 : ℝ) ^ 5)
          - (3145 : ℝ) * ((((50000 : ℝ) / (6400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb7.1
  have hhigh7 : ∑ p ∈ (Ico 6350000 6400000).filter Nat.Prime, log (p : ℝ) ≤ (49275.557155372919716 : ℝ) := by
    have hcmp :
        (3145 : ℝ) * ((15671808548329900278495366 : ℝ) / (1000000000000000000000000 : ℝ))
          - (14849458697966587887334052345334900 : ℝ) / ((720720 : ℝ) * (6400000 : ℝ) ^ 5)
          + (3145 : ℝ) * ((((50000 : ℝ) / (6400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6400000 : ℝ)))) ≤ (49275.557155372919716 : ℝ) := by
      norm_num
    exact le_trans hb7.2 hcmp

  have hCw8 := windowCount_correct 6400000 50000 (by decide) (by decide) (by decide)
  have hCwq8 : windowCount 6400000 50000 = 3152 := by decide +kernel
  have hCfull8 : ((Ico 6400000 6450000).filter Nat.Prime).card = 3152 := hCw8.symm.trans hCwq8
  have hdig8 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6450000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6400000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (15332010703287003731022803338512960 : ℤ) := by
    decide +kernel
  have hK8 : (∑ p ∈ (Ico 6400000 6450000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6450000 ^ (5 - 1 - j) * (6450000 - p) ^ (j + 1)) = 15332010703287003731022803338512960 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6400000 6450000 15332010703287003731022803338512960 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig8
  have hreg8 : redOK 6450000 1 (Nat.log2 6450000) = true := by decide +kernel
  have hlb8 := log_bounds 1000000000000000000000000 6450000 1 (Nat.log2 6450000) hreg8
  have hLQ8 : logLo 1000000000000000000000000 6450000 1 (Nat.log2 6450000) = 15679590688771954957612677 := by decide +kernel
  have hHQ8 : logHi 1000000000000000000000000 6450000 1 (Nat.log2 6450000) = 15679590688771955227442829 := by decide +kernel
  have hloglo8 : (logLo 1000000000000000000000000 6450000 1 (Nat.log2 6450000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6450000 : ℝ) := by
    have h := hlb8.1
    rw [hLQ8] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi8 : log (6450000 : ℝ) ≤ (logHi 1000000000000000000000000 6450000 1 (Nat.log2 6450000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb8.2
    rw [hHQ8] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb8 := theta_window_bound_gen 5 720720 1000000000000000000000000 6400000 50000 6450000 3152 15332010703287003731022803338512960
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull8 hK8 hloglo8 hloghi8
  rw [hLQ8, hHQ8] at hb8
  have hlow8 : (49409.778668090429436 : ℝ) ≤ ∑ p ∈ (Ico 6400000 6450000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49409.778668090429436 : ℝ) ≤
        (3152 : ℝ) * ((15679590688771954957612677 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15332010703287003731022803338512960 : ℝ) / ((720720 : ℝ) * (6450000 : ℝ) ^ 5)
          - (3152 : ℝ) * ((((50000 : ℝ) / (6450000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6450000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb8.1
  have hhigh8 : ∑ p ∈ (Ico 6400000 6450000).filter Nat.Prime, log (p : ℝ) ≤ (49409.778668125999757 : ℝ) := by
    have hcmp :
        (3152 : ℝ) * ((15679590688771955227442829 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15332010703287003731022803338512960 : ℝ) / ((720720 : ℝ) * (6450000 : ℝ) ^ 5)
          + (3152 : ℝ) * ((((50000 : ℝ) / (6450000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6450000 : ℝ)))) ≤ (49409.778668125999757 : ℝ) := by
      norm_num
    exact le_trans hb8.2 hcmp

  have hCw9 := windowCount_correct 6450000 50000 (by decide) (by decide) (by decide)
  have hCwq9 : windowCount 6450000 50000 = 3195 := by decide +kernel
  have hCfull9 : ((Ico 6450000 6500000).filter Nat.Prime).card = 3195 := hCw9.symm.trans hCwq9
  have hdig9 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6450000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (15940967065442359392975523716615900 : ℤ) := by
    decide +kernel
  have hK9 : (∑ p ∈ (Ico 6450000 6500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6500000 ^ (5 - 1 - j) * (6500000 - p) ^ (j + 1)) = 15940967065442359392975523716615900 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6450000 6500000 15940967065442359392975523716615900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig9
  have hreg9 : redOK 6500000 1 (Nat.log2 6500000) = true := by decide +kernel
  have hlb9 := log_bounds 1000000000000000000000000 6500000 1 (Nat.log2 6500000) hreg9
  have hLQ9 : logLo 1000000000000000000000000 6500000 1 (Nat.log2 6500000) = 15687312734865865262816065 := by decide +kernel
  have hHQ9 : logHi 1000000000000000000000000 6500000 1 (Nat.log2 6500000) = 15687312734865865532646220 := by decide +kernel
  have hloglo9 : (logLo 1000000000000000000000000 6500000 1 (Nat.log2 6500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6500000 : ℝ) := by
    have h := hlb9.1
    rw [hLQ9] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi9 : log (6500000 : ℝ) ≤ (logHi 1000000000000000000000000 6500000 1 (Nat.log2 6500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb9.2
    rw [hHQ9] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb9 := theta_window_bound_gen 5 720720 1000000000000000000000000 6450000 50000 6500000 3195 15940967065442359392975523716615900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull9 hK9 hloglo9 hloghi9
  rw [hLQ9, hHQ9] at hb9
  have hlow9 : (50108.573521489871398 : ℝ) ≤ ∑ p ∈ (Ico 6450000 6500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50108.573521489871398 : ℝ) ≤
        (3195 : ℝ) * ((15687312734865865262816065 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15940967065442359392975523716615900 : ℝ) / ((720720 : ℝ) * (6500000 : ℝ) ^ 5)
          - (3195 : ℝ) * ((((50000 : ℝ) / (6500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb9.1
  have hhigh9 : ∑ p ∈ (Ico 6450000 6500000).filter Nat.Prime, log (p : ℝ) ≤ (50108.573521524559341 : ℝ) := by
    have hcmp :
        (3195 : ℝ) * ((15687312734865865532646220 : ℝ) / (1000000000000000000000000 : ℝ))
          - (15940967065442359392975523716615900 : ℝ) / ((720720 : ℝ) * (6500000 : ℝ) ^ 5)
          + (3195 : ℝ) * ((((50000 : ℝ) / (6500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6500000 : ℝ)))) ≤ (50108.573521524559341 : ℝ) := by
      norm_num
    exact le_trans hb9.2 hcmp

  have hCw10 := windowCount_correct 6500000 50000 (by decide) (by decide) (by decide)
  have hCwq10 : windowCount 6500000 50000 = 3198 := by decide +kernel
  have hCfull10 : ((Ico 6500000 6550000).filter Nat.Prime).card = 3198 := hCw10.symm.trans hCwq10
  have hdig10 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6550000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6500000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (16281926947379397315028499560118040 : ℤ) := by
    decide +kernel
  have hK10 : (∑ p ∈ (Ico 6500000 6550000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6550000 ^ (5 - 1 - j) * (6550000 - p) ^ (j + 1)) = 16281926947379397315028499560118040 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6500000 6550000 16281926947379397315028499560118040 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig10
  have hreg10 : redOK 6550000 1 (Nat.log2 6550000) = true := by decide +kernel
  have hlb10 := log_bounds 1000000000000000000000000 6550000 1 (Nat.log2 6550000) hreg10
  have hLQ10 : logLo 1000000000000000000000000 6550000 1 (Nat.log2 6550000) = 15694975607611434386894006 := by decide +kernel
  have hHQ10 : logHi 1000000000000000000000000 6550000 1 (Nat.log2 6550000) = 15694975607611434656724166 := by decide +kernel
  have hloglo10 : (logLo 1000000000000000000000000 6550000 1 (Nat.log2 6550000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6550000 : ℝ) := by
    have h := hlb10.1
    rw [hLQ10] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi10 : log (6550000 : ℝ) ≤ (logHi 1000000000000000000000000 6550000 1 (Nat.log2 6550000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb10.2
    rw [hHQ10] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb10 := theta_window_bound_gen 5 720720 1000000000000000000000000 6500000 50000 6550000 3198 16281926947379397315028499560118040
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull10 hK10 hloglo10 hloghi10
  rw [hLQ10, hHQ10] at hb10
  have hlow10 : (50180.258334834241093 : ℝ) ≤ ∑ p ∈ (Ico 6500000 6550000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50180.258334834241093 : ℝ) ≤
        (3198 : ℝ) * ((15694975607611434386894006 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16281926947379397315028499560118040 : ℝ) / ((720720 : ℝ) * (6550000 : ℝ) ^ 5)
          - (3198 : ℝ) * ((((50000 : ℝ) / (6550000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6550000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb10.1
  have hhigh10 : ∑ p ∈ (Ico 6500000 6550000).filter Nat.Prime, log (p : ℝ) ≤ (50180.258334867654529 : ℝ) := by
    have hcmp :
        (3198 : ℝ) * ((15694975607611434656724166 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16281926947379397315028499560118040 : ℝ) / ((720720 : ℝ) * (6550000 : ℝ) ^ 5)
          + (3198 : ℝ) * ((((50000 : ℝ) / (6550000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6550000 : ℝ)))) ≤ (50180.258334867654529 : ℝ) := by
      norm_num
    exact le_trans hb10.2 hcmp

  have hCw11 := windowCount_correct 6550000 50000 (by decide) (by decide) (by decide)
  have hCwq11 : windowCount 6550000 50000 = 3204 := by decide +kernel
  have hCfull11 : ((Ico 6550000 6600000).filter Nat.Prime).card = 3204 := hCw11.symm.trans hCwq11
  have hdig11 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6550000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (16624423294162448439192842361557520 : ℤ) := by
    decide +kernel
  have hK11 : (∑ p ∈ (Ico 6550000 6600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6600000 ^ (5 - 1 - j) * (6600000 - p) ^ (j + 1)) = 16624423294162448439192842361557520 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6550000 6600000 16624423294162448439192842361557520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig11
  have hreg11 : redOK 6600000 1 (Nat.log2 6600000) = true := by decide +kernel
  have hlb11 := log_bounds 1000000000000000000000000 6600000 1 (Nat.log2 6600000) hreg11
  have hLQ11 : logLo 1000000000000000000000000 6600000 1 (Nat.log2 6600000) = 15702580206996653697036227 := by decide +kernel
  have hHQ11 : logHi 1000000000000000000000000 6600000 1 (Nat.log2 6600000) = 15702580206996653966866395 := by decide +kernel
  have hloglo11 : (logLo 1000000000000000000000000 6600000 1 (Nat.log2 6600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6600000 : ℝ) := by
    have h := hlb11.1
    rw [hLQ11] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi11 : log (6600000 : ℝ) ≤ (logHi 1000000000000000000000000 6600000 1 (Nat.log2 6600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb11.2
    rw [hHQ11] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb11 := theta_window_bound_gen 5 720720 1000000000000000000000000 6550000 50000 6600000 3204 16624423294162448439192842361557520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull11 hK11 hloglo11 hloghi11
  rw [hLQ11, hHQ11] at hb11
  have hlow11 : (50298.910603061247129 : ℝ) ≤ ∑ p ∈ (Ico 6550000 6600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50298.910603061247129 : ℝ) ≤
        (3204 : ℝ) * ((15702580206996653697036227 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16624423294162448439192842361557520 : ℝ) / ((720720 : ℝ) * (6600000 : ℝ) ^ 5)
          - (3204 : ℝ) * ((((50000 : ℝ) / (6600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb11.1
  have hhigh11 : ∑ p ∈ (Ico 6550000 6600000).filter Nat.Prime, log (p : ℝ) ≤ (50298.910603093472441 : ℝ) := by
    have hcmp :
        (3204 : ℝ) * ((15702580206996653966866395 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16624423294162448439192842361557520 : ℝ) / ((720720 : ℝ) * (6600000 : ℝ) ^ 5)
          + (3204 : ℝ) * ((((50000 : ℝ) / (6600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6600000 : ℝ)))) ≤ (50298.910603093472441 : ℝ) := by
      norm_num
    exact le_trans hb11.2 hcmp

  have hCw12 := windowCount_correct 6600000 50000 (by decide) (by decide) (by decide)
  have hCwq12 : windowCount 6600000 50000 = 3178 := by decide +kernel
  have hCfull12 : ((Ico 6600000 6650000).filter Nat.Prime).card = 3178 := hCw12.symm.trans hCwq12
  have hdig12 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6650000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6600000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (16998048439328716801480541120458440 : ℤ) := by
    decide +kernel
  have hK12 : (∑ p ∈ (Ico 6600000 6650000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6650000 ^ (5 - 1 - j) * (6650000 - p) ^ (j + 1)) = 16998048439328716801480541120458440 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6600000 6650000 16998048439328716801480541120458440 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig12
  have hreg12 : redOK 6650000 1 (Nat.log2 6650000) = true := by decide +kernel
  have hlb12 := log_bounds 1000000000000000000000000 6650000 1 (Nat.log2 6650000) hreg12
  have hLQ12 : logLo 1000000000000000000000000 6650000 1 (Nat.log2 6650000) = 15710127412632036607858939 := by decide +kernel
  have hHQ12 : logHi 1000000000000000000000000 6650000 1 (Nat.log2 6650000) = 15710127412632036877689121 := by decide +kernel
  have hloglo12 : (logLo 1000000000000000000000000 6650000 1 (Nat.log2 6650000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6650000 : ℝ) := by
    have h := hlb12.1
    rw [hLQ12] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi12 : log (6650000 : ℝ) ≤ (logHi 1000000000000000000000000 6650000 1 (Nat.log2 6650000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb12.2
    rw [hHQ12] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb12 := theta_window_bound_gen 5 720720 1000000000000000000000000 6600000 50000 6650000 3178 16998048439328716801480541120458440
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull12 hK12 hloglo12 hloghi12
  rw [hLQ12, hHQ12] at hb12
  have hlow12 : (49914.724956217464110 : ℝ) ≤ ∑ p ∈ (Ico 6600000 6650000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49914.724956217464110 : ℝ) ≤
        (3178 : ℝ) * ((15710127412632036607858939 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16998048439328716801480541120458440 : ℝ) / ((720720 : ℝ) * (6650000 : ℝ) ^ 5)
          - (3178 : ℝ) * ((((50000 : ℝ) / (6650000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6650000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb12.1
  have hhigh12 : ∑ p ∈ (Ico 6600000 6650000).filter Nat.Prime, log (p : ℝ) ≤ (49914.724956248242472 : ℝ) := by
    have hcmp :
        (3178 : ℝ) * ((15710127412632036877689121 : ℝ) / (1000000000000000000000000 : ℝ))
          - (16998048439328716801480541120458440 : ℝ) / ((720720 : ℝ) * (6650000 : ℝ) ^ 5)
          + (3178 : ℝ) * ((((50000 : ℝ) / (6650000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6650000 : ℝ)))) ≤ (49914.724956248242472 : ℝ) := by
      norm_num
    exact le_trans hb12.2 hcmp

  have hCw13 := windowCount_correct 6650000 50000 (by decide) (by decide) (by decide)
  have hCwq13 : windowCount 6650000 50000 = 3160 := by decide +kernel
  have hCfull13 : ((Ico 6650000 6700000).filter Nat.Prime).card = 3160 := hCw13.symm.trans hCwq13
  have hdig13 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6700000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6650000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (17080426306308654183905499342453600 : ℤ) := by
    decide +kernel
  have hK13 : (∑ p ∈ (Ico 6650000 6700000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6700000 ^ (5 - 1 - j) * (6700000 - p) ^ (j + 1)) = 17080426306308654183905499342453600 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6650000 6700000 17080426306308654183905499342453600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig13
  have hreg13 : redOK 6700000 1 (Nat.log2 6700000) = true := by decide +kernel
  have hlb13 := log_bounds 1000000000000000000000000 6700000 1 (Nat.log2 6700000) hreg13
  have hLQ13 : logLo 1000000000000000000000000 6700000 1 (Nat.log2 6700000) = 15717618084361194211831843 := by decide +kernel
  have hHQ13 : logHi 1000000000000000000000000 6700000 1 (Nat.log2 6700000) = 15717618084361194481662047 := by decide +kernel
  have hloglo13 : (logLo 1000000000000000000000000 6700000 1 (Nat.log2 6700000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6700000 : ℝ) := by
    have h := hlb13.1
    rw [hLQ13] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi13 : log (6700000 : ℝ) ≤ (logHi 1000000000000000000000000 6700000 1 (Nat.log2 6700000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb13.2
    rw [hHQ13] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb13 := theta_window_bound_gen 5 720720 1000000000000000000000000 6650000 50000 6700000 3160 17080426306308654183905499342453600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull13 hK13 hloglo13 hloghi13
  rw [hLQ13, hHQ13] at hb13
  have hlow13 : (49655.912453353032861 : ℝ) ≤ ∑ p ∈ (Ico 6650000 6700000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49655.912453353032861 : ℝ) ≤
        (3160 : ℝ) * ((15717618084361194211831843 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17080426306308654183905499342453600 : ℝ) / ((720720 : ℝ) * (6700000 : ℝ) ^ 5)
          - (3160 : ℝ) * ((((50000 : ℝ) / (6700000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6700000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb13.1
  have hhigh13 : ∑ p ∈ (Ico 6650000 6700000).filter Nat.Prime, log (p : ℝ) ≤ (49655.912453382510237 : ℝ) := by
    have hcmp :
        (3160 : ℝ) * ((15717618084361194481662047 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17080426306308654183905499342453600 : ℝ) / ((720720 : ℝ) * (6700000 : ℝ) ^ 5)
          + (3160 : ℝ) * ((((50000 : ℝ) / (6700000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6700000 : ℝ)))) ≤ (49655.912453382510237 : ℝ) := by
      norm_num
    exact le_trans hb13.2 hcmp

  have hCw14 := windowCount_correct 6700000 50000 (by decide) (by decide) (by decide)
  have hCwq14 : windowCount 6700000 50000 = 3210 := by decide +kernel
  have hCfull14 : ((Ico 6700000 6750000).filter Nat.Prime).card = 3210 := hCw14.symm.trans hCwq14
  have hdig14 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6750000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6700000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (17916329006823685613208403658488200 : ℤ) := by
    decide +kernel
  have hK14 : (∑ p ∈ (Ico 6700000 6750000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6750000 ^ (5 - 1 - j) * (6750000 - p) ^ (j + 1)) = 17916329006823685613208403658488200 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6700000 6750000 17916329006823685613208403658488200 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig14
  have hreg14 : redOK 6750000 1 (Nat.log2 6750000) = true := by decide +kernel
  have hlb14 := log_bounds 1000000000000000000000000 6750000 1 (Nat.log2 6750000) hreg14
  have hLQ14 : logLo 1000000000000000000000000 6750000 1 (Nat.log2 6750000) = 15725053062848712291530996 := by decide +kernel
  have hHQ14 : logHi 1000000000000000000000000 6750000 1 (Nat.log2 6750000) = 15725053062848712561361236 := by decide +kernel
  have hloglo14 : (logLo 1000000000000000000000000 6750000 1 (Nat.log2 6750000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6750000 : ℝ) := by
    have h := hlb14.1
    rw [hLQ14] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi14 : log (6750000 : ℝ) ≤ (logHi 1000000000000000000000000 6750000 1 (Nat.log2 6750000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb14.2
    rw [hHQ14] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb14 := theta_window_bound_gen 5 720720 1000000000000000000000000 6700000 50000 6750000 3210 17916329006823685613208403658488200
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull14 hK14 hloglo14 hloghi14
  rw [hLQ14, hHQ14] at hb14
  have hlow14 : (50465.445556680387816 : ℝ) ≤ ∑ p ∈ (Ico 6700000 6750000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50465.445556680387816 : ℝ) ≤
        (3210 : ℝ) * ((15725053062848712291530996 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17916329006823685613208403658488200 : ℝ) / ((720720 : ℝ) * (6750000 : ℝ) ^ 5)
          - (3210 : ℝ) * ((((50000 : ℝ) / (6750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6750000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb14.1
  have hhigh14 : ∑ p ∈ (Ico 6700000 6750000).filter Nat.Prime, log (p : ℝ) ≤ (50465.445556709237311 : ℝ) := by
    have hcmp :
        (3210 : ℝ) * ((15725053062848712561361236 : ℝ) / (1000000000000000000000000 : ℝ))
          - (17916329006823685613208403658488200 : ℝ) / ((720720 : ℝ) * (6750000 : ℝ) ^ 5)
          + (3210 : ℝ) * ((((50000 : ℝ) / (6750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6750000 : ℝ)))) ≤ (50465.445556709237311 : ℝ) := by
      norm_num
    exact le_trans hb14.2 hcmp

  have hCw15 := windowCount_correct 6750000 50000 (by decide) (by decide) (by decide)
  have hCwq15 : windowCount 6750000 50000 = 3165 := by decide +kernel
  have hCfull15 : ((Ico 6750000 6800000).filter Nat.Prime).card = 3165 := hCw15.symm.trans hCwq15
  have hdig15 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6750000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (18072050308155640776962484343541700 : ℤ) := by
    decide +kernel
  have hK15 : (∑ p ∈ (Ico 6750000 6800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6800000 ^ (5 - 1 - j) * (6800000 - p) ^ (j + 1)) = 18072050308155640776962484343541700 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6750000 6800000 18072050308155640776962484343541700 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig15
  have hreg15 : redOK 6800000 1 (Nat.log2 6800000) = true := by decide +kernel
  have hlb15 := log_bounds 1000000000000000000000000 6800000 1 (Nat.log2 6800000) hreg15
  have hLQ15 : logLo 1000000000000000000000000 6800000 1 (Nat.log2 6800000) = 15732433170146334851245676 := by decide +kernel
  have hHQ15 : logHi 1000000000000000000000000 6800000 1 (Nat.log2 6800000) = 15732433170146335121075974 := by decide +kernel
  have hloglo15 : (logLo 1000000000000000000000000 6800000 1 (Nat.log2 6800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6800000 : ℝ) := by
    have h := hlb15.1
    rw [hLQ15] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi15 : log (6800000 : ℝ) ≤ (logHi 1000000000000000000000000 6800000 1 (Nat.log2 6800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb15.2
    rw [hHQ15] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb15 := theta_window_bound_gen 5 720720 1000000000000000000000000 6750000 50000 6800000 3165 18072050308155640776962484343541700
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull15 hK15 hloglo15 hloghi15
  rw [hLQ15, hHQ15] at hb15
  have hlow15 : (49781.423489966024312 : ℝ) ≤ ∑ p ∈ (Ico 6750000 6800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (49781.423489966024312 : ℝ) ≤
        (3165 : ℝ) * ((15732433170146334851245676 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18072050308155640776962484343541700 : ℝ) / ((720720 : ℝ) * (6800000 : ℝ) ^ 5)
          - (3165 : ℝ) * ((((50000 : ℝ) / (6800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb15.1
  have hhigh15 : ∑ p ∈ (Ico 6750000 6800000).filter Nat.Prime, log (p : ℝ) ≤ (49781.423489993437393 : ℝ) := by
    have hcmp :
        (3165 : ℝ) * ((15732433170146335121075974 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18072050308155640776962484343541700 : ℝ) / ((720720 : ℝ) * (6800000 : ℝ) ^ 5)
          + (3165 : ℝ) * ((((50000 : ℝ) / (6800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6800000 : ℝ)))) ≤ (49781.423489993437393 : ℝ) := by
      norm_num
    exact le_trans hb15.2 hcmp

  have hCw16 := windowCount_correct 6800000 50000 (by decide) (by decide) (by decide)
  have hCwq16 : windowCount 6800000 50000 = 3183 := by decide +kernel
  have hCfull16 : ((Ico 6800000 6850000).filter Nat.Prime).card = 3183 := hCw16.symm.trans hCwq16
  have hdig16 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6850000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6800000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (18569324033139183017095157558322540 : ℤ) := by
    decide +kernel
  have hK16 : (∑ p ∈ (Ico 6800000 6850000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6850000 ^ (5 - 1 - j) * (6850000 - p) ^ (j + 1)) = 18569324033139183017095157558322540 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6800000 6850000 18569324033139183017095157558322540 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig16
  have hreg16 : redOK 6850000 1 (Nat.log2 6850000) = true := by decide +kernel
  have hlb16 := log_bounds 1000000000000000000000000 6850000 1 (Nat.log2 6850000) hreg16
  have hLQ16 : logLo 1000000000000000000000000 6850000 1 (Nat.log2 6850000) = 15739759210238407758059544 := by decide +kernel
  have hHQ16 : logHi 1000000000000000000000000 6850000 1 (Nat.log2 6850000) = 15739759210238408027889934 := by decide +kernel
  have hloglo16 : (logLo 1000000000000000000000000 6850000 1 (Nat.log2 6850000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6850000 : ℝ) := by
    have h := hlb16.1
    rw [hLQ16] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi16 : log (6850000 : ℝ) ≤ (logHi 1000000000000000000000000 6850000 1 (Nat.log2 6850000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb16.2
    rw [hHQ16] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb16 := theta_window_bound_gen 5 720720 1000000000000000000000000 6800000 50000 6850000 3183 18569324033139183017095157558322540
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull16 hK16 hloglo16 hloghi16
  rw [hLQ16, hHQ16] at hb16
  have hlow16 : (50087.951373759811025 : ℝ) ≤ ∑ p ∈ (Ico 6800000 6850000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50087.951373759811025 : ℝ) ≤
        (3183 : ℝ) * ((15739759210238407758059544 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18569324033139183017095157558322540 : ℝ) / ((720720 : ℝ) * (6850000 : ℝ) ^ 5)
          - (3183 : ℝ) * ((((50000 : ℝ) / (6850000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6850000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb16.1
  have hhigh16 : ∑ p ∈ (Ico 6800000 6850000).filter Nat.Prime, log (p : ℝ) ≤ (50087.951373786387018 : ℝ) := by
    have hcmp :
        (3183 : ℝ) * ((15739759210238408027889934 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18569324033139183017095157558322540 : ℝ) / ((720720 : ℝ) * (6850000 : ℝ) ^ 5)
          + (3183 : ℝ) * ((((50000 : ℝ) / (6850000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6850000 : ℝ)))) ≤ (50087.951373786387018 : ℝ) := by
      norm_num
    exact le_trans hb16.2 hcmp

  have hCw17 := windowCount_correct 6850000 50000 (by decide) (by decide) (by decide)
  have hCwq17 : windowCount 6850000 50000 = 3228 := by decide +kernel
  have hCfull17 : ((Ico 6850000 6900000).filter Nat.Prime).card = 3228 := hCw17.symm.trans hCwq17
  have hdig17 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6900000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6850000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (19346336006039593829855242216190640 : ℤ) := by
    decide +kernel
  have hK17 : (∑ p ∈ (Ico 6850000 6900000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6900000 ^ (5 - 1 - j) * (6900000 - p) ^ (j + 1)) = 19346336006039593829855242216190640 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6850000 6900000 19346336006039593829855242216190640 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig17
  have hreg17 : redOK 6900000 1 (Nat.log2 6900000) = true := by decide +kernel
  have hlb17 := log_bounds 1000000000000000000000000 6900000 1 (Nat.log2 6900000) hreg17
  have hLQ17 : logLo 1000000000000000000000000 6900000 1 (Nat.log2 6900000) = 15747031969567487534363439 := by decide +kernel
  have hHQ17 : logHi 1000000000000000000000000 6900000 1 (Nat.log2 6900000) = 15747031969567487804193973 := by decide +kernel
  have hloglo17 : (logLo 1000000000000000000000000 6900000 1 (Nat.log2 6900000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6900000 : ℝ) := by
    have h := hlb17.1
    rw [hLQ17] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi17 : log (6900000 : ℝ) ≤ (logHi 1000000000000000000000000 6900000 1 (Nat.log2 6900000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb17.2
    rw [hHQ17] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb17 := theta_window_bound_gen 5 720720 1000000000000000000000000 6850000 50000 6900000 3228 19346336006039593829855242216190640
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull17 hK17 hloglo17 hloghi17
  rw [hLQ17, hHQ17] at hb17
  have hlow17 : (50819.576905096465781 : ℝ) ≤ ∑ p ∈ (Ico 6850000 6900000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50819.576905096465781 : ℝ) ≤
        (3228 : ℝ) * ((15747031969567487534363439 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19346336006039593829855242216190640 : ℝ) / ((720720 : ℝ) * (6900000 : ℝ) ^ 5)
          - (3228 : ℝ) * ((((50000 : ℝ) / (6900000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6900000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb17.1
  have hhigh17 : ∑ p ∈ (Ico 6850000 6900000).filter Nat.Prime, log (p : ℝ) ≤ (50819.576905122453680 : ℝ) := by
    have hcmp :
        (3228 : ℝ) * ((15747031969567487804193973 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19346336006039593829855242216190640 : ℝ) / ((720720 : ℝ) * (6900000 : ℝ) ^ 5)
          + (3228 : ℝ) * ((((50000 : ℝ) / (6900000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6900000 : ℝ)))) ≤ (50819.576905122453680 : ℝ) := by
      norm_num
    exact le_trans hb17.2 hcmp

  have hCw18 := windowCount_correct 6900000 50000 (by decide) (by decide) (by decide)
  have hCwq18 : windowCount 6900000 50000 = 3187 := by decide +kernel
  have hCfull18 : ((Ico 6900000 6950000).filter Nat.Prime).card = 3187 := hCw18.symm.trans hCwq18
  have hdig18 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6950000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6900000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (19213402799096688066243721849747260 : ℤ) := by
    decide +kernel
  have hK18 : (∑ p ∈ (Ico 6900000 6950000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6950000 ^ (5 - 1 - j) * (6950000 - p) ^ (j + 1)) = 19213402799096688066243721849747260 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6900000 6950000 19213402799096688066243721849747260 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig18
  have hreg18 : redOK 6950000 1 (Nat.log2 6950000) = true := by decide +kernel
  have hlb18 := log_bounds 1000000000000000000000000 6950000 1 (Nat.log2 6950000) hreg18
  have hLQ18 : logLo 1000000000000000000000000 6950000 1 (Nat.log2 6950000) = 15754252217540974599932771 := by decide +kernel
  have hHQ18 : logHi 1000000000000000000000000 6950000 1 (Nat.log2 6950000) = 15754252217540974869763529 := by decide +kernel
  have hloglo18 : (logLo 1000000000000000000000000 6950000 1 (Nat.log2 6950000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6950000 : ℝ) := by
    have h := hlb18.1
    rw [hLQ18] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi18 : log (6950000 : ℝ) ≤ (logHi 1000000000000000000000000 6950000 1 (Nat.log2 6950000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb18.2
    rw [hHQ18] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb18 := theta_window_bound_gen 5 720720 1000000000000000000000000 6900000 50000 6950000 3187 19213402799096688066243721849747260
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull18 hK18 hloglo18 hloghi18
  rw [hLQ18, hHQ18] at hb18
  have hlow18 : (50197.375704801572848 : ℝ) ≤ ∑ p ∈ (Ico 6900000 6950000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50197.375704801572848 : ℝ) ≤
        (3187 : ℝ) * ((15754252217540974599932771 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19213402799096688066243721849747260 : ℝ) / ((720720 : ℝ) * (6950000 : ℝ) ^ 5)
          - (3187 : ℝ) * ((((50000 : ℝ) / (6950000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6950000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb18.1
  have hhigh18 : ∑ p ∈ (Ico 6900000 6950000).filter Nat.Prime, log (p : ℝ) ≤ (50197.375704826319638 : ℝ) := by
    have hcmp :
        (3187 : ℝ) * ((15754252217540974869763529 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19213402799096688066243721849747260 : ℝ) / ((720720 : ℝ) * (6950000 : ℝ) ^ 5)
          + (3187 : ℝ) * ((((50000 : ℝ) / (6950000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (6950000 : ℝ)))) ≤ (50197.375704826319638 : ℝ) := by
      norm_num
    exact le_trans hb18.2 hcmp

  have hCw19 := windowCount_correct 6950000 50000 (by decide) (by decide) (by decide)
  have hCwq19 : windowCount 6950000 50000 = 3178 := by decide +kernel
  have hCfull19 : ((Ico 6950000 7000000).filter Nat.Prime).card = 3178 := hCw19.symm.trans hCwq19
  have hdig19 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (7000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((50000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 6950000 50000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (19736451396125845493331366066159240 : ℤ) := by
    decide +kernel
  have hK19 : (∑ p ∈ (Ico 6950000 7000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 7000000 ^ (5 - 1 - j) * (7000000 - p) ^ (j + 1)) = 19736451396125845493331366066159240 :=
    theta_K_from_digits_gen 5 720720 52 10 50000 6950000 7000000 19736451396125845493331366066159240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig19
  have hreg19 : redOK 7000000 1 (Nat.log2 7000000) = true := by decide +kernel
  have hlb19 := log_bounds 1000000000000000000000000 7000000 1 (Nat.log2 7000000) hreg19
  have hLQ19 : logLo 1000000000000000000000000 7000000 1 (Nat.log2 7000000) = 15761420707019587141284220 := by decide +kernel
  have hHQ19 : logHi 1000000000000000000000000 7000000 1 (Nat.log2 7000000) = 15761420707019587411115322 := by decide +kernel
  have hloglo19 : (logLo 1000000000000000000000000 7000000 1 (Nat.log2 7000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (7000000 : ℝ) := by
    have h := hlb19.1
    rw [hLQ19] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi19 : log (7000000 : ℝ) ≤ (logHi 1000000000000000000000000 7000000 1 (Nat.log2 7000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb19.2
    rw [hHQ19] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb19 := theta_window_bound_gen 5 720720 1000000000000000000000000 6950000 50000 7000000 3178 19736451396125845493331366066159240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull19 hK19 hloglo19 hloghi19
  rw [hLQ19, hHQ19] at hb19
  have hlow19 : (50078.389611770781277 : ℝ) ≤ ∑ p ∈ (Ico 6950000 7000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (50078.389611770781277 : ℝ) ≤
        (3178 : ℝ) * ((15761420707019587141284220 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19736451396125845493331366066159240 : ℝ) / ((720720 : ℝ) * (7000000 : ℝ) ^ 5)
          - (3178 : ℝ) * ((((50000 : ℝ) / (7000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (7000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb19.1
  have hhigh19 : ∑ p ∈ (Ico 6950000 7000000).filter Nat.Prime, log (p : ℝ) ≤ (50078.389611794588164 : ℝ) := by
    have hcmp :
        (3178 : ℝ) * ((15761420707019587411115322 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19736451396125845493331366066159240 : ℝ) / ((720720 : ℝ) * (7000000 : ℝ) ^ 5)
          + (3178 : ℝ) * ((((50000 : ℝ) / (7000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (50000 : ℝ) / (7000000 : ℝ)))) ≤ (50078.389611794588164 : ℝ) := by
      norm_num
    exact le_trans hb19.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (add_le_add (hlow4) (add_le_add (hlow5) (add_le_add (hlow6) (add_le_add (hlow7) (add_le_add (hlow8) (add_le_add (hlow9) (add_le_add (hlow10) (add_le_add (hlow11) (add_le_add (hlow12) (add_le_add (hlow13) (add_le_add (hlow14) (add_le_add (hlow15) (add_le_add (hlow16) (add_le_add (hlow17) (add_le_add (hlow18) (hlow19))))))))))))))))))))
    have hc : (1000768.206536 : ℝ) ≤ ((49815.888456464011712 : ℝ) + ((50076.689721222667968 : ℝ) + ((50056.091920169326685 : ℝ) + ((50019.602045010573891 : ℝ) + ((49560.462953618533823 : ℝ) + ((50978.879908991564733 : ℝ) + ((49986.713196345518988 : ℝ) + ((49275.557155336017959 : ℝ) + ((49409.778668090429436 : ℝ) + ((50108.573521489871398 : ℝ) + ((50180.258334834241093 : ℝ) + ((50298.910603061247129 : ℝ) + ((49914.724956217464110 : ℝ) + ((49655.912453353032861 : ℝ) + ((50465.445556680387816 : ℝ) + ((49781.423489966024312 : ℝ) + ((50087.951373759811025 : ℝ) + ((50819.576905096465781 : ℝ) + ((50197.375704801572848 : ℝ) + (50078.389611770781277 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (add_le_add (hhigh4) (add_le_add (hhigh5) (add_le_add (hhigh6) (add_le_add (hhigh7) (add_le_add (hhigh8) (add_le_add (hhigh9) (add_le_add (hhigh10) (add_le_add (hhigh11) (add_le_add (hhigh12) (add_le_add (hhigh13) (add_le_add (hhigh14) (add_le_add (hhigh15) (add_le_add (hhigh16) (add_le_add (hhigh17) (add_le_add (hhigh18) (hhigh19))))))))))))))))))))
    have hc : ((49815.888456513633409 : ℝ) + ((50076.689721270509677 : ℝ) + ((50056.091920215208950 : ℝ) + ((50019.602045054577764 : ℝ) + ((49560.462953660393156 : ℝ) + ((50978.879909032916569 : ℝ) + ((49986.713196384472540 : ℝ) + ((49275.557155372919716 : ℝ) + ((49409.778668125999757 : ℝ) + ((50108.573521524559341 : ℝ) + ((50180.258334867654529 : ℝ) + ((50298.910603093472441 : ℝ) + ((49914.724956248242472 : ℝ) + ((49655.912453382510237 : ℝ) + ((50465.445556709237311 : ℝ) + ((49781.423489993437393 : ℝ) + ((50087.951373786387018 : ℝ) + ((50819.576905122453680 : ℝ) + ((50197.375704826319638 : ℝ) + (50078.389611794588164 : ℝ)))))))))))))))))))) ≤ (1000768.206537 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
