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
theorem thetaBlock_10_z3v8 : (1001317.922657 : ℝ) ≤
    ∑ p ∈ (Ico 10000000 11000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 10000000 11000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001317.922658 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10000000) (b := 10250000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10250000) (b := 10500000) (c := 11000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 10500000) (b := 10750000) (c := 11000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 10000000 250000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 10000000 250000 = 15484 := by decide +kernel
  have hCfull0 : ((Ico 10000000 10250000).filter Nat.Prime).card = 15484 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (10250000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 10000000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (159724696643946809187612236502997036469809925319840 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 10000000 10250000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 10250000 ^ (5 - 1 - j) * (10250000 - p) ^ (j + 1)) = 159724696643946809187612236502997036469809925319840 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 10000000 10250000 159724696643946809187612236502997036469809925319840 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 10250000 1 (Nat.log2 10250000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 10250000 1 (Nat.log2 10250000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 10250000 1 (Nat.log2 10250000) = 16142788263548691009033567 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 10250000 1 (Nat.log2 10250000) = 16142788263548691291128722 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 10250000 1 (Nat.log2 10250000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (10250000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (10250000 : ℝ) ≤ (logHi 1000000000000000000000000 10250000 1 (Nat.log2 10250000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 10000000 250000 10250000 15484 159724696643946809187612236502997036469809925319840
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (249763.832760526639922 : ℝ) ≤ ∑ p ∈ (Ico 10000000 10250000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249763.832760526639922 : ℝ) ≤
        (15484 : ℝ) * ((16142788263548691009033567 : ℝ) / (1000000000000000000000000 : ℝ))
          - (159724696643946809187612236502997036469809925319840 : ℝ) / ((720720 : ℝ) * (10250000 : ℝ) ^ 5)
          - (15484 : ℝ) * ((((250000 : ℝ) / (10250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10250000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 10000000 10250000).filter Nat.Prime, log (p : ℝ) ≤ (249763.832760549927990 : ℝ) := by
    have hcmp :
        (15484 : ℝ) * ((16142788263548691291128722 : ℝ) / (1000000000000000000000000 : ℝ))
          - (159724696643946809187612236502997036469809925319840 : ℝ) / ((720720 : ℝ) * (10250000 : ℝ) ^ 5)
          + (15484 : ℝ) * ((((250000 : ℝ) / (10250000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10250000 : ℝ)))) ≤ (249763.832760549927990 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 10250000 250000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 10250000 250000 = 15546 := by decide +kernel
  have hCfull1 : ((Ico 10250000 10500000).filter Nat.Prime).card = 15546 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (10500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 10250000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (180075540420558533467255035282486614350431223909680 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 10250000 10500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 10500000 ^ (5 - 1 - j) * (10500000 - p) ^ (j + 1)) = 180075540420558533467255035282486614350431223909680 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 10250000 10500000 180075540420558533467255035282486614350431223909680 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 10500000 1 (Nat.log2 10500000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 10500000 1 (Nat.log2 10500000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 10500000 1 (Nat.log2 10500000) = 16166885815127751511084633 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 10500000 1 (Nat.log2 10500000) = 16166885815127751793179788 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 10500000 1 (Nat.log2 10500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (10500000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (10500000 : ℝ) ≤ (logHi 1000000000000000000000000 10500000 1 (Nat.log2 10500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 10250000 250000 10500000 15546 180075540420558533467255035282486614350431223909680
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (251143.961187633430890 : ℝ) ≤ ∑ p ∈ (Ico 10250000 10500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (251143.961187633430890 : ℝ) ≤
        (15546 : ℝ) * ((16166885815127751511084633 : ℝ) / (1000000000000000000000000 : ℝ))
          - (180075540420558533467255035282486614350431223909680 : ℝ) / ((720720 : ℝ) * (10500000 : ℝ) ^ 5)
          - (15546 : ℝ) * ((((250000 : ℝ) / (10500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 10250000 10500000).filter Nat.Prime, log (p : ℝ) ≤ (251143.961187653171817 : ℝ) := by
    have hcmp :
        (15546 : ℝ) * ((16166885815127751793179788 : ℝ) / (1000000000000000000000000 : ℝ))
          - (180075540420558533467255035282486614350431223909680 : ℝ) / ((720720 : ℝ) * (10500000 : ℝ) ^ 5)
          + (15546 : ℝ) * ((((250000 : ℝ) / (10500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10500000 : ℝ)))) ≤ (251143.961187653171817 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 10500000 250000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 10500000 250000 = 15499 := by decide +kernel
  have hCfull2 : ((Ico 10500000 10750000).filter Nat.Prime).card = 15499 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (10750000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 10500000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (201764719537485977606728593887791120470780452364840 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 10500000 10750000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 10750000 ^ (5 - 1 - j) * (10750000 - p) ^ (j + 1)) = 201764719537485977606728593887791120470780452364840 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 10500000 10750000 201764719537485977606728593887791120470780452364840 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 10750000 1 (Nat.log2 10750000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 10750000 1 (Nat.log2 10750000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 10750000 1 (Nat.log2 10750000) = 16190416312537945628639646 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 10750000 1 (Nat.log2 10750000) = 16190416312537945910734801 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 10750000 1 (Nat.log2 10750000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (10750000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (10750000 : ℝ) ≤ (logHi 1000000000000000000000000 10750000 1 (Nat.log2 10750000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 10500000 250000 10750000 15499 201764719537485977606728593887791120470780452364840
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (250753.866360134857224 : ℝ) ≤ ∑ p ∈ (Ico 10500000 10750000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (250753.866360134857224 : ℝ) ≤
        (15499 : ℝ) * ((16190416312537945628639646 : ℝ) / (1000000000000000000000000 : ℝ))
          - (201764719537485977606728593887791120470780452364840 : ℝ) / ((720720 : ℝ) * (10750000 : ℝ) ^ 5)
          - (15499 : ℝ) * ((((250000 : ℝ) / (10750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10750000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 10500000 10750000).filter Nat.Prime, log (p : ℝ) ≤ (250753.866360151540812 : ℝ) := by
    have hcmp :
        (15499 : ℝ) * ((16190416312537945910734801 : ℝ) / (1000000000000000000000000 : ℝ))
          - (201764719537485977606728593887791120470780452364840 : ℝ) / ((720720 : ℝ) * (10750000 : ℝ) ^ 5)
          + (15499 : ℝ) * ((((250000 : ℝ) / (10750000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (10750000 : ℝ)))) ≤ (250753.866360151540812 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 10750000 250000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 10750000 250000 = 15409 := by decide +kernel
  have hCfull3 : ((Ico 10750000 11000000).filter Nat.Prime).card = 15409 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (11000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((250000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 10750000 250000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (224854720760148577621359209405527312512933244526520 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 10750000 11000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 11000000 ^ (5 - 1 - j) * (11000000 - p) ^ (j + 1)) = 224854720760148577621359209405527312512933244526520 :=
    theta_K_from_digits_gen 5 720720 52 10 250000 10750000 11000000 224854720760148577621359209405527312512933244526520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 11000000 1 (Nat.log2 11000000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 11000000 1 (Nat.log2 11000000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 11000000 1 (Nat.log2 11000000) = 16213405830762644368063209 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 11000000 1 (Nat.log2 11000000) = 16213405830762644650158364 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 11000000 1 (Nat.log2 11000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (11000000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (11000000 : ℝ) ≤ (logHi 1000000000000000000000000 11000000 1 (Nat.log2 11000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 10750000 250000 11000000 15409 224854720760148577621359209405527312512933244526520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (249656.262348869341557 : ℝ) ≤ ∑ p ∈ (Ico 10750000 11000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (249656.262348869341557 : ℝ) ≤
        (15409 : ℝ) * ((16213405830762644368063209 : ℝ) / (1000000000000000000000000 : ℝ))
          - (224854720760148577621359209405527312512933244526520 : ℝ) / ((720720 : ℝ) * (11000000 : ℝ) ^ 5)
          - (15409 : ℝ) * ((((250000 : ℝ) / (11000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (11000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 10750000 11000000).filter Nat.Prime, log (p : ℝ) ≤ (249656.262348883455739 : ℝ) := by
    have hcmp :
        (15409 : ℝ) * ((16213405830762644650158364 : ℝ) / (1000000000000000000000000 : ℝ))
          - (224854720760148577621359209405527312512933244526520 : ℝ) / ((720720 : ℝ) * (11000000 : ℝ) ^ 5)
          + (15409 : ℝ) * ((((250000 : ℝ) / (11000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (250000 : ℝ) / (11000000 : ℝ)))) ≤ (249656.262348883455739 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (hlow3))))
    have hc : (1001317.922657 : ℝ) ≤ ((249763.832760526639922 : ℝ) + ((251143.961187633430890 : ℝ) + ((250753.866360134857224 : ℝ) + (249656.262348869341557 : ℝ)))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (hhigh3))))
    have hc : ((249763.832760549927990 : ℝ) + ((251143.961187653171817 : ℝ) + ((250753.866360151540812 : ℝ) + (249656.262348883455739 : ℝ)))) ≤ (1001317.922658 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
