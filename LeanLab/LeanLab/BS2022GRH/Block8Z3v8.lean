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
theorem thetaBlock_8_z3v8 : (1000568.323773 : ℝ) ≤
    ∑ p ∈ (Ico 8000000 9000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 8000000 9000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000568.323774 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8000000) (b := 8200000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8200000) (b := 8400000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8400000) (b := 8600000) (c := 9000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 8600000) (b := 8800000) (c := 9000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 8000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 8000000 200000 = 12542 := by decide +kernel
  have hCfull0 : ((Ico 8000000 8200000).filter Nat.Prime).card = 12542 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (8200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 8000000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (33736868190056277808924247883351136848153617889360 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 8000000 8200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 8200000 ^ (5 - 1 - j) * (8200000 - p) ^ (j + 1)) = 33736868190056277808924247883351136848153617889360 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 8000000 8200000 33736868190056277808924247883351136848153617889360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 8200000 1 (Nat.log2 8200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 8200000 1 (Nat.log2 8200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 8200000 1 (Nat.log2 8200000) = 15919644712234481261084667 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 8200000 1 (Nat.log2 8200000) = 15919644712234481535304865 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 8200000 1 (Nat.log2 8200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (8200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (8200000 : ℝ) ≤ (logHi 1000000000000000000000000 8200000 1 (Nat.log2 8200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 8000000 200000 8200000 12542 33736868190056277808924247883351136848153617889360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (199510.207256560300099 : ℝ) ≤ ∑ p ∈ (Ico 8000000 8200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199510.207256560300099 : ℝ) ≤
        (12542 : ℝ) * ((15919644712234481261084667 : ℝ) / (1000000000000000000000000 : ℝ))
          - (33736868190056277808924247883351136848153617889360 : ℝ) / ((720720 : ℝ) * (8200000 : ℝ) ^ 5)
          - (12542 : ℝ) * ((((200000 : ℝ) / (8200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 8000000 8200000).filter Nat.Prime, log (p : ℝ) ≤ (199510.207256579163276 : ℝ) := by
    have hcmp :
        (12542 : ℝ) * ((15919644712234481535304865 : ℝ) / (1000000000000000000000000 : ℝ))
          - (33736868190056277808924247883351136848153617889360 : ℝ) / ((720720 : ℝ) * (8200000 : ℝ) ^ 5)
          + (12542 : ℝ) * ((((200000 : ℝ) / (8200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8200000 : ℝ)))) ≤ (199510.207256579163276 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 8200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 8200000 200000 = 12558 := by decide +kernel
  have hCfull1 : ((Ico 8200000 8400000).filter Nat.Prime).card = 12558 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (8400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 8200000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (38211583101343126481899101188454179183659379319120 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 8200000 8400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 8400000 ^ (5 - 1 - j) * (8400000 - p) ^ (j + 1)) = 38211583101343126481899101188454179183659379319120 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 8200000 8400000 38211583101343126481899101188454179183659379319120 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 8400000 1 (Nat.log2 8400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 8400000 1 (Nat.log2 8400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 8400000 1 (Nat.log2 8400000) = 15943742263813541755318341 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 8400000 1 (Nat.log2 8400000) = 15943742263813542037413496 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 8400000 1 (Nat.log2 8400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (8400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (8400000 : ℝ) ≤ (logHi 1000000000000000000000000 8400000 1 (Nat.log2 8400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 8200000 200000 8400000 12558 38211583101343126481899101188454179183659379319120
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (200070.593283365226124 : ℝ) ≤ ∑ p ∈ (Ico 8200000 8400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200070.593283365226124 : ℝ) ≤
        (12558 : ℝ) * ((15943742263813541755318341 : ℝ) / (1000000000000000000000000 : ℝ))
          - (38211583101343126481899101188454179183659379319120 : ℝ) / ((720720 : ℝ) * (8400000 : ℝ) ^ 5)
          - (12558 : ℝ) * ((((200000 : ℝ) / (8400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 8200000 8400000).filter Nat.Prime, log (p : ℝ) ≤ (200070.593283381172770 : ℝ) := by
    have hcmp :
        (12558 : ℝ) * ((15943742263813542037413496 : ℝ) / (1000000000000000000000000 : ℝ))
          - (38211583101343126481899101188454179183659379319120 : ℝ) / ((720720 : ℝ) * (8400000 : ℝ) ^ 5)
          + (12558 : ℝ) * ((((200000 : ℝ) / (8400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8400000 : ℝ)))) ≤ (200070.593283381172770 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 8400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 8400000 200000 = 12562 := by decide +kernel
  have hCfull2 : ((Ico 8400000 8600000).filter Nat.Prime).card = 12562 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (8600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 8400000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (42788968771115649588059361244729791122114059448880 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 8400000 8600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 8600000 ^ (5 - 1 - j) * (8600000 - p) ^ (j + 1)) = 42788968771115649588059361244729791122114059448880 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 8400000 8600000 42788968771115649588059361244729791122114059448880 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 8600000 1 (Nat.log2 8600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 8600000 1 (Nat.log2 8600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 8600000 1 (Nat.log2 8600000) = 15967272761223735872873354 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 8600000 1 (Nat.log2 8600000) = 15967272761223736154968509 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 8600000 1 (Nat.log2 8600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (8600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (8600000 : ℝ) ≤ (logHi 1000000000000000000000000 8600000 1 (Nat.log2 8600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 8400000 200000 8600000 12562 42788968771115649588059361244729791122114059448880
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (200434.131633248220297 : ℝ) ≤ ∑ p ∈ (Ico 8400000 8600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200434.131633248220297 : ℝ) ≤
        (12562 : ℝ) * ((15967272761223735872873354 : ℝ) / (1000000000000000000000000 : ℝ))
          - (42788968771115649588059361244729791122114059448880 : ℝ) / ((720720 : ℝ) * (8600000 : ℝ) ^ 5)
          - (12562 : ℝ) * ((((200000 : ℝ) / (8600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 8400000 8600000).filter Nat.Prime, log (p : ℝ) ≤ (200434.131633261742411 : ℝ) := by
    have hcmp :
        (12562 : ℝ) * ((15967272761223736154968509 : ℝ) / (1000000000000000000000000 : ℝ))
          - (42788968771115649588059361244729791122114059448880 : ℝ) / ((720720 : ℝ) * (8600000 : ℝ) ^ 5)
          + (12562 : ℝ) * ((((200000 : ℝ) / (8600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8600000 : ℝ)))) ≤ (200434.131633261742411 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 8600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 8600000 200000 = 12567 := by decide +kernel
  have hCfull3 : ((Ico 8600000 8800000).filter Nat.Prime).card = 12567 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (8800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 8600000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (48173875965045321121041045409064076641958585922440 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 8600000 8800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 8800000 ^ (5 - 1 - j) * (8800000 - p) ^ (j + 1)) = 48173875965045321121041045409064076641958585922440 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 8600000 8800000 48173875965045321121041045409064076641958585922440 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 8800000 1 (Nat.log2 8800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 8800000 1 (Nat.log2 8800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 8800000 1 (Nat.log2 8800000) = 15990262279448434612296919 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 8800000 1 (Nat.log2 8800000) = 15990262279448434894392074 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 8800000 1 (Nat.log2 8800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (8800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (8800000 : ℝ) ≤ (logHi 1000000000000000000000000 8800000 1 (Nat.log2 8800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 8600000 200000 8800000 12567 48173875965045321121041045409064076641958585922440
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (200805.696842017445956 : ℝ) ≤ ∑ p ∈ (Ico 8600000 8800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200805.696842017445956 : ℝ) ≤
        (12567 : ℝ) * ((15990262279448434612296919 : ℝ) / (1000000000000000000000000 : ℝ))
          - (48173875965045321121041045409064076641958585922440 : ℝ) / ((720720 : ℝ) * (8800000 : ℝ) ^ 5)
          - (12567 : ℝ) * ((((200000 : ℝ) / (8800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 8600000 8800000).filter Nat.Prime, log (p : ℝ) ≤ (200805.696842028956951 : ℝ) := by
    have hcmp :
        (12567 : ℝ) * ((15990262279448434894392074 : ℝ) / (1000000000000000000000000 : ℝ))
          - (48173875965045321121041045409064076641958585922440 : ℝ) / ((720720 : ℝ) * (8800000 : ℝ) ^ 5)
          + (12567 : ℝ) * ((((200000 : ℝ) / (8800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (8800000 : ℝ)))) ≤ (200805.696842028956951 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 8800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 8800000 200000 = 12483 := by decide +kernel
  have hCfull4 : ((Ico 8800000 9000000).filter Nat.Prime).card = 12483 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (9000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 8800000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (53346256697565547563996176788930417072884774916200 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 8800000 9000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 9000000 ^ (5 - 1 - j) * (9000000 - p) ^ (j + 1)) = 53346256697565547563996176788930417072884774916200 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 8800000 9000000 53346256697565547563996176788930417072884774916200 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 9000000 1 (Nat.log2 9000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 9000000 1 (Nat.log2 9000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 9000000 1 (Nat.log2 9000000) = 16012735135300493206791758 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 9000000 1 (Nat.log2 9000000) = 16012735135300493488886913 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 9000000 1 (Nat.log2 9000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (9000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (9000000 : ℝ) ≤ (logHi 1000000000000000000000000 9000000 1 (Nat.log2 9000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 8800000 200000 9000000 12483 53346256697565547563996176788930417072884774916200
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (199747.694758703655675 : ℝ) ≤ ∑ p ∈ (Ico 8800000 9000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199747.694758703655675 : ℝ) ≤
        (12483 : ℝ) * ((16012735135300493206791758 : ℝ) / (1000000000000000000000000 : ℝ))
          - (53346256697565547563996176788930417072884774916200 : ℝ) / ((720720 : ℝ) * (9000000 : ℝ) ^ 5)
          - (12483 : ℝ) * ((((200000 : ℝ) / (9000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (9000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 8800000 9000000).filter Nat.Prime, log (p : ℝ) ≤ (199747.694758713420846 : ℝ) := by
    have hcmp :
        (12483 : ℝ) * ((16012735135300493488886913 : ℝ) / (1000000000000000000000000 : ℝ))
          - (53346256697565547563996176788930417072884774916200 : ℝ) / ((720720 : ℝ) * (9000000 : ℝ) ^ 5)
          + (12483 : ℝ) * ((((200000 : ℝ) / (9000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (9000000 : ℝ)))) ≤ (199747.694758713420846 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (1000568.323773 : ℝ) ≤ ((199510.207256560300099 : ℝ) + ((200070.593283365226124 : ℝ) + ((200434.131633248220297 : ℝ) + ((200805.696842017445956 : ℝ) + (199747.694758703655675 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((199510.207256579163276 : ℝ) + ((200070.593283381172770 : ℝ) + ((200434.131633261742411 : ℝ) + ((200805.696842028956951 : ℝ) + (199747.694758713420846 : ℝ))))) ≤ (1000568.323774 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
