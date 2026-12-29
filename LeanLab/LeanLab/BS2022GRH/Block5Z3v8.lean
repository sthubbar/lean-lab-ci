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
theorem thetaBlock_5_z3v8 : (998412.705197 : ℝ) ≤
    ∑ p ∈ (Ico 5000000 6000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 5000000 6000000).filter Nat.Prime, log (p : ℝ)) ≤ 998412.705198 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5000000) (b := 5200000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5200000) (b := 5400000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5400000) (b := 5600000) (c := 6000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 5600000) (b := 5800000) (c := 6000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 5000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 5000000 200000 = 12894 := by decide +kernel
  have hCfull0 : ((Ico 5000000 5200000).filter Nat.Prime).card = 12894 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (5200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 5000000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (18619978553044666084274573587736144542507065610653402240 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 5000000 5200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 5200000 ^ (5 - 1 - j) * (5200000 - p) ^ (j + 1)) = 18619978553044666084274573587736144542507065610653402240 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 5000000 5200000 18619978553044666084274573587736144542507065610653402240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 5200000 1 (Nat.log2 5200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 5200000 1 (Nat.log2 5200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 5200000 1 (Nat.log2 5200000) = 15464169183551655507049779 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 5200000 1 (Nat.log2 5200000) = 15464169183551655776879928 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 5200000 1 (Nat.log2 5200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (5200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (5200000 : ℝ) ≤ (logHi 1000000000000000000000000 5200000 1 (Nat.log2 5200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 5000000 200000 5200000 12894 18619978553044666084274573587736144542507065610653402240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (199143.699357310877222 : ℝ) ≤ ∑ p ∈ (Ico 5000000 5200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199143.699357310877222 : ℝ) ≤
        (12894 : ℝ) * ((15464169183551655507049779 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18619978553044666084274573587736144542507065610653402240 : ℝ) / ((720720 : ℝ) * (5200000 : ℝ) ^ 5)
          - (12894 : ℝ) * ((((200000 : ℝ) / (5200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 5000000 5200000).filter Nat.Prime, log (p : ℝ) ≤ (199143.699357326934369 : ℝ) := by
    have hcmp :
        (12894 : ℝ) * ((15464169183551655776879928 : ℝ) / (1000000000000000000000000 : ℝ))
          - (18619978553044666084274573587736144542507065610653402240 : ℝ) / ((720720 : ℝ) * (5200000 : ℝ) ^ 5)
          + (12894 : ℝ) * ((((200000 : ℝ) / (5200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5200000 : ℝ)))) ≤ (199143.699357326934369 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 5200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 5200000 200000 = 12955 := by decide +kernel
  have hCfull1 : ((Ico 5200000 5400000).filter Nat.Prime).card = 12955 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (5400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 5200000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (23492836348103440990435746081141722496666322297043247600 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 5200000 5400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 5400000 ^ (5 - 1 - j) * (5400000 - p) ^ (j + 1)) = 23492836348103440990435746081141722496666322297043247600 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 5200000 5400000 23492836348103440990435746081141722496666322297043247600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 5400000 1 (Nat.log2 5400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 5400000 1 (Nat.log2 5400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 5400000 1 (Nat.log2 5400000) = 15501909511534502535764794 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 5400000 1 (Nat.log2 5400000) = 15501909511534502805594943 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 5400000 1 (Nat.log2 5400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (5400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (5400000 : ℝ) ≤ (logHi 1000000000000000000000000 5400000 1 (Nat.log2 5400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 5200000 200000 5400000 12955 23492836348103440990435746081141722496666322297043247600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (200583.786162521443609 : ℝ) ≤ ∑ p ∈ (Ico 5200000 5400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200583.786162521443609 : ℝ) ≤
        (12955 : ℝ) * ((15501909511534502535764794 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23492836348103440990435746081141722496666322297043247600 : ℝ) / ((720720 : ℝ) * (5400000 : ℝ) ^ 5)
          - (12955 : ℝ) * ((((200000 : ℝ) / (5400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 5200000 5400000).filter Nat.Prime, log (p : ℝ) ≤ (200583.786162533355624 : ℝ) := by
    have hcmp :
        (12955 : ℝ) * ((15501909511534502805594943 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23492836348103440990435746081141722496666322297043247600 : ℝ) / ((720720 : ℝ) * (5400000 : ℝ) ^ 5)
          + (12955 : ℝ) * ((((200000 : ℝ) / (5400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5400000 : ℝ)))) ≤ (200583.786162533355624 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 5400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 5400000 200000 = 12840 := by decide +kernel
  have hCfull2 : ((Ico 5400000 5600000).filter Nat.Prime).card = 12840 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (5600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 5400000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (28889839029308580726495462075249581911614118650302178720 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 5400000 5600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 5600000 ^ (5 - 1 - j) * (5600000 - p) ^ (j + 1)) = 28889839029308580726495462075249581911614118650302178720 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 5400000 5600000 28889839029308580726495462075249581911614118650302178720 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 5600000 1 (Nat.log2 5600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 5600000 1 (Nat.log2 5600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 5600000 1 (Nat.log2 5600000) = 15538277155705377385518876 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 5600000 1 (Nat.log2 5600000) = 15538277155705377655349025 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 5600000 1 (Nat.log2 5600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (5600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (5600000 : ℝ) ≤ (logHi 1000000000000000000000000 5600000 1 (Nat.log2 5600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 5400000 200000 5600000 12840 28889839029308580726495462075249581911614118650302178720
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (199279.385509913234515 : ℝ) ≤ ∑ p ∈ (Ico 5400000 5600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199279.385509913234515 : ℝ) ≤
        (12840 : ℝ) * ((15538277155705377385518876 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28889839029308580726495462075249581911614118650302178720 : ℝ) / ((720720 : ℝ) * (5600000 : ℝ) ^ 5)
          - (12840 : ℝ) * ((((200000 : ℝ) / (5600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 5400000 5600000).filter Nat.Prime, log (p : ℝ) ≤ (199279.385509922049180 : ℝ) := by
    have hcmp :
        (12840 : ℝ) * ((15538277155705377655349025 : ℝ) / (1000000000000000000000000 : ℝ))
          - (28889839029308580726495462075249581911614118650302178720 : ℝ) / ((720720 : ℝ) * (5600000 : ℝ) ^ 5)
          + (12840 : ℝ) * ((((200000 : ℝ) / (5600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5600000 : ℝ)))) ≤ (199279.385509922049180 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 5600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 5600000 200000 = 12791 := by decide +kernel
  have hCfull3 : ((Ico 5600000 5800000).filter Nat.Prime).card = 12791 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (5800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 5600000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (35508734077190720337810808359045783594239744242464024240 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 5600000 5800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 5800000 ^ (5 - 1 - j) * (5800000 - p) ^ (j + 1)) = 35508734077190720337810808359045783594239744242464024240 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 5600000 5800000 35508734077190720337810808359045783594239744242464024240 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 5800000 1 (Nat.log2 5800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 5800000 1 (Nat.log2 5800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 5800000 1 (Nat.log2 5800000) = 15573368475516647488762330 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 5800000 1 (Nat.log2 5800000) = 15573368475516647758592479 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 5800000 1 (Nat.log2 5800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (5800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (5800000 : ℝ) ≤ (logHi 1000000000000000000000000 5800000 1 (Nat.log2 5800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 5600000 200000 5800000 12791 35508734077190720337810808359045783594239744242464024240
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (198975.818620140426855 : ℝ) ≤ ∑ p ∈ (Ico 5600000 5800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (198975.818620140426855 : ℝ) ≤
        (12791 : ℝ) * ((15573368475516647488762330 : ℝ) / (1000000000000000000000000 : ℝ))
          - (35508734077190720337810808359045783594239744242464024240 : ℝ) / ((720720 : ℝ) * (5800000 : ℝ) ^ 5)
          - (12791 : ℝ) * ((((200000 : ℝ) / (5800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 5600000 5800000).filter Nat.Prime, log (p : ℝ) ≤ (198975.818620147050955 : ℝ) := by
    have hcmp :
        (12791 : ℝ) * ((15573368475516647758592479 : ℝ) / (1000000000000000000000000 : ℝ))
          - (35508734077190720337810808359045783594239744242464024240 : ℝ) / ((720720 : ℝ) * (5800000 : ℝ) ^ 5)
          + (12791 : ℝ) * ((((200000 : ℝ) / (5800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (5800000 : ℝ)))) ≤ (198975.818620147050955 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 5800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 5800000 200000 = 12856 := by decide +kernel
  have hCfull4 : ((Ico 5800000 6000000).filter Nat.Prime).card = 12856 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 52, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (6000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(52 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 5800000 200000) >>> r) &&& rep 52 10) % (2 ^ 52 - 1) ^ 6) /
            (2 ^ 52 - 1) ^ u) % (2 ^ 52 - 1) : ℕ) : ℤ)) = (43790606285405678370590876555997857083948767706612322400 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 5800000 6000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 6000000 ^ (5 - 1 - j) * (6000000 - p) ^ (j + 1)) = 43790606285405678370590876555997857083948767706612322400 :=
    theta_K_from_digits_gen 5 720720 52 10 200000 5800000 6000000 43790606285405678370590876555997857083948767706612322400 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 6000000 1 (Nat.log2 6000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 6000000 1 (Nat.log2 6000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 6000000 1 (Nat.log2 6000000) = 15607270027192328836992292 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 6000000 1 (Nat.log2 6000000) = 15607270027192329106822441 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 6000000 1 (Nat.log2 6000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (6000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (6000000 : ℝ) ≤ (logHi 1000000000000000000000000 6000000 1 (Nat.log2 6000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 5800000 200000 6000000 12856 43790606285405678370590876555997857083948767706612322400
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (200430.015547983797007 : ℝ) ≤ ∑ p ∈ (Ico 5800000 6000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200430.015547983797007 : ℝ) ≤
        (12856 : ℝ) * ((15607270027192328836992292 : ℝ) / (1000000000000000000000000 : ℝ))
          - (43790606285405678370590876555997857083948767706612322400 : ℝ) / ((720720 : ℝ) * (6000000 : ℝ) ^ 5)
          - (12856 : ℝ) * ((((200000 : ℝ) / (6000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (6000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 5800000 6000000).filter Nat.Prime, log (p : ℝ) ≤ (200430.015547988868039 : ℝ) := by
    have hcmp :
        (12856 : ℝ) * ((15607270027192329106822441 : ℝ) / (1000000000000000000000000 : ℝ))
          - (43790606285405678370590876555997857083948767706612322400 : ℝ) / ((720720 : ℝ) * (6000000 : ℝ) ^ 5)
          + (12856 : ℝ) * ((((200000 : ℝ) / (6000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (6000000 : ℝ)))) ≤ (200430.015547988868039 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (998412.705197 : ℝ) ≤ ((199143.699357310877222 : ℝ) + ((200583.786162521443609 : ℝ) + ((199279.385509913234515 : ℝ) + ((198975.818620140426855 : ℝ) + (200430.015547983797007 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((199143.699357326934369 : ℝ) + ((200583.786162533355624 : ℝ) + ((199279.385509922049180 : ℝ) + ((198975.818620147050955 : ℝ) + (200430.015547988868039 : ℝ))))) ≤ (998412.705198 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
