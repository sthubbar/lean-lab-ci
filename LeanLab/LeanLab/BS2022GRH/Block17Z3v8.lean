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
theorem thetaBlock_17_z3v8 : (1001538.721166 : ℝ) ≤
    ∑ p ∈ (Ico 17000000 18000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 17000000 18000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001538.721167 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17000000) (b := 17200000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17200000) (b := 17400000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17400000) (b := 17600000) (c := 18000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 17600000) (b := 17800000) (c := 18000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 17000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 17000000 200000 = 11944 := by decide +kernel
  have hCfull0 : ((Ico 17000000 17200000).filter Nat.Prime).card = 11944 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (17200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 17000000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (76157237168725549751540794736653303802840256 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 17000000 17200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 17200000 ^ (5 - 1 - j) * (17200000 - p) ^ (j + 1)) = 76157237168725549751540794736653303802840256 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 17000000 17200000 76157237168725549751540794736653303802840256 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 17200000 1 (Nat.log2 17200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 17200000 1 (Nat.log2 17200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 17200000 1 (Nat.log2 17200000) = 16660419941783681170112035 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 17200000 1 (Nat.log2 17200000) = 16660419941783681464472196 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 17200000 1 (Nat.log2 17200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (17200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (17200000 : ℝ) ≤ (logHi 1000000000000000000000000 17200000 1 (Nat.log2 17200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 17000000 200000 17200000 11944 76157237168725549751540794736653303802840256
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (198921.861399899206474 : ℝ) ≤ ∑ p ∈ (Ico 17000000 17200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (198921.861399899206474 : ℝ) ≤
        (11944 : ℝ) * ((16660419941783681170112035 : ℝ) / (1000000000000000000000000 : ℝ))
          - (76157237168725549751540794736653303802840256 : ℝ) / ((720720 : ℝ) * (17200000 : ℝ) ^ 5)
          - (11944 : ℝ) * ((((200000 : ℝ) / (17200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 17000000 17200000).filter Nat.Prime, log (p : ℝ) ≤ (198921.861399909166735 : ℝ) := by
    have hcmp :
        (11944 : ℝ) * ((16660419941783681464472196 : ℝ) / (1000000000000000000000000 : ℝ))
          - (76157237168725549751540794736653303802840256 : ℝ) / ((720720 : ℝ) * (17200000 : ℝ) ^ 5)
          + (11944 : ℝ) * ((((200000 : ℝ) / (17200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17200000 : ℝ)))) ≤ (198921.861399909166735 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 17200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 17200000 200000 = 12065 := by decide +kernel
  have hCfull1 : ((Ico 17200000 17400000).filter Nat.Prime).card = 12065 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (17400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 17200000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (80021237411678543409865812882379933608621072 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 17200000 17400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 17400000 ^ (5 - 1 - j) * (17400000 - p) ^ (j + 1)) = 80021237411678543409865812882379933608621072 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 17200000 17400000 80021237411678543409865812882379933608621072 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig1
  have hreg1 : redOK 17400000 1 (Nat.log2 17400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 17400000 1 (Nat.log2 17400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 17400000 1 (Nat.log2 17400000) = 16671980764184757155800476 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 17400000 1 (Nat.log2 17400000) = 16671980764184757450160637 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 17400000 1 (Nat.log2 17400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (17400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (17400000 : ℝ) ≤ (logHi 1000000000000000000000000 17400000 1 (Nat.log2 17400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 17200000 200000 17400000 12065 80021237411678543409865812882379933608621072
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (201077.834583716684941 : ℝ) ≤ ∑ p ∈ (Ico 17200000 17400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (201077.834583716684941 : ℝ) ≤
        (12065 : ℝ) * ((16671980764184757155800476 : ℝ) / (1000000000000000000000000 : ℝ))
          - (80021237411678543409865812882379933608621072 : ℝ) / ((720720 : ℝ) * (17400000 : ℝ) ^ 5)
          - (12065 : ℝ) * ((((200000 : ℝ) / (17400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 17200000 17400000).filter Nat.Prime, log (p : ℝ) ≤ (201077.834583726070838 : ℝ) := by
    have hcmp :
        (12065 : ℝ) * ((16671980764184757450160637 : ℝ) / (1000000000000000000000000 : ℝ))
          - (80021237411678543409865812882379933608621072 : ℝ) / ((720720 : ℝ) * (17400000 : ℝ) ^ 5)
          + (12065 : ℝ) * ((((200000 : ℝ) / (17400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17400000 : ℝ)))) ≤ (201077.834583726070838 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 17400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 17400000 200000 = 12084 := by decide +kernel
  have hCfull2 : ((Ico 17400000 17600000).filter Nat.Prime).card = 12084 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (17600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 17400000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (84047299210198000188110461230129311221447776 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 17400000 17600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 17600000 ^ (5 - 1 - j) * (17600000 - p) ^ (j + 1)) = 84047299210198000188110461230129311221447776 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 17400000 17600000 84047299210198000188110461230129311221447776 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig2
  have hreg2 : redOK 17600000 1 (Nat.log2 17600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 17600000 1 (Nat.log2 17600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 17600000 1 (Nat.log2 17600000) = 16683409460008379909535600 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 17600000 1 (Nat.log2 17600000) = 16683409460008380203895761 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 17600000 1 (Nat.log2 17600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (17600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (17600000 : ℝ) ≤ (logHi 1000000000000000000000000 17600000 1 (Nat.log2 17600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 17400000 200000 17600000 12084 84047299210198000188110461230129311221447776
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (201533.265118306678834 : ℝ) ≤ ∑ p ∈ (Ico 17400000 17600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (201533.265118306678834 : ℝ) ≤
        (12084 : ℝ) * ((16683409460008379909535600 : ℝ) / (1000000000000000000000000 : ℝ))
          - (84047299210198000188110461230129311221447776 : ℝ) / ((720720 : ℝ) * (17600000 : ℝ) ^ 5)
          - (12084 : ℝ) * ((((200000 : ℝ) / (17600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 17400000 17600000).filter Nat.Prime, log (p : ℝ) ≤ (201533.265118315455568 : ℝ) := by
    have hcmp :
        (12084 : ℝ) * ((16683409460008380203895761 : ℝ) / (1000000000000000000000000 : ℝ))
          - (84047299210198000188110461230129311221447776 : ℝ) / ((720720 : ℝ) * (17600000 : ℝ) ^ 5)
          + (12084 : ℝ) * ((((200000 : ℝ) / (17600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17600000 : ℝ)))) ≤ (201533.265118315455568 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 17600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 17600000 200000 = 11937 := by decide +kernel
  have hCfull3 : ((Ico 17600000 17800000).filter Nat.Prime).card = 11937 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (17800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 17600000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (86453412597950458513289848526810238595828176 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 17600000 17800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 17800000 ^ (5 - 1 - j) * (17800000 - p) ^ (j + 1)) = 86453412597950458513289848526810238595828176 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 17600000 17800000 86453412597950458513289848526810238595828176 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig3
  have hreg3 : redOK 17800000 1 (Nat.log2 17800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 17800000 1 (Nat.log2 17800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 17800000 1 (Nat.log2 17800000) = 16694709015262313275539774 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 17800000 1 (Nat.log2 17800000) = 16694709015262313569899935 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 17800000 1 (Nat.log2 17800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (17800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (17800000 : ℝ) ≤ (logHi 1000000000000000000000000 17800000 1 (Nat.log2 17800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 17600000 200000 17800000 11937 86453412597950458513289848526810238595828176
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (199217.611683924653404 : ℝ) ≤ ∑ p ∈ (Ico 17600000 17800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199217.611683924653404 : ℝ) ≤
        (11937 : ℝ) * ((16694709015262313275539774 : ℝ) / (1000000000000000000000000 : ℝ))
          - (86453412597950458513289848526810238595828176 : ℝ) / ((720720 : ℝ) * (17800000 : ℝ) ^ 5)
          - (11937 : ℝ) * ((((200000 : ℝ) / (17800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 17600000 17800000).filter Nat.Prime, log (p : ℝ) ≤ (199217.611683932754238 : ℝ) := by
    have hcmp :
        (11937 : ℝ) * ((16694709015262313569899935 : ℝ) / (1000000000000000000000000 : ℝ))
          - (86453412597950458513289848526810238595828176 : ℝ) / ((720720 : ℝ) * (17800000 : ℝ) ^ 5)
          + (11937 : ℝ) * ((((200000 : ℝ) / (17800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (17800000 : ℝ)))) ≤ (199217.611683932754238 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 17800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 17800000 200000 = 12023 := by decide +kernel
  have hCfull4 : ((Ico 17800000 18000000).filter Nat.Prime).card = 12023 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (18000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 17800000 200000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (90800906865364958575528055501932674920012496 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 17800000 18000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 18000000 ^ (5 - 1 - j) * (18000000 - p) ^ (j + 1)) = 90800906865364958575528055501932674920012496 :=
    theta_K_from_digits_gen 5 720720 64 12 200000 17800000 18000000 90800906865364958575528055501932674920012496 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig4
  have hreg4 : redOK 18000000 1 (Nat.log2 18000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 18000000 1 (Nat.log2 18000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 18000000 1 (Nat.log2 18000000) = 16705882315860438504030439 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 18000000 1 (Nat.log2 18000000) = 16705882315860438798390600 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 18000000 1 (Nat.log2 18000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (18000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (18000000 : ℝ) ≤ (logHi 1000000000000000000000000 18000000 1 (Nat.log2 18000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 17800000 200000 18000000 12023 90800906865364958575528055501932674920012496
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (200788.148381081710049 : ℝ) ≤ ∑ p ∈ (Ico 17800000 18000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200788.148381081710049 : ℝ) ≤
        (12023 : ℝ) * ((16705882315860438504030439 : ℝ) / (1000000000000000000000000 : ℝ))
          - (90800906865364958575528055501932674920012496 : ℝ) / ((720720 : ℝ) * (18000000 : ℝ) ^ 5)
          - (12023 : ℝ) * ((((200000 : ℝ) / (18000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (18000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 17800000 18000000).filter Nat.Prime, log (p : ℝ) ≤ (200788.148381089339453 : ℝ) := by
    have hcmp :
        (12023 : ℝ) * ((16705882315860438798390600 : ℝ) / (1000000000000000000000000 : ℝ))
          - (90800906865364958575528055501932674920012496 : ℝ) / ((720720 : ℝ) * (18000000 : ℝ) ^ 5)
          + (12023 : ℝ) * ((((200000 : ℝ) / (18000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (18000000 : ℝ)))) ≤ (200788.148381089339453 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (1001538.721166 : ℝ) ≤ ((198921.861399899206474 : ℝ) + ((201077.834583716684941 : ℝ) + ((201533.265118306678834 : ℝ) + ((199217.611683924653404 : ℝ) + (200788.148381081710049 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((198921.861399909166735 : ℝ) + ((201077.834583726070838 : ℝ) + ((201533.265118315455568 : ℝ) + ((199217.611683932754238 : ℝ) + (200788.148381089339453 : ℝ))))) ≤ (1001538.721167 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
