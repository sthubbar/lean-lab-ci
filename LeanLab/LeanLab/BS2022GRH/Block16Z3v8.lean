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
theorem thetaBlock_16_z3v8 : (1000183.226634 : ℝ) ≤
    ∑ p ∈ (Ico 16000000 17000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 16000000 17000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000183.226635 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 16000000) (b := 16500000) (c := 17000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 16000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 16000000 500000 = 30068 := by decide +kernel
  have hCfull0 : ((Ico 16000000 16500000).filter Nat.Prime).card = 30068 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (16500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 16000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (6683186117227475880151940753676866245266399709100640 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 16000000 16500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 16500000 ^ (5 - 1 - j) * (16500000 - p) ^ (j + 1)) = 6683186117227475880151940753676866245266399709100640 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 16000000 16500000 6683186117227475880151940753676866245266399709100640 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 16500000 1 (Nat.log2 16500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 16500000 1 (Nat.log2 16500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 16500000 1 (Nat.log2 16500000) = 16618870938870808744280335 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 16500000 1 (Nat.log2 16500000) = 16618870938870809032175266 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 16500000 1 (Nat.log2 16500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (16500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (16500000 : ℝ) ≤ (logHi 1000000000000000000000000 16500000 1 (Nat.log2 16500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 16000000 500000 16500000 30068 6683186117227475880151940753676866245266399709100640
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499236.681974560386666 : ℝ) ≤ ∑ p ∈ (Ico 16000000 16500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499236.681974560386666 : ℝ) ≤
        (30068 : ℝ) * ((16618870938870808744280335 : ℝ) / (1000000000000000000000000 : ℝ))
          - (6683186117227475880151940753676866245266399709100640 : ℝ) / ((720720 : ℝ) * (16500000 : ℝ) ^ 5)
          - (30068 : ℝ) * ((((500000 : ℝ) / (16500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (16500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 16000000 16500000).filter Nat.Prime, log (p : ℝ) ≤ (499236.681974768270619 : ℝ) := by
    have hcmp :
        (30068 : ℝ) * ((16618870938870809032175266 : ℝ) / (1000000000000000000000000 : ℝ))
          - (6683186117227475880151940753676866245266399709100640 : ℝ) / ((720720 : ℝ) * (16500000 : ℝ) ^ 5)
          + (30068 : ℝ) * ((((500000 : ℝ) / (16500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (16500000 : ℝ)))) ≤ (499236.681974768270619 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 16500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 16500000 500000 = 30116 := by decide +kernel
  have hCfull1 : ((Ico 16500000 17000000).filter Nat.Prime).card = 30116 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (17000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 16500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (7766189799873421768612922581594566913513782028118880 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 16500000 17000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 17000000 ^ (5 - 1 - j) * (17000000 - p) ^ (j + 1)) = 7766189799873421768612922581594566913513782028118880 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 16500000 17000000 7766189799873421768612922581594566913513782028118880 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 17000000 1 (Nat.log2 17000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 17000000 1 (Nat.log2 17000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 17000000 1 (Nat.log2 17000000) = 16648723902020489892072253 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 17000000 1 (Nat.log2 17000000) = 16648723902020490186432414 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 17000000 1 (Nat.log2 17000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (17000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (17000000 : ℝ) ≤ (logHi 1000000000000000000000000 17000000 1 (Nat.log2 17000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 16500000 500000 17000000 30116 7766189799873421768612922581594566913513782028118880
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500946.544659487135810 : ℝ) ≤ ∑ p ∈ (Ico 16500000 17000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500946.544659487135810 : ℝ) ≤
        (30116 : ℝ) * ((16648723902020489892072253 : ℝ) / (1000000000000000000000000 : ℝ))
          - (7766189799873421768612922581594566913513782028118880 : ℝ) / ((720720 : ℝ) * (17000000 : ℝ) ^ 5)
          - (30116 : ℝ) * ((((500000 : ℝ) / (17000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (17000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 16500000 17000000).filter Nat.Prime, log (p : ℝ) ≤ (500946.544659655932767 : ℝ) := by
    have hcmp :
        (30116 : ℝ) * ((16648723902020490186432414 : ℝ) / (1000000000000000000000000 : ℝ))
          - (7766189799873421768612922581594566913513782028118880 : ℝ) / ((720720 : ℝ) * (17000000 : ℝ) ^ 5)
          + (30116 : ℝ) * ((((500000 : ℝ) / (17000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (17000000 : ℝ)))) ≤ (500946.544659655932767 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000183.226634 : ℝ) ≤ ((499236.681974560386666 : ℝ) + (500946.544659487135810 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499236.681974768270619 : ℝ) + (500946.544659655932767 : ℝ)) ≤ (1000183.226635 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
