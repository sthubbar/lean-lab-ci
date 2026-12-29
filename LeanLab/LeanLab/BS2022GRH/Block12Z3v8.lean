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
theorem thetaBlock_12_z3v8 : (999934.110439 : ℝ) ≤
    ∑ p ∈ (Ico 12000000 13000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 12000000 13000000).filter Nat.Prime, log (p : ℝ)) ≤ 999934.110440 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 12000000) (b := 12500000) (c := 13000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 12000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 12000000 500000 = 30643 := by decide +kernel
  have hCfull0 : ((Ico 12000000 12500000).filter Nat.Prime).card = 30643 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (12500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 12000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (21344611257218989188516991155265282027448791214073309048720 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 12000000 12500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 12500000 ^ (5 - 1 - j) * (12500000 - p) ^ (j + 1)) = 21344611257218989188516991155265282027448791214073309048720 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 12000000 12500000 21344611257218989188516991155265282027448791214073309048720 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 12500000 1 (Nat.log2 12500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 12500000 1 (Nat.log2 12500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 12500000 1 (Nat.log2 12500000) = 16341239202272529263785551 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 12500000 1 (Nat.log2 12500000) = 16341239202272529545880706 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 12500000 1 (Nat.log2 12500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (12500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (12500000 : ℝ) ≤ (logHi 1000000000000000000000000 12500000 1 (Nat.log2 12500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 12000000 500000 12500000 30643 21344611257218989188516991155265282027448791214073309048720
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500123.507097276409570 : ℝ) ≤ ∑ p ∈ (Ico 12000000 12500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500123.507097276409570 : ℝ) ≤
        (30643 : ℝ) * ((16341239202272529263785551 : ℝ) / (1000000000000000000000000 : ℝ))
          - (21344611257218989188516991155265282027448791214073309048720 : ℝ) / ((720720 : ℝ) * (12500000 : ℝ) ^ 5)
          - (30643 : ℝ) * ((((500000 : ℝ) / (12500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (12500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 12000000 12500000).filter Nat.Prime, log (p : ℝ) ≤ (500123.507097328715602 : ℝ) := by
    have hcmp :
        (30643 : ℝ) * ((16341239202272529545880706 : ℝ) / (1000000000000000000000000 : ℝ))
          - (21344611257218989188516991155265282027448791214073309048720 : ℝ) / ((720720 : ℝ) * (12500000 : ℝ) ^ 5)
          + (30643 : ℝ) * ((((500000 : ℝ) / (12500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (12500000 : ℝ)))) ≤ (500123.507097328715602 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 12500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 12500000 500000 = 30549 := by decide +kernel
  have hCfull1 : ((Ico 12500000 13000000).filter Nat.Prime).card = 30549 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (13000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 12500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (26956582809028434873670993474275197799142356419192581100400 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 12500000 13000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 13000000 ^ (5 - 1 - j) * (13000000 - p) ^ (j + 1)) = 26956582809028434873670993474275197799142356419192581100400 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 12500000 13000000 26956582809028434873670993474275197799142356419192581100400 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 13000000 1 (Nat.log2 13000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 13000000 1 (Nat.log2 13000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 13000000 1 (Nat.log2 13000000) = 16380459915425810560054746 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 13000000 1 (Nat.log2 13000000) = 16380459915425810842149907 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 13000000 1 (Nat.log2 13000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (13000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (13000000 : ℝ) ≤ (logHi 1000000000000000000000000 13000000 1 (Nat.log2 13000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 12500000 500000 13000000 30549 26956582809028434873670993474275197799142356419192581100400
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499810.603342513530898 : ℝ) ≤ ∑ p ∈ (Ico 12500000 13000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499810.603342513530898 : ℝ) ≤
        (30549 : ℝ) * ((16380459915425810560054746 : ℝ) / (1000000000000000000000000 : ℝ))
          - (26956582809028434873670993474275197799142356419192581100400 : ℝ) / ((720720 : ℝ) * (13000000 : ℝ) ^ 5)
          - (30549 : ℝ) * ((((500000 : ℝ) / (13000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (13000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 12500000 13000000).filter Nat.Prime, log (p : ℝ) ≤ (499810.603342551574529 : ℝ) := by
    have hcmp :
        (30549 : ℝ) * ((16380459915425810842149907 : ℝ) / (1000000000000000000000000 : ℝ))
          - (26956582809028434873670993474275197799142356419192581100400 : ℝ) / ((720720 : ℝ) * (13000000 : ℝ) ^ 5)
          + (30549 : ℝ) * ((((500000 : ℝ) / (13000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (13000000 : ℝ)))) ≤ (499810.603342551574529 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999934.110439 : ℝ) ≤ ((500123.507097276409570 : ℝ) + (499810.603342513530898 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500123.507097328715602 : ℝ) + (499810.603342551574529 : ℝ)) ≤ (999934.110440 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
