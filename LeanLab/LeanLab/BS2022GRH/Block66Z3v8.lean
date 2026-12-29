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
theorem thetaBlock_66_z3v8 : (1002298.103309 : ℝ) ≤
    ∑ p ∈ (Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 66000000 67000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002298.103310 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 66000000) (b := 66500000) (c := 67000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 66000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 66000000 500000 = 27886 := by decide +kernel
  have hCfull0 : ((Ico 66000000 66500000).filter Nat.Prime).card = 27886 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (66500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 66000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1483146039273888834026200500884557635480 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 66000000 66500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 66500000 ^ (5 - 1 - j) * (66500000 - p) ^ (j + 1)) = 1483146039273888834026200500884557635480 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 66000000 66500000 1483146039273888834026200500884557635480 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 66500000 1 (Nat.log2 66500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 66500000 1 (Nat.log2 66500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 66500000 1 (Nat.log2 66500000) = 18012712505626082247234126 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 66500000 1 (Nat.log2 66500000) = 18012712505626082562022470 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 66500000 1 (Nat.log2 66500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (66500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (66500000 : ℝ) ≤ (logHi 1000000000000000000000000 66500000 1 (Nat.log2 66500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 66000000 500000 66500000 27886 1483146039273888834026200500884557635480
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (502197.273066210707459 : ℝ) ≤ ∑ p ∈ (Ico 66000000 66500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (502197.273066210707459 : ℝ) ≤
        (27886 : ℝ) * ((18012712505626082247234126 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1483146039273888834026200500884557635480 : ℝ) / ((720720 : ℝ) * (66500000 : ℝ) ^ 5)
          - (27886 : ℝ) * ((((500000 : ℝ) / (66500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (66500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 66000000 66500000).filter Nat.Prime, log (p : ℝ) ≤ (502197.273066480779631 : ℝ) := by
    have hcmp :
        (27886 : ℝ) * ((18012712505626082562022470 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1483146039273888834026200500884557635480 : ℝ) / ((720720 : ℝ) * (66500000 : ℝ) ^ 5)
          + (27886 : ℝ) * ((((500000 : ℝ) / (66500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (66500000 : ℝ)))) ≤ (502197.273066480779631 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 66500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 66500000 500000 = 27758 := by decide +kernel
  have hCfull1 : ((Ico 66500000 67000000).filter Nat.Prime).card = 27758 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (67000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 66500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1509982676531161859842538205134440228440 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 66500000 67000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 67000000 ^ (5 - 1 - j) * (67000000 - p) ^ (j + 1)) = 1509982676531161859842538205134440228440 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 66500000 67000000 1509982676531161859842538205134440228440 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 67000000 1 (Nat.log2 67000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 67000000 1 (Nat.log2 67000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 67000000 1 (Nat.log2 67000000) = 18020203177355239847982155 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 67000000 1 (Nat.log2 67000000) = 18020203177355240166019450 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 67000000 1 (Nat.log2 67000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (67000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (67000000 : ℝ) ≤ (logHi 1000000000000000000000000 67000000 1 (Nat.log2 67000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 66500000 500000 67000000 27758 1509982676531161859842538205134440228440
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500100.830243104716243 : ℝ) ≤ ∑ p ∈ (Ico 66500000 67000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500100.830243104716243 : ℝ) ≤
        (27758 : ℝ) * ((18020203177355239847982155 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1509982676531161859842538205134440228440 : ℝ) / ((720720 : ℝ) * (67000000 : ℝ) ^ 5)
          - (27758 : ℝ) * ((((500000 : ℝ) / (67000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (67000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 66500000 67000000).filter Nat.Prime, log (p : ℝ) ≤ (500100.830243363652065 : ℝ) := by
    have hcmp :
        (27758 : ℝ) * ((18020203177355240166019450 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1509982676531161859842538205134440228440 : ℝ) / ((720720 : ℝ) * (67000000 : ℝ) ^ 5)
          + (27758 : ℝ) * ((((500000 : ℝ) / (67000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (67000000 : ℝ)))) ≤ (500100.830243363652065 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1002298.103309 : ℝ) ≤ ((502197.273066210707459 : ℝ) + (500100.830243104716243 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((502197.273066480779631 : ℝ) + (500100.830243363652065 : ℝ)) ≤ (1002298.103310 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
