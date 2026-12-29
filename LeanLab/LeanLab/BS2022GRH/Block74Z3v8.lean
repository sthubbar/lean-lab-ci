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
theorem thetaBlock_74_z3v8 : (997853.523649 : ℝ) ≤
    ∑ p ∈ (Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ)) ≤ 997853.523650 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74000000) (b := 74500000) (c := 75000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 74000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 74000000 500000 = 27453 := by decide +kernel
  have hCfull0 : ((Ico 74000000 74500000).filter Nat.Prime).card = 27453 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (74500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 74000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2046882310576262933911105814239293839940 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 74000000 74500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 74500000 ^ (5 - 1 - j) * (74500000 - p) ^ (j + 1)) = 2046882310576262933911105814239293839940 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 74000000 74500000 2046882310576262933911105814239293839940 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 74500000 1 (Nat.log2 74500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 74500000 1 (Nat.log2 74500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 74500000 1 (Nat.log2 74500000) = 18126309683349787619040812 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 74500000 1 (Nat.log2 74500000) = 18126309683349787937930985 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 74500000 1 (Nat.log2 74500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (74500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (74500000 : ℝ) ≤ (logHi 1000000000000000000000000 74500000 1 (Nat.log2 74500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 74000000 500000 74500000 27453 2046882310576262933911105814239293839940
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (497529.386044767737806 : ℝ) ≤ ∑ p ∈ (Ico 74000000 74500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497529.386044767737806 : ℝ) ≤
        (27453 : ℝ) * ((18126309683349787619040812 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2046882310576262933911105814239293839940 : ℝ) / ((720720 : ℝ) * (74500000 : ℝ) ^ 5)
          - (27453 : ℝ) * ((((500000 : ℝ) / (74500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (74500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 74000000 74500000).filter Nat.Prime, log (p : ℝ) ≤ (497529.386044918283477 : ℝ) := by
    have hcmp :
        (27453 : ℝ) * ((18126309683349787937930985 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2046882310576262933911105814239293839940 : ℝ) / ((720720 : ℝ) * (74500000 : ℝ) ^ 5)
          + (27453 : ℝ) * ((((500000 : ℝ) / (74500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (74500000 : ℝ)))) ≤ (497529.386044918283477 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 74500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 74500000 500000 = 27597 := by decide +kernel
  have hCfull1 : ((Ico 74500000 75000000).filter Nat.Prime).card = 27597 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (75000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 74500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2103141290539354719515152311026008662660 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 74500000 75000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 75000000 ^ (5 - 1 - j) * (75000000 - p) ^ (j + 1)) = 2103141290539354719515152311026008662660 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 74500000 75000000 2103141290539354719515152311026008662660 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 75000000 1 (Nat.log2 75000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 75000000 1 (Nat.log2 75000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 75000000 1 (Nat.log2 75000000) = 18132998671500584228062380 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 75000000 1 (Nat.log2 75000000) = 18132998671500584546952553 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 75000000 1 (Nat.log2 75000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (75000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (75000000 : ℝ) ≤ (logHi 1000000000000000000000000 75000000 1 (Nat.log2 75000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 74500000 500000 75000000 27597 2103141290539354719515152311026008662660
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500324.137604805474857 : ℝ) ≤ ∑ p ∈ (Ico 74500000 75000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500324.137604805474857 : ℝ) ≤
        (27597 : ℝ) * ((18132998671500584228062380 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2103141290539354719515152311026008662660 : ℝ) / ((720720 : ℝ) * (75000000 : ℝ) ^ 5)
          - (27597 : ℝ) * ((((500000 : ℝ) / (75000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (75000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 74500000 75000000).filter Nat.Prime, log (p : ℝ) ≤ (500324.137604951826189 : ℝ) := by
    have hcmp :
        (27597 : ℝ) * ((18132998671500584546952553 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2103141290539354719515152311026008662660 : ℝ) / ((720720 : ℝ) * (75000000 : ℝ) ^ 5)
          + (27597 : ℝ) * ((((500000 : ℝ) / (75000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (75000000 : ℝ)))) ≤ (500324.137604951826189 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (997853.523649 : ℝ) ≤ ((497529.386044767737806 : ℝ) + (500324.137604805474857 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((497529.386044918283477 : ℝ) + (500324.137604951826189 : ℝ)) ≤ (997853.523650 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
