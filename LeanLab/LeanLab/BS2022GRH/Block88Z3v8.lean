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
theorem thetaBlock_88_z3v8 : (1001532.131813 : ℝ) ≤
    ∑ p ∈ (Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 88000000 89000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001532.131814 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 88000000) (b := 88500000) (c := 89000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 88000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 88000000 500000 = 27400 := by decide +kernel
  have hCfull0 : ((Ico 88000000 88500000).filter Nat.Prime).card = 27400 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (88500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 88000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3438007744904042922411464335289184165600 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 88000000 88500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 88500000 ^ (5 - 1 - j) * (88500000 - p) ^ (j + 1)) = 3438007744904042922411464335289184165600 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 88000000 88500000 3438007744904042922411464335289184165600 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 88500000 1 (Nat.log2 88500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 88500000 1 (Nat.log2 88500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 88500000 1 (Nat.log2 88500000) = 18298513109978157620059675 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 88500000 1 (Nat.log2 88500000) = 18298513109978157938949848 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 88500000 1 (Nat.log2 88500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (88500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (88500000 : ℝ) ≤ (logHi 1000000000000000000000000 88500000 1 (Nat.log2 88500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 88000000 500000 88500000 27400 3438007744904042922411464335289184165600
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (501301.497254176386998 : ℝ) ≤ ∑ p ∈ (Ico 88000000 88500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501301.497254176386998 : ℝ) ≤
        (27400 : ℝ) * ((18298513109978157620059675 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3438007744904042922411464335289184165600 : ℝ) / ((720720 : ℝ) * (88500000 : ℝ) ^ 5)
          - (27400 : ℝ) * ((((500000 : ℝ) / (88500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (88500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 88000000 88500000).filter Nat.Prime, log (p : ℝ) ≤ (501301.497254239841820 : ℝ) := by
    have hcmp :
        (27400 : ℝ) * ((18298513109978157938949848 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3438007744904042922411464335289184165600 : ℝ) / ((720720 : ℝ) * (88500000 : ℝ) ^ 5)
          + (27400 : ℝ) * ((((500000 : ℝ) / (88500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (88500000 : ℝ)))) ≤ (501301.497254239841820 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 88500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 88500000 500000 = 27333 := by decide +kernel
  have hCfull1 : ((Ico 88500000 89000000).filter Nat.Prime).card = 27333 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (89000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 88500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3464427085360672759975532236484690296740 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 88500000 89000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 89000000 ^ (5 - 1 - j) * (89000000 - p) ^ (j + 1)) = 3464427085360672759975532236484690296740 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 88500000 89000000 3464427085360672759975532236484690296740 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 89000000 1 (Nat.log2 89000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 89000000 1 (Nat.log2 89000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 89000000 1 (Nat.log2 89000000) = 18304146927696413625783430 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 89000000 1 (Nat.log2 89000000) = 18304146927696413944673603 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 89000000 1 (Nat.log2 89000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (89000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (89000000 : ℝ) ≤ (logHi 1000000000000000000000000 89000000 1 (Nat.log2 89000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 88500000 500000 89000000 27333 3464427085360672759975532236484690296740
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500230.634559056626667 : ℝ) ≤ ∑ p ∈ (Ico 88500000 89000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500230.634559056626667 : ℝ) ≤
        (27333 : ℝ) * ((18304146927696413625783430 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3464427085360672759975532236484690296740 : ℝ) / ((720720 : ℝ) * (89000000 : ℝ) ^ 5)
          - (27333 : ℝ) * ((((500000 : ℝ) / (89000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (89000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 88500000 89000000).filter Nat.Prime, log (p : ℝ) ≤ (500230.634559118166390 : ℝ) := by
    have hcmp :
        (27333 : ℝ) * ((18304146927696413944673603 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3464427085360672759975532236484690296740 : ℝ) / ((720720 : ℝ) * (89000000 : ℝ) ^ 5)
          + (27333 : ℝ) * ((((500000 : ℝ) / (89000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (89000000 : ℝ)))) ≤ (500230.634559118166390 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1001532.131813 : ℝ) ≤ ((501301.497254176386998 : ℝ) + (500230.634559056626667 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((501301.497254239841820 : ℝ) + (500230.634559118166390 : ℝ)) ≤ (1001532.131814 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
