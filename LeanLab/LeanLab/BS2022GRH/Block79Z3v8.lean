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
theorem thetaBlock_79_z3v8 : (999391.074327 : ℝ) ≤
    ∑ p ∈ (Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ)) ≤ 999391.074328 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79000000) (b := 79500000) (c := 80000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 79000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 79000000 500000 = 27504 := by decide +kernel
  have hCfull0 : ((Ico 79000000 79500000).filter Nat.Prime).card = 27504 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (79500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 79000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2497156434694357158543939758107173625920 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 79000000 79500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 79500000 ^ (5 - 1 - j) * (79500000 - p) ^ (j + 1)) = 2497156434694357158543939758107173625920 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 79000000 79500000 2497156434694357158543939758107173625920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 79500000 1 (Nat.log2 79500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 79500000 1 (Nat.log2 79500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 79500000 1 (Nat.log2 79500000) = 18191267579624560003588096 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 79500000 1 (Nat.log2 79500000) = 18191267579624560322478269 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 79500000 1 (Nat.log2 79500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (79500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (79500000 : ℝ) ≤ (logHi 1000000000000000000000000 79500000 1 (Nat.log2 79500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 79000000 500000 79500000 27504 2497156434694357158543939758107173625920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500245.885258866582882 : ℝ) ≤ ∑ p ∈ (Ico 79000000 79500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500245.885258866582882 : ℝ) ≤
        (27504 : ℝ) * ((18191267579624560003588096 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2497156434694357158543939758107173625920 : ℝ) / ((720720 : ℝ) * (79500000 : ℝ) ^ 5)
          - (27504 : ℝ) * ((((500000 : ℝ) / (79500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (79500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 79000000 79500000).filter Nat.Prime, log (p : ℝ) ≤ (500245.885258975537398 : ℝ) := by
    have hcmp :
        (27504 : ℝ) * ((18191267579624560322478269 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2497156434694357158543939758107173625920 : ℝ) / ((720720 : ℝ) * (79500000 : ℝ) ^ 5)
          + (27504 : ℝ) * ((((500000 : ℝ) / (79500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (79500000 : ℝ)))) ≤ (500245.885258975537398 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 79500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 79500000 500000 = 27434 := by decide +kernel
  have hCfull1 : ((Ico 79500000 80000000).filter Nat.Prime).card = 27434 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (80000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 79500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2540145495328772559408915067178886560520 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 79500000 80000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 80000000 ^ (5 - 1 - j) * (80000000 - p) ^ (j + 1)) = 2540145495328772559408915067178886560520 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 79500000 80000000 2540145495328772559408915067178886560520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 80000000 1 (Nat.log2 80000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 80000000 1 (Nat.log2 80000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 80000000 1 (Nat.log2 80000000) = 18197537192638155399735300 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 80000000 1 (Nat.log2 80000000) = 18197537192638155718625473 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 80000000 1 (Nat.log2 80000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (80000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (80000000 : ℝ) ≤ (logHi 1000000000000000000000000 80000000 1 (Nat.log2 80000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 79500000 500000 80000000 27434 2540145495328772559408915067178886560520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499145.189068387381013 : ℝ) ≤ ∑ p ∈ (Ico 79500000 80000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499145.189068387381013 : ℝ) ≤
        (27434 : ℝ) * ((18197537192638155399735300 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2540145495328772559408915067178886560520 : ℝ) / ((720720 : ℝ) * (80000000 : ℝ) ^ 5)
          - (27434 : ℝ) * ((((500000 : ℝ) / (80000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (80000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 79500000 80000000).filter Nat.Prime, log (p : ℝ) ≤ (499145.189068492700359 : ℝ) := by
    have hcmp :
        (27434 : ℝ) * ((18197537192638155718625473 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2540145495328772559408915067178886560520 : ℝ) / ((720720 : ℝ) * (80000000 : ℝ) ^ 5)
          + (27434 : ℝ) * ((((500000 : ℝ) / (80000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (80000000 : ℝ)))) ≤ (499145.189068492700359 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999391.074327 : ℝ) ≤ ((500245.885258866582882 : ℝ) + (499145.189068387381013 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500245.885258975537398 : ℝ) + (499145.189068492700359 : ℝ)) ≤ (999391.074328 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
