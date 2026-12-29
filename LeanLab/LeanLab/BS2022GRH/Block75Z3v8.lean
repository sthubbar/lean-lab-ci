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
theorem thetaBlock_75_z3v8 : (1003249.108599 : ℝ) ≤
    ∑ p ∈ (Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003249.108600 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75000000) (b := 75500000) (c := 76000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 75000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 75000000 500000 = 27672 := by decide +kernel
  have hCfull0 : ((Ico 75000000 75500000).filter Nat.Prime).card = 27672 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (75500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 75000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2147533286416403577641022672883575651360 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 75000000 75500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 75500000 ^ (5 - 1 - j) * (75500000 - p) ^ (j + 1)) = 2147533286416403577641022672883575651360 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 75000000 75500000 2147533286416403577641022672883575651360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 75500000 1 (Nat.log2 75500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 75500000 1 (Nat.log2 75500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 75500000 1 (Nat.log2 75500000) = 18139643214219252806844618 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 75500000 1 (Nat.log2 75500000) = 18139643214219253125734791 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 75500000 1 (Nat.log2 75500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (75500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (75500000 : ℝ) ≤ (logHi 1000000000000000000000000 75500000 1 (Nat.log2 75500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 75000000 500000 75500000 27672 2147533286416403577641022672883575651360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (501868.503605702159119 : ℝ) ≤ ∑ p ∈ (Ico 75000000 75500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501868.503605702159119 : ℝ) ≤
        (27672 : ℝ) * ((18139643214219252806844618 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2147533286416403577641022672883575651360 : ℝ) / ((720720 : ℝ) * (75500000 : ℝ) ^ 5)
          - (27672 : ℝ) * ((((500000 : ℝ) / (75500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (75500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 75000000 75500000).filter Nat.Prime, log (p : ℝ) ≤ (501868.503605844106863 : ℝ) := by
    have hcmp :
        (27672 : ℝ) * ((18139643214219253125734791 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2147533286416403577641022672883575651360 : ℝ) / ((720720 : ℝ) * (75500000 : ℝ) ^ 5)
          + (27672 : ℝ) * ((((500000 : ℝ) / (75500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (75500000 : ℝ)))) ≤ (501868.503605844106863 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 75500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 75500000 500000 = 27635 := by decide +kernel
  have hCfull1 : ((Ico 75500000 76000000).filter Nat.Prime).card = 27635 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (76000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 75500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2184351958599471490229374336807267122300 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 75500000 76000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 76000000 ^ (5 - 1 - j) * (76000000 - p) ^ (j + 1)) = 2184351958599471490229374336807267122300 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 75500000 76000000 2184351958599471490229374336807267122300 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 76000000 1 (Nat.log2 76000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 76000000 1 (Nat.log2 76000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 76000000 1 (Nat.log2 76000000) = 18146243898250604866309106 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 76000000 1 (Nat.log2 76000000) = 18146243898250605185199279 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 76000000 1 (Nat.log2 76000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (76000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (76000000 : ℝ) ≤ (logHi 1000000000000000000000000 76000000 1 (Nat.log2 76000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 75500000 500000 76000000 27635 2184351958599471490229374336807267122300
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (501380.604993364623132 : ℝ) ≤ ∑ p ∈ (Ico 75500000 76000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501380.604993364623132 : ℝ) ≤
        (27635 : ℝ) * ((18146243898250604866309106 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2184351958599471490229374336807267122300 : ℝ) / ((720720 : ℝ) * (76000000 : ℝ) ^ 5)
          - (27635 : ℝ) * ((((500000 : ℝ) / (76000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (76000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 75500000 76000000).filter Nat.Prime, log (p : ℝ) ≤ (501380.604993501773214 : ℝ) := by
    have hcmp :
        (27635 : ℝ) * ((18146243898250605185199279 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2184351958599471490229374336807267122300 : ℝ) / ((720720 : ℝ) * (76000000 : ℝ) ^ 5)
          + (27635 : ℝ) * ((((500000 : ℝ) / (76000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (76000000 : ℝ)))) ≤ (501380.604993501773214 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1003249.108599 : ℝ) ≤ ((501868.503605702159119 : ℝ) + (501380.604993364623132 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((501868.503605844106863 : ℝ) + (501380.604993501773214 : ℝ)) ≤ (1003249.108600 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
