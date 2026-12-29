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
theorem thetaBlock_29_z3v8 : (1000740.685159 : ℝ) ≤
    ∑ p ∈ (Ico 29000000 30000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 29000000 30000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000740.685160 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29000000) (b := 29500000) (c := 30000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 29000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 29000000 500000 = 29027 := by decide +kernel
  have hCfull0 : ((Ico 29000000 29500000).filter Nat.Prime).card = 29027 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (29500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 29000000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (3982397693262734501570906638805015675008723632 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 29000000 29500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 29500000 ^ (5 - 1 - j) * (29500000 - p) ^ (j + 1)) = 3982397693262734501570906638805015675008723632 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 29000000 29500000 3982397693262734501570906638805015675008723632 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 29500000 1 (Nat.log2 29500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 29500000 1 (Nat.log2 29500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 29500000 1 (Nat.log2 29500000) = 17199900821310047953001174 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 29500000 1 (Nat.log2 29500000) = 17199900821310048247381787 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 29500000 1 (Nat.log2 29500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (29500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (29500000 : ℝ) ≤ (logHi 1000000000000000000000000 29500000 1 (Nat.log2 29500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 29000000 500000 29500000 29027 3982397693262734501570906638805015675008723632
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499014.196165018713801 : ℝ) ≤ ∑ p ∈ (Ico 29000000 29500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499014.196165018713801 : ℝ) ≤
        (29027 : ℝ) * ((17199900821310047953001174 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3982397693262734501570906638805015675008723632 : ℝ) / ((720720 : ℝ) * (29500000 : ℝ) ^ 5)
          - (29027 : ℝ) * ((((500000 : ℝ) / (29500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (29500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 29000000 29500000).filter Nat.Prime, log (p : ℝ) ≤ (499014.196165252064309 : ℝ) := by
    have hcmp :
        (29027 : ℝ) * ((17199900821310048247381787 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3982397693262734501570906638805015675008723632 : ℝ) / ((720720 : ℝ) * (29500000 : ℝ) ^ 5)
          + (29027 : ℝ) * ((((500000 : ℝ) / (29500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (29500000 : ℝ)))) ≤ (499014.196165252064309 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 29500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 29500000 500000 = 29156 := by decide +kernel
  have hCfull1 : ((Ico 29500000 30000000).filter Nat.Prime).card = 29156 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (30000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 29500000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (4270625600813205075068387939219185776780115968 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 29500000 30000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 30000000 ^ (5 - 1 - j) * (30000000 - p) ^ (j + 1)) = 4270625600813205075068387939219185776780115968 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 29500000 30000000 4270625600813205075068387939219185776780115968 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig1
  have hreg1 : redOK 30000000 1 (Nat.log2 30000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 30000000 1 (Nat.log2 30000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 30000000 1 (Nat.log2 30000000) = 17216707939626429187184774 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 30000000 1 (Nat.log2 30000000) = 17216707939626429481596363 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 30000000 1 (Nat.log2 30000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (30000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (30000000 : ℝ) ≤ (logHi 1000000000000000000000000 30000000 1 (Nat.log2 30000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 29500000 500000 30000000 29156 4270625600813205075068387939219185776780115968
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (501726.488994365409377 : ℝ) ≤ ∑ p ∈ (Ico 29500000 30000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501726.488994365409377 : ℝ) ≤
        (29156 : ℝ) * ((17216707939626429187184774 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4270625600813205075068387939219185776780115968 : ℝ) / ((720720 : ℝ) * (30000000 : ℝ) ^ 5)
          - (29156 : ℝ) * ((((500000 : ℝ) / (30000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (30000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 29500000 30000000).filter Nat.Prime, log (p : ℝ) ≤ (501726.488994577253306 : ℝ) := by
    have hcmp :
        (29156 : ℝ) * ((17216707939626429481596363 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4270625600813205075068387939219185776780115968 : ℝ) / ((720720 : ℝ) * (30000000 : ℝ) ^ 5)
          + (29156 : ℝ) * ((((500000 : ℝ) / (30000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (30000000 : ℝ)))) ≤ (501726.488994577253306 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000740.685159 : ℝ) ≤ ((499014.196165018713801 : ℝ) + (501726.488994365409377 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499014.196165252064309 : ℝ) + (501726.488994577253306 : ℝ)) ≤ (1000740.685160 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
