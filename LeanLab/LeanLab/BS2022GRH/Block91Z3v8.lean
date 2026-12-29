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
theorem thetaBlock_91_z3v8 : (1000515.180097 : ℝ) ≤
    ∑ p ∈ (Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 91000000 92000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000515.180098 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 91000000) (b := 91500000) (c := 92000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 91000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 91000000 500000 = 27332 := by decide +kernel
  have hCfull0 : ((Ico 91000000 91500000).filter Nat.Prime).card = 27332 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (91500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 91000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3780802662267336851207426235351489369360 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 91000000 91500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 91500000 ^ (5 - 1 - j) * (91500000 - p) ^ (j + 1)) = 3780802662267336851207426235351489369360 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 91000000 91500000 3780802662267336851207426235351489369360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 91500000 1 (Nat.log2 91500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 91500000 1 (Nat.log2 91500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 91500000 1 (Nat.log2 91500000) = 18331849530245749418195015 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 91500000 1 (Nat.log2 91500000) = 18331849530245749737085188 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 91500000 1 (Nat.log2 91500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (91500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (91500000 : ℝ) ≤ (logHi 1000000000000000000000000 91500000 1 (Nat.log2 91500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 91000000 500000 91500000 27332 3780802662267336851207426235351489369360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500971.271484535710096 : ℝ) ≤ ∑ p ∈ (Ico 91000000 91500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500971.271484535710096 : ℝ) ≤
        (27332 : ℝ) * ((18331849530245749418195015 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3780802662267336851207426235351489369360 : ℝ) / ((720720 : ℝ) * (91500000 : ℝ) ^ 5)
          - (27332 : ℝ) * ((((500000 : ℝ) / (91500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (91500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 91000000 91500000).filter Nat.Prime, log (p : ℝ) ≤ (500971.271484589280673 : ℝ) := by
    have hcmp :
        (27332 : ℝ) * ((18331849530245749737085188 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3780802662267336851207426235351489369360 : ℝ) / ((720720 : ℝ) * (91500000 : ℝ) ^ 5)
          + (27332 : ℝ) * ((((500000 : ℝ) / (91500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (91500000 : ℝ)))) ≤ (500971.271484589280673 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 91500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 91500000 500000 = 27246 := by decide +kernel
  have hCfull1 : ((Ico 91500000 92000000).filter Nat.Prime).card = 27246 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (92000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 91500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3828173971842018155849503195985110990680 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 91500000 92000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 92000000 ^ (5 - 1 - j) * (92000000 - p) ^ (j + 1)) = 3828173971842018155849503195985110990680 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 91500000 92000000 3828173971842018155849503195985110990680 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 92000000 1 (Nat.log2 92000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 92000000 1 (Nat.log2 92000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 92000000 1 (Nat.log2 92000000) = 18337299135013314097106830 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 92000000 1 (Nat.log2 92000000) = 18337299135013314415997003 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 92000000 1 (Nat.log2 92000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (92000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (92000000 : ℝ) ≤ (logHi 1000000000000000000000000 92000000 1 (Nat.log2 92000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 91500000 500000 92000000 27246 3828173971842018155849503195985110990680
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499543.908613135337586 : ℝ) ≤ ∑ p ∈ (Ico 91500000 92000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499543.908613135337586 : ℝ) ≤
        (27246 : ℝ) * ((18337299135013314097106830 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3828173971842018155849503195985110990680 : ℝ) / ((720720 : ℝ) * (92000000 : ℝ) ^ 5)
          - (27246 : ℝ) * ((((500000 : ℝ) / (92000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (92000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 91500000 92000000).filter Nat.Prime, log (p : ℝ) ≤ (499543.908613187302832 : ℝ) := by
    have hcmp :
        (27246 : ℝ) * ((18337299135013314415997003 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3828173971842018155849503195985110990680 : ℝ) / ((720720 : ℝ) * (92000000 : ℝ) ^ 5)
          + (27246 : ℝ) * ((((500000 : ℝ) / (92000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (92000000 : ℝ)))) ≤ (499543.908613187302832 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000515.180097 : ℝ) ≤ ((500971.271484535710096 : ℝ) + (499543.908613135337586 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500971.271484589280673 : ℝ) + (499543.908613187302832 : ℝ)) ≤ (1000515.180098 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
