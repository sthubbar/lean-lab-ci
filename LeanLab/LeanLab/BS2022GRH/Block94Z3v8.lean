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
theorem thetaBlock_94_z3v8 : (1003506.854771 : ℝ) ≤
    ∑ p ∈ (Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 94000000 95000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003506.854772 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 94000000) (b := 94500000) (c := 95000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 94000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 94000000 500000 = 27261 := by decide +kernel
  have hCfull0 : ((Ico 94000000 94500000).filter Nat.Prime).card = 27261 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (94500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 94000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (4163476874194411857710413359209095438980 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 94000000 94500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 94500000 ^ (5 - 1 - j) * (94500000 - p) ^ (j + 1)) = 4163476874194411857710413359209095438980 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 94000000 94500000 4163476874194411857710413359209095438980 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 94500000 1 (Nat.log2 94500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 94500000 1 (Nat.log2 94500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 94500000 1 (Nat.log2 94500000) = 18364110392463970857339469 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 94500000 1 (Nat.log2 94500000) = 18364110392463971176229642 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 94500000 1 (Nat.log2 94500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (94500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (94500000 : ℝ) ≤ (logHi 1000000000000000000000000 94500000 1 (Nat.log2 94500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 94000000 500000 94500000 27261 4163476874194411857710413359209095438980
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500551.576093164002944 : ℝ) ≤ ∑ p ∈ (Ico 94000000 94500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500551.576093164002944 : ℝ) ≤
        (27261 : ℝ) * ((18364110392463970857339469 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4163476874194411857710413359209095438980 : ℝ) / ((720720 : ℝ) * (94500000 : ℝ) ^ 5)
          - (27261 : ℝ) * ((((500000 : ℝ) / (94500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (94500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 94000000 94500000).filter Nat.Prime, log (p : ℝ) ≤ (500551.576093209468213 : ℝ) := by
    have hcmp :
        (27261 : ℝ) * ((18364110392463971176229642 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4163476874194411857710413359209095438980 : ℝ) / ((720720 : ℝ) * (94500000 : ℝ) ^ 5)
          + (27261 : ℝ) * ((((500000 : ℝ) / (94500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (94500000 : ℝ)))) ≤ (500551.576093209468213 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 94500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 94500000 500000 = 27384 := by decide +kernel
  have hCfull1 : ((Ico 94500000 95000000).filter Nat.Prime).card = 27384 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (95000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 94500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (4228221899432149004501394499359788769120 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 94500000 95000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 95000000 ^ (5 - 1 - j) * (95000000 - p) ^ (j + 1)) = 4228221899432149004501394499359788769120 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 94500000 95000000 4228221899432149004501394499359788769120 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 95000000 1 (Nat.log2 95000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 95000000 1 (Nat.log2 95000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 95000000 1 (Nat.log2 95000000) = 18369387449564814622075399 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 95000000 1 (Nat.log2 95000000) = 18369387449564814940965572 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 95000000 1 (Nat.log2 95000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (95000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (95000000 : ℝ) ≤ (logHi 1000000000000000000000000 95000000 1 (Nat.log2 95000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 94500000 500000 95000000 27384 4228221899432149004501394499359788769120
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (502955.278678405146699 : ℝ) ≤ ∑ p ∈ (Ico 94500000 95000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (502955.278678405146699 : ℝ) ≤
        (27384 : ℝ) * ((18369387449564814622075399 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4228221899432149004501394499359788769120 : ℝ) / ((720720 : ℝ) * (95000000 : ℝ) ^ 5)
          - (27384 : ℝ) * ((((500000 : ℝ) / (95000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (95000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 94500000 95000000).filter Nat.Prime, log (p : ℝ) ≤ (502955.278678449626819 : ℝ) := by
    have hcmp :
        (27384 : ℝ) * ((18369387449564814940965572 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4228221899432149004501394499359788769120 : ℝ) / ((720720 : ℝ) * (95000000 : ℝ) ^ 5)
          + (27384 : ℝ) * ((((500000 : ℝ) / (95000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (95000000 : ℝ)))) ≤ (502955.278678449626819 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1003506.854771 : ℝ) ≤ ((500551.576093164002944 : ℝ) + (502955.278678405146699 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500551.576093209468213 : ℝ) + (502955.278678449626819 : ℝ)) ≤ (1003506.854772 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
