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
theorem thetaBlock_87_z3v8 : (999429.064771 : ℝ) ≤
    ∑ p ∈ (Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ)) ≤ 999429.064772 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87000000) (b := 87500000) (c := 88000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 87000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 87000000 500000 = 27283 := by decide +kernel
  have hCfull0 : ((Ico 87000000 87500000).filter Nat.Prime).card = 27283 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (87500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 87000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3307879357165134549740463594344732801340 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 87000000 87500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 87500000 ^ (5 - 1 - j) * (87500000 - p) ^ (j + 1)) = 3307879357165134549740463594344732801340 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 87000000 87500000 3307879357165134549740463594344732801340 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 87500000 1 (Nat.log2 87500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 87500000 1 (Nat.log2 87500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 87500000 1 (Nat.log2 87500000) = 18287149351327842532355252 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 87500000 1 (Nat.log2 87500000) = 18287149351327842851245425 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 87500000 1 (Nat.log2 87500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (87500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (87500000 : ℝ) ≤ (logHi 1000000000000000000000000 87500000 1 (Nat.log2 87500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 87000000 500000 87500000 27283 3307879357165134549740463594344732801340
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498849.997714917978639 : ℝ) ≤ ∑ p ∈ (Ico 87000000 87500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498849.997714917978639 : ℝ) ≤
        (27283 : ℝ) * ((18287149351327842532355252 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3307879357165134549740463594344732801340 : ℝ) / ((720720 : ℝ) * (87500000 : ℝ) ^ 5)
          - (27283 : ℝ) * ((((500000 : ℝ) / (87500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (87500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 87000000 87500000).filter Nat.Prime, log (p : ℝ) ≤ (498849.997714984860320 : ℝ) := by
    have hcmp :
        (27283 : ℝ) * ((18287149351327842851245425 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3307879357165134549740463594344732801340 : ℝ) / ((720720 : ℝ) * (87500000 : ℝ) ^ 5)
          + (27283 : ℝ) * ((((500000 : ℝ) / (87500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (87500000 : ℝ)))) ≤ (498849.997714984860320 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 87500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 87500000 500000 = 27369 := by decide +kernel
  have hCfull1 : ((Ico 87500000 88000000).filter Nat.Prime).card = 27369 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (88000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 87500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3365754101520950346607180947922619884020 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 87500000 88000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 88000000 ^ (5 - 1 - j) * (88000000 - p) ^ (j + 1)) = 3365754101520950346607180947922619884020 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 87500000 88000000 3365754101520950346607180947922619884020 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 88000000 1 (Nat.log2 88000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 88000000 1 (Nat.log2 88000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 88000000 1 (Nat.log2 88000000) = 18292847372442480259779252 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 88000000 1 (Nat.log2 88000000) = 18292847372442480578669425 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 88000000 1 (Nat.log2 88000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (88000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (88000000 : ℝ) ≤ (logHi 1000000000000000000000000 88000000 1 (Nat.log2 88000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 87500000 500000 88000000 27369 3365754101520950346607180947922619884020
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500579.067056359445135 : ℝ) ≤ ∑ p ∈ (Ico 87500000 88000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500579.067056359445135 : ℝ) ≤
        (27369 : ℝ) * ((18292847372442480259779252 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3365754101520950346607180947922619884020 : ℝ) / ((720720 : ℝ) * (88000000 : ℝ) ^ 5)
          - (27369 : ℝ) * ((((500000 : ℝ) / (88000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (88000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 87500000 88000000).filter Nat.Prime, log (p : ℝ) ≤ (500579.067056424651252 : ℝ) := by
    have hcmp :
        (27369 : ℝ) * ((18292847372442480578669425 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3365754101520950346607180947922619884020 : ℝ) / ((720720 : ℝ) * (88000000 : ℝ) ^ 5)
          + (27369 : ℝ) * ((((500000 : ℝ) / (88000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (88000000 : ℝ)))) ≤ (500579.067056424651252 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999429.064771 : ℝ) ≤ ((498849.997714917978639 : ℝ) + (500579.067056359445135 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498849.997714984860320 : ℝ) + (500579.067056424651252 : ℝ)) ≤ (999429.064772 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
