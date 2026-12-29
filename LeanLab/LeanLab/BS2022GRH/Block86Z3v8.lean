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
theorem thetaBlock_86_z3v8 : (999860.63636 : ℝ) ≤
    ∑ p ∈ (Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 86000000 87000000).filter Nat.Prime, log (p : ℝ)) ≤ 999860.636361 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 86000000) (b := 86500000) (c := 87000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 86000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 86000000 500000 = 27353 := by decide +kernel
  have hCfull0 : ((Ico 86000000 86500000).filter Nat.Prime).card = 27353 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (86500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 86000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3196041137817712467786194157134646917940 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 86000000 86500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 86500000 ^ (5 - 1 - j) * (86500000 - p) ^ (j + 1)) = 3196041137817712467786194157134646917940 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 86000000 86500000 3196041137817712467786194157134646917940 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 86500000 1 (Nat.log2 86500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 86500000 1 (Nat.log2 86500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 86500000 1 (Nat.log2 86500000) = 18275654971902107424981881 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 86500000 1 (Nat.log2 86500000) = 18275654971902107743872054 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 86500000 1 (Nat.log2 86500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (86500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (86500000 : ℝ) ≤ (logHi 1000000000000000000000000 86500000 1 (Nat.log2 86500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 86000000 500000 86500000 27353 3196041137817712467786194157134646917940
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499814.780201339657611 : ℝ) ≤ ∑ p ∈ (Ico 86000000 86500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499814.780201339657611 : ℝ) ≤
        (27353 : ℝ) * ((18275654971902107424981881 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3196041137817712467786194157134646917940 : ℝ) / ((720720 : ℝ) * (86500000 : ℝ) ^ 5)
          - (27353 : ℝ) * ((((500000 : ℝ) / (86500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (86500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 86000000 86500000).filter Nat.Prime, log (p : ℝ) ≤ (499814.780201410681663 : ℝ) := by
    have hcmp :
        (27353 : ℝ) * ((18275654971902107743872054 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3196041137817712467786194157134646917940 : ℝ) / ((720720 : ℝ) * (86500000 : ℝ) ^ 5)
          + (27353 : ℝ) * ((((500000 : ℝ) / (86500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (86500000 : ℝ)))) ≤ (499814.780201410681663 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 86500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 86500000 500000 = 27357 := by decide +kernel
  have hCfull1 : ((Ico 86500000 87000000).filter Nat.Prime).card = 27357 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (87000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 86500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3258373151199570207439513208866801926660 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 86500000 87000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 87000000 ^ (5 - 1 - j) * (87000000 - p) ^ (j + 1)) = 3258373151199570207439513208866801926660 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 86500000 87000000 3258373151199570207439513208866801926660 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 87000000 1 (Nat.log2 87000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 87000000 1 (Nat.log2 87000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 87000000 1 (Nat.log2 87000000) = 18281418676618857506044129 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 87000000 1 (Nat.log2 87000000) = 18281418676618857824934302 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 87000000 1 (Nat.log2 87000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (87000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (87000000 : ℝ) ≤ (logHi 1000000000000000000000000 87000000 1 (Nat.log2 87000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 86500000 500000 87000000 27357 3258373151199570207439513208866801926660
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500045.856159008684594 : ℝ) ≤ ∑ p ∈ (Ico 86500000 87000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500045.856159008684594 : ℝ) ≤
        (27357 : ℝ) * ((18281418676618857506044129 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3258373151199570207439513208866801926660 : ℝ) / ((720720 : ℝ) * (87000000 : ℝ) ^ 5)
          - (27357 : ℝ) * ((((500000 : ℝ) / (87000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (87000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 86500000 87000000).filter Nat.Prime, log (p : ℝ) ≤ (500045.856159077699082 : ℝ) := by
    have hcmp :
        (27357 : ℝ) * ((18281418676618857824934302 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3258373151199570207439513208866801926660 : ℝ) / ((720720 : ℝ) * (87000000 : ℝ) ^ 5)
          + (27357 : ℝ) * ((((500000 : ℝ) / (87000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (87000000 : ℝ)))) ≤ (500045.856159077699082 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999860.63636 : ℝ) ≤ ((499814.780201339657611 : ℝ) + (500045.856159008684594 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499814.780201410681663 : ℝ) + (500045.856159077699082 : ℝ)) ≤ (999860.636361 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
