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
theorem thetaBlock_67_z3v8 : (1001885.521931 : ℝ) ≤
    ∑ p ∈ (Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001885.521932 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67000000) (b := 67500000) (c := 68000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 67000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 67000000 500000 = 27825 := by decide +kernel
  have hCfull0 : ((Ico 67000000 67500000).filter Nat.Prime).card = 27825 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (67500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 67000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1541858040057939135131827089798654618900 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 67000000 67500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 67500000 ^ (5 - 1 - j) * (67500000 - p) ^ (j + 1)) = 1541858040057939135131827089798654618900 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 67000000 67500000 1541858040057939135131827089798654618900 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 67500000 1 (Nat.log2 67500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 67500000 1 (Nat.log2 67500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 67500000 1 (Nat.log2 67500000) = 18027638155842757926834880 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 67500000 1 (Nat.log2 67500000) = 18027638155842758245725053 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 67500000 1 (Nat.log2 67500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (67500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (67500000 : ℝ) ≤ (logHi 1000000000000000000000000 67500000 1 (Nat.log2 67500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 67000000 500000 67500000 27825 1541858040057939135131827089798654618900
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (501515.978191362630427 : ℝ) ≤ ∑ p ∈ (Ico 67000000 67500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501515.978191362630427 : ℝ) ≤
        (27825 : ℝ) * ((18027638155842757926834880 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1541858040057939135131827089798654618900 : ℝ) / ((720720 : ℝ) * (67500000 : ℝ) ^ 5)
          - (27825 : ℝ) * ((((500000 : ℝ) / (67500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (67500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 67000000 67500000).filter Nat.Prime, log (p : ℝ) ≤ (501515.978191612705672 : ℝ) := by
    have hcmp :
        (27825 : ℝ) * ((18027638155842758245725053 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1541858040057939135131827089798654618900 : ℝ) / ((720720 : ℝ) * (67500000 : ℝ) ^ 5)
          + (27825 : ℝ) * ((((500000 : ℝ) / (67500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (67500000 : ℝ)))) ≤ (501515.978191612705672 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 67500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 67500000 500000 = 27750 := by decide +kernel
  have hCfull1 : ((Ico 67500000 68000000).filter Nat.Prime).card = 27750 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (68000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 67500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1575101786780578407250377032651472175800 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 67500000 68000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 68000000 ^ (5 - 1 - j) * (68000000 - p) ^ (j + 1)) = 1575101786780578407250377032651472175800 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 67500000 68000000 1575101786780578407250377032651472175800 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 68000000 1 (Nat.log2 68000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 68000000 1 (Nat.log2 68000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 68000000 1 (Nat.log2 68000000) = 18035018263140380486549615 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 68000000 1 (Nat.log2 68000000) = 18035018263140380805439788 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 68000000 1 (Nat.log2 68000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (68000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (68000000 : ℝ) ≤ (logHi 1000000000000000000000000 68000000 1 (Nat.log2 68000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 67500000 500000 68000000 27750 1575101786780578407250377032651472175800
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500369.543739843889441 : ℝ) ≤ ∑ p ∈ (Ico 67500000 68000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500369.543739843889441 : ℝ) ≤
        (27750 : ℝ) * ((18035018263140380486549615 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1575101786780578407250377032651472175800 : ℝ) / ((720720 : ℝ) * (68000000 : ℝ) ^ 5)
          - (27750 : ℝ) * ((((500000 : ℝ) / (68000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (68000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 67500000 68000000).filter Nat.Prime, log (p : ℝ) ≤ (500369.543740084242453 : ℝ) := by
    have hcmp :
        (27750 : ℝ) * ((18035018263140380805439788 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1575101786780578407250377032651472175800 : ℝ) / ((720720 : ℝ) * (68000000 : ℝ) ^ 5)
          + (27750 : ℝ) * ((((500000 : ℝ) / (68000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (68000000 : ℝ)))) ≤ (500369.543740084242453 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1001885.521931 : ℝ) ≤ ((501515.978191362630427 : ℝ) + (500369.543739843889441 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((501515.978191612705672 : ℝ) + (500369.543740084242453 : ℝ)) ≤ (1001885.521932 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
