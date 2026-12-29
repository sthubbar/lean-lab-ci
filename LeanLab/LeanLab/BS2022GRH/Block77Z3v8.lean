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
theorem thetaBlock_77_z3v8 : (999281.366514 : ℝ) ≤
    ∑ p ∈ (Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 77000000 78000000).filter Nat.Prime, log (p : ℝ)) ≤ 999281.366515 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 77000000) (b := 77500000) (c := 78000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 77000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 77000000 500000 = 27508 := by decide +kernel
  have hCfull0 : ((Ico 77000000 77500000).filter Nat.Prime).card = 27508 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (77500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 77000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2315611340647845945103235309205631538640 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 77000000 77500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 77500000 ^ (5 - 1 - j) * (77500000 - p) ^ (j + 1)) = 2315611340647845945103235309205631538640 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 77000000 77500000 2315611340647845945103235309205631538640 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 77500000 1 (Nat.log2 77500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 77500000 1 (Nat.log2 77500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 77500000 1 (Nat.log2 77500000) = 18165788494323575098578307 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 77500000 1 (Nat.log2 77500000) = 18165788494323575417468480 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 77500000 1 (Nat.log2 77500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (77500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (77500000 : ℝ) ≤ (logHi 1000000000000000000000000 77500000 1 (Nat.log2 77500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 77000000 500000 77500000 27508 2315611340647845945103235309205631538640
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499615.447934526153213 : ℝ) ≤ ∑ p ∈ (Ico 77000000 77500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499615.447934526153213 : ℝ) ≤
        (27508 : ℝ) * ((18165788494323575098578307 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2315611340647845945103235309205631538640 : ℝ) / ((720720 : ℝ) * (77500000 : ℝ) ^ 5)
          - (27508 : ℝ) * ((((500000 : ℝ) / (77500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (77500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 77000000 77500000).filter Nat.Prime, log (p : ℝ) ≤ (499615.447934649947976 : ℝ) := by
    have hcmp :
        (27508 : ℝ) * ((18165788494323575417468480 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2315611340647845945103235309205631538640 : ℝ) / ((720720 : ℝ) * (77500000 : ℝ) ^ 5)
          + (27508 : ℝ) * ((((500000 : ℝ) / (77500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (77500000 : ℝ)))) ≤ (499615.447934649947976 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 77500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 77500000 500000 = 27501 := by decide +kernel
  have hCfull1 : ((Ico 77500000 78000000).filter Nat.Prime).card = 27501 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (78000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 77500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2355268118225927458949234415893877339780 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 77500000 78000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 78000000 ^ (5 - 1 - j) * (78000000 - p) ^ (j + 1)) = 2355268118225927458949234415893877339780 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 77500000 78000000 2355268118225927458949234415893877339780 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 78000000 1 (Nat.log2 78000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 78000000 1 (Nat.log2 78000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 78000000 1 (Nat.log2 78000000) = 18172219384653865524331580 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 78000000 1 (Nat.log2 78000000) = 18172219384653865843221753 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 78000000 1 (Nat.log2 78000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (78000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (78000000 : ℝ) ≤ (logHi 1000000000000000000000000 78000000 1 (Nat.log2 78000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 77500000 500000 78000000 27501 2355268118225927458949234415893877339780
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499665.918580085450281 : ℝ) ≤ ∑ p ∈ (Ico 77500000 78000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499665.918580085450281 : ℝ) ≤
        (27501 : ℝ) * ((18172219384653865524331580 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2355268118225927458949234415893877339780 : ℝ) / ((720720 : ℝ) * (78000000 : ℝ) ^ 5)
          - (27501 : ℝ) * ((((500000 : ℝ) / (78000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (78000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 77500000 78000000).filter Nat.Prime, log (p : ℝ) ≤ (499665.918580205292591 : ℝ) := by
    have hcmp :
        (27501 : ℝ) * ((18172219384653865843221753 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2355268118225927458949234415893877339780 : ℝ) / ((720720 : ℝ) * (78000000 : ℝ) ^ 5)
          + (27501 : ℝ) * ((((500000 : ℝ) / (78000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (78000000 : ℝ)))) ≤ (499665.918580205292591 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999281.366514 : ℝ) ≤ ((499615.447934526153213 : ℝ) + (499665.918580085450281 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499615.447934649947976 : ℝ) + (499665.918580205292591 : ℝ)) ≤ (999281.366515 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
