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
theorem thetaBlock_78_z3v8 : (998005.156451 : ℝ) ≤
    ∑ p ∈ (Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ)) ≤ 998005.156452 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78000000) (b := 78500000) (c := 79000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 78000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 78000000 500000 = 27384 := by decide +kernel
  have hCfull0 : ((Ico 78000000 78500000).filter Nat.Prime).card = 27384 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (78500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 78000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2399522180502534993747500073288433079520 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 78000000 78500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 78500000 ^ (5 - 1 - j) * (78500000 - p) ^ (j + 1)) = 2399522180502534993747500073288433079520 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 78000000 78500000 2399522180502534993747500073288433079520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 78500000 1 (Nat.log2 78500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 78500000 1 (Nat.log2 78500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 78500000 1 (Nat.log2 78500000) = 18178609182752636535472826 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 78500000 1 (Nat.log2 78500000) = 18178609182752636854362999 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 78500000 1 (Nat.log2 78500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (78500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (78500000 : ℝ) ≤ (logHi 1000000000000000000000000 78500000 1 (Nat.log2 78500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 78000000 500000 78500000 27384 2399522180502534993747500073288433079520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (497715.358094641452934 : ℝ) ≤ ∑ p ∈ (Ico 78000000 78500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497715.358094641452934 : ℝ) ≤
        (27384 : ℝ) * ((18178609182752636535472826 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2399522180502534993747500073288433079520 : ℝ) / ((720720 : ℝ) * (78500000 : ℝ) ^ 5)
          - (27384 : ℝ) * ((((500000 : ℝ) / (78500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (78500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 78000000 78500000).filter Nat.Prime, log (p : ℝ) ≤ (497715.358094757028623 : ℝ) := by
    have hcmp :
        (27384 : ℝ) * ((18178609182752636854362999 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2399522180502534993747500073288433079520 : ℝ) / ((720720 : ℝ) * (78500000 : ℝ) ^ 5)
          + (27384 : ℝ) * ((((500000 : ℝ) / (78500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (78500000 : ℝ)))) ≤ (497715.358094757028623 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 78500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 78500000 500000 = 27516 := by decide +kernel
  have hCfull1 : ((Ico 78500000 79000000).filter Nat.Prime).card = 27516 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (79000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 78500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2456793619511654044651160005154019820080 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 78500000 79000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 79000000 ^ (5 - 1 - j) * (79000000 - p) ^ (j + 1)) = 2456793619511654044651160005154019820080 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 78500000 79000000 2456793619511654044651160005154019820080 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 79000000 1 (Nat.log2 79000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 79000000 1 (Nat.log2 79000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 79000000 1 (Nat.log2 79000000) = 18184958410431295281638561 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 79000000 1 (Nat.log2 79000000) = 18184958410431295600528734 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 79000000 1 (Nat.log2 79000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (79000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (79000000 : ℝ) ≤ (logHi 1000000000000000000000000 79000000 1 (Nat.log2 79000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 78500000 500000 79000000 27516 2456793619511654044651160005154019820080
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500289.798356493778208 : ℝ) ≤ ∑ p ∈ (Ico 78500000 79000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500289.798356493778208 : ℝ) ≤
        (27516 : ℝ) * ((18184958410431295281638561 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2456793619511654044651160005154019820080 : ℝ) / ((720720 : ℝ) * (79000000 : ℝ) ^ 5)
          - (27516 : ℝ) * ((((500000 : ℝ) / (79000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (79000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 78500000 79000000).filter Nat.Prime, log (p : ℝ) ≤ (500289.798356606277857 : ℝ) := by
    have hcmp :
        (27516 : ℝ) * ((18184958410431295600528734 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2456793619511654044651160005154019820080 : ℝ) / ((720720 : ℝ) * (79000000 : ℝ) ^ 5)
          + (27516 : ℝ) * ((((500000 : ℝ) / (79000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (79000000 : ℝ)))) ≤ (500289.798356606277857 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (998005.156451 : ℝ) ≤ ((497715.358094641452934 : ℝ) + (500289.798356493778208 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((497715.358094757028623 : ℝ) + (500289.798356606277857 : ℝ)) ≤ (998005.156452 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
