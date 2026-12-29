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
theorem thetaBlock_69_z3v8 : (1000167.594677 : ℝ) ≤
    ∑ p ∈ (Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000167.594678 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69000000) (b := 69500000) (c := 70000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 69000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 69000000 500000 = 27708 := by decide +kernel
  have hCfull0 : ((Ico 69000000 69500000).filter Nat.Prime).card = 27708 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (69500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 69000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1675480513675395124534624215466715717040 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 69000000 69500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 69500000 ^ (5 - 1 - j) * (69500000 - p) ^ (j + 1)) = 1675480513675395124534624215466715717040 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 69000000 69500000 1675480513675395124534624215466715717040 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 69500000 1 (Nat.log2 69500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 69500000 1 (Nat.log2 69500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 69500000 1 (Nat.log2 69500000) = 18056837310535020235237170 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 69500000 1 (Nat.log2 69500000) = 18056837310535020554127343 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 69500000 1 (Nat.log2 69500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (69500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (69500000 : ℝ) ≤ (logHi 1000000000000000000000000 69500000 1 (Nat.log2 69500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 69000000 500000 69500000 27708 1675480513675395124534624215466715717040
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500219.208230000976608 : ℝ) ≤ ∑ p ∈ (Ico 69000000 69500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500219.208230000976608 : ℝ) ≤
        (27708 : ℝ) * ((18056837310535020235237170 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1675480513675395124534624215466715717040 : ℝ) / ((720720 : ℝ) * (69500000 : ℝ) ^ 5)
          - (27708 : ℝ) * ((((500000 : ℝ) / (69500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (69500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 69000000 69500000).filter Nat.Prime, log (p : ℝ) ≤ (500219.208230216128278 : ℝ) := by
    have hcmp :
        (27708 : ℝ) * ((18056837310535020554127343 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1675480513675395124534624215466715717040 : ℝ) / ((720720 : ℝ) * (69500000 : ℝ) ^ 5)
          + (27708 : ℝ) * ((((500000 : ℝ) / (69500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (69500000 : ℝ)))) ≤ (500219.208230216128278 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 69500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 69500000 500000 = 27682 := by decide +kernel
  have hCfull1 : ((Ico 69500000 70000000).filter Nat.Prime).card = 27682 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (70000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 69500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1720448604603615697106773027285573598760 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 69500000 70000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 70000000 ^ (5 - 1 - j) * (70000000 - p) ^ (j + 1)) = 1720448604603615697106773027285573598760 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 69500000 70000000 1720448604603615697106773027285573598760 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 70000000 1 (Nat.log2 70000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 70000000 1 (Nat.log2 70000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 70000000 1 (Nat.log2 70000000) = 18064005800013632776588962 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 70000000 1 (Nat.log2 70000000) = 18064005800013633095479135 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 70000000 1 (Nat.log2 70000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (70000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (70000000 : ℝ) ≤ (logHi 1000000000000000000000000 70000000 1 (Nat.log2 70000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 69500000 500000 70000000 27682 1720448604603615697106773027285573598760
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499948.386447335078011 : ℝ) ≤ ∑ p ∈ (Ico 69500000 70000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499948.386447335078011 : ℝ) ≤
        (27682 : ℝ) * ((18064005800013632776588962 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1720448604603615697106773027285573598760 : ℝ) / ((720720 : ℝ) * (70000000 : ℝ) ^ 5)
          - (27682 : ℝ) * ((((500000 : ℝ) / (70000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (70000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 69500000 70000000).filter Nat.Prime, log (p : ℝ) ≤ (499948.386447542449479 : ℝ) := by
    have hcmp :
        (27682 : ℝ) * ((18064005800013633095479135 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1720448604603615697106773027285573598760 : ℝ) / ((720720 : ℝ) * (70000000 : ℝ) ^ 5)
          + (27682 : ℝ) * ((((500000 : ℝ) / (70000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (70000000 : ℝ)))) ≤ (499948.386447542449479 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000167.594677 : ℝ) ≤ ((500219.208230000976608 : ℝ) + (499948.386447335078011 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500219.208230216128278 : ℝ) + (499948.386447542449479 : ℝ)) ≤ (1000167.594678 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
