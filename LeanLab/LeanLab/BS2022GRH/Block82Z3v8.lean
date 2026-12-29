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
theorem thetaBlock_82_z3v8 : (1000497.356606 : ℝ) ≤
    ∑ p ∈ (Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 82000000 83000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000497.356607 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 82000000) (b := 82500000) (c := 83000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 82000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 82000000 500000 = 27330 := by decide +kernel
  have hCfull0 : ((Ico 82000000 82500000).filter Nat.Prime).card = 27330 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (82500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 82000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2775056689915682901157855427240038199400 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 82000000 82500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 82500000 ^ (5 - 1 - j) * (82500000 - p) ^ (j + 1)) = 2775056689915682901157855427240038199400 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 82000000 82500000 2775056689915682901157855427240038199400 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 82500000 1 (Nat.log2 82500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 82500000 1 (Nat.log2 82500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 82500000 1 (Nat.log2 82500000) = 18228308851304909088106329 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 82500000 1 (Nat.log2 82500000) = 18228308851304909406996502 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 82500000 1 (Nat.log2 82500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (82500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (82500000 : ℝ) ≤ (logHi 1000000000000000000000000 82500000 1 (Nat.log2 82500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 82000000 500000 82500000 27330 2775056689915682901157855427240038199400
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498096.563976579117130 : ℝ) ≤ ∑ p ∈ (Ico 82000000 82500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498096.563976579117130 : ℝ) ≤
        (27330 : ℝ) * ((18228308851304909088106329 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2775056689915682901157855427240038199400 : ℝ) / ((720720 : ℝ) * (82500000 : ℝ) ^ 5)
          - (27330 : ℝ) * ((((500000 : ℝ) / (82500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (82500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 82000000 82500000).filter Nat.Prime, log (p : ℝ) ≤ (498096.563976669059036 : ℝ) := by
    have hcmp :
        (27330 : ℝ) * ((18228308851304909406996502 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2775056689915682901157855427240038199400 : ℝ) / ((720720 : ℝ) * (82500000 : ℝ) ^ 5)
          + (27330 : ℝ) * ((((500000 : ℝ) / (82500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (82500000 : ℝ)))) ≤ (498096.563976669059036 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 82500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 82500000 500000 = 27557 := by decide +kernel
  have hCfull1 : ((Ico 82500000 83000000).filter Nat.Prime).card = 27557 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (83000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 82500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2846553913745467438476705770561949676260 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 82500000 83000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 83000000 ^ (5 - 1 - j) * (83000000 - p) ^ (j + 1)) = 2846553913745467438476705770561949676260 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 82500000 83000000 2846553913745467438476705770561949676260 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 83000000 1 (Nat.log2 83000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 83000000 1 (Nat.log2 83000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 83000000 1 (Nat.log2 83000000) = 18234351165760871710941085 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 83000000 1 (Nat.log2 83000000) = 18234351165760872029831258 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 83000000 1 (Nat.log2 83000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (83000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (83000000 : ℝ) ≤ (logHi 1000000000000000000000000 83000000 1 (Nat.log2 83000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 82500000 500000 83000000 27557 2846553913745467438476705770561949676260
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (502400.792629918863664 : ℝ) ≤ ∑ p ∈ (Ico 82500000 83000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (502400.792629918863664 : ℝ) ≤
        (27557 : ℝ) * ((18234351165760871710941085 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2846553913745467438476705770561949676260 : ℝ) / ((720720 : ℝ) * (83000000 : ℝ) ^ 5)
          - (27557 : ℝ) * ((((500000 : ℝ) / (83000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (83000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 82500000 83000000).filter Nat.Prime, log (p : ℝ) ≤ (502400.792630006850766 : ℝ) := by
    have hcmp :
        (27557 : ℝ) * ((18234351165760872029831258 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2846553913745467438476705770561949676260 : ℝ) / ((720720 : ℝ) * (83000000 : ℝ) ^ 5)
          + (27557 : ℝ) * ((((500000 : ℝ) / (83000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (83000000 : ℝ)))) ≤ (502400.792630006850766 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000497.356606 : ℝ) ≤ ((498096.563976579117130 : ℝ) + (502400.792629918863664 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498096.563976669059036 : ℝ) + (502400.792630006850766 : ℝ)) ≤ (1000497.356607 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
