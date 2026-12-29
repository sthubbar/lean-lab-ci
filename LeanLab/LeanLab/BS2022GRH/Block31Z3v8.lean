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
theorem thetaBlock_31_z3v8 : (998566.031259 : ℝ) ≤
    ∑ p ∈ (Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 31000000 32000000).filter Nat.Prime, log (p : ℝ)) ≤ 998566.031260 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 31000000) (b := 31500000) (c := 32000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 31000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 31000000 500000 = 28854 := by decide +kernel
  have hCfull0 : ((Ico 31000000 31500000).filter Nat.Prime).card = 28854 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (31500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 31000000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (162129478455402299976216114435986760090722893565841360 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 31000000 31500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 31500000 ^ (5 - 1 - j) * (31500000 - p) ^ (j + 1)) = 162129478455402299976216114435986760090722893565841360 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 31000000 31500000 162129478455402299976216114435986760090722893565841360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 31500000 1 (Nat.log2 31500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 31500000 1 (Nat.log2 31500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 31500000 1 (Nat.log2 31500000) = 17265498103795861189666638 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 31500000 1 (Nat.log2 31500000) = 17265498103795861484665187 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 31500000 1 (Nat.log2 31500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (31500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (31500000 : ℝ) ≤ (logHi 1000000000000000000000000 31500000 1 (Nat.log2 31500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 31000000 500000 31500000 28854 162129478455402299976216114435986760090722893565841360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (497948.415082189031194 : ℝ) ≤ ∑ p ∈ (Ico 31000000 31500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497948.415082189031194 : ℝ) ≤
        (28854 : ℝ) * ((17265498103795861189666638 : ℝ) / (1000000000000000000000000 : ℝ))
          - (162129478455402299976216114435986760090722893565841360 : ℝ) / ((720720 : ℝ) * (31500000 : ℝ) ^ 5)
          - (28854 : ℝ) * ((((500000 : ℝ) / (31500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (31500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 31000000 31500000).filter Nat.Prime, log (p : ℝ) ≤ (497948.415082191166392 : ℝ) := by
    have hcmp :
        (28854 : ℝ) * ((17265498103795861484665187 : ℝ) / (1000000000000000000000000 : ℝ))
          - (162129478455402299976216114435986760090722893565841360 : ℝ) / ((720720 : ℝ) * (31500000 : ℝ) ^ 5)
          + (28854 : ℝ) * ((((500000 : ℝ) / (31500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (31500000 : ℝ)))) ≤ (497948.415082191166392 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 31500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 31500000 500000 = 28982 := by decide +kernel
  have hCfull1 : ((Ico 31500000 32000000).filter Nat.Prime).card = 28982 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (32000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 31500000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (176030605592704344428689025640362428985391413594010000 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 31500000 32000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 32000000 ^ (5 - 1 - j) * (32000000 - p) ^ (j + 1)) = 176030605592704344428689025640362428985391413594010000 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 31500000 32000000 176030605592704344428689025640362428985391413594010000 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 32000000 1 (Nat.log2 32000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 32000000 1 (Nat.log2 32000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 32000000 1 (Nat.log2 32000000) = 17281246460764000357542692 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 32000000 1 (Nat.log2 32000000) = 17281246460764000653277413 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 32000000 1 (Nat.log2 32000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (32000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (32000000 : ℝ) ≤ (logHi 1000000000000000000000000 32000000 1 (Nat.log2 32000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 31500000 500000 32000000 28982 176030605592704344428689025640362428985391413594010000
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500617.616176816292507 : ℝ) ≤ ∑ p ∈ (Ico 31500000 32000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500617.616176816292507 : ℝ) ≤
        (28982 : ℝ) * ((17281246460764000357542692 : ℝ) / (1000000000000000000000000 : ℝ))
          - (176030605592704344428689025640362428985391413594010000 : ℝ) / ((720720 : ℝ) * (32000000 : ℝ) ^ 5)
          - (28982 : ℝ) * ((((500000 : ℝ) / (32000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (32000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 31500000 32000000).filter Nat.Prime, log (p : ℝ) ≤ (500617.616176818213748 : ℝ) := by
    have hcmp :
        (28982 : ℝ) * ((17281246460764000653277413 : ℝ) / (1000000000000000000000000 : ℝ))
          - (176030605592704344428689025640362428985391413594010000 : ℝ) / ((720720 : ℝ) * (32000000 : ℝ) ^ 5)
          + (28982 : ℝ) * ((((500000 : ℝ) / (32000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (32000000 : ℝ)))) ≤ (500617.616176818213748 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (998566.031259 : ℝ) ≤ ((497948.415082189031194 : ℝ) + (500617.616176816292507 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((497948.415082191166392 : ℝ) + (500617.616176818213748 : ℝ)) ≤ (998566.031260 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
