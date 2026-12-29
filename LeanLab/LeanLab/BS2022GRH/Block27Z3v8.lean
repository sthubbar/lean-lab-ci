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
theorem thetaBlock_27_z3v8 : (999771.274017 : ℝ) ≤
    ∑ p ∈ (Ico 27000000 28000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 27000000 28000000).filter Nat.Prime, log (p : ℝ)) ≤ 999771.274018 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27000000) (b := 27500000) (c := 28000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 27000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 27000000 500000 = 29139 := by decide +kernel
  have hCfull0 : ((Ico 27000000 27500000).filter Nat.Prime).card = 29139 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (27500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 27000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (83227012906342985937395712800633111226842537894837160 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 27000000 27500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 27500000 ^ (5 - 1 - j) * (27500000 - p) ^ (j + 1)) = 83227012906342985937395712800633111226842537894837160 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 27000000 27500000 83227012906342985937395712800633111226842537894837160 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 27500000 1 (Nat.log2 27500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 27500000 1 (Nat.log2 27500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 27500000 1 (Nat.log2 27500000) = 17129696562636799421067881 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 27500000 1 (Nat.log2 27500000) = 17129696562636799715428347 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 27500000 1 (Nat.log2 27500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (27500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (27500000 : ℝ) ≤ (logHi 1000000000000000000000000 27500000 1 (Nat.log2 27500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 27000000 500000 27500000 29139 83227012906342985937395712800633111226842537894837160
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498875.234096272395304 : ℝ) ≤ ∑ p ∈ (Ico 27000000 27500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498875.234096272395304 : ℝ) ≤
        (29139 : ℝ) * ((17129696562636799421067881 : ℝ) / (1000000000000000000000000 : ℝ))
          - (83227012906342985937395712800633111226842537894837160 : ℝ) / ((720720 : ℝ) * (27500000 : ℝ) ^ 5)
          - (29139 : ℝ) * ((((500000 : ℝ) / (27500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (27500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 27000000 27500000).filter Nat.Prime, log (p : ℝ) ≤ (498875.234096277973645 : ℝ) := by
    have hcmp :
        (29139 : ℝ) * ((17129696562636799715428347 : ℝ) / (1000000000000000000000000 : ℝ))
          - (83227012906342985937395712800633111226842537894837160 : ℝ) / ((720720 : ℝ) * (27500000 : ℝ) ^ 5)
          + (29139 : ℝ) * ((((500000 : ℝ) / (27500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (27500000 : ℝ)))) ≤ (498875.234096277973645 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 27500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 27500000 500000 = 29226 := by decide +kernel
  have hCfull1 : ((Ico 27500000 28000000).filter Nat.Prime).card = 29226 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (28000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 27500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (91370012484503265414088144042408637694075328902949680 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 27500000 28000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 28000000 ^ (5 - 1 - j) * (28000000 - p) ^ (j + 1)) = 91370012484503265414088144042408637694075328902949680 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 27500000 28000000 91370012484503265414088144042408637694075328902949680 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 28000000 1 (Nat.log2 28000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 28000000 1 (Nat.log2 28000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 28000000 1 (Nat.log2 28000000) = 17147715068139477735761582 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 28000000 1 (Nat.log2 28000000) = 17147715068139478030122696 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 28000000 1 (Nat.log2 28000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (28000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (28000000 : ℝ) ≤ (logHi 1000000000000000000000000 28000000 1 (Nat.log2 28000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 27500000 500000 28000000 29226 91370012484503265414088144042408637694075328902949680
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500896.039921702665670 : ℝ) ≤ ∑ p ∈ (Ico 27500000 28000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500896.039921702665670 : ℝ) ≤
        (29226 : ℝ) * ((17147715068139477735761582 : ℝ) / (1000000000000000000000000 : ℝ))
          - (91370012484503265414088144042408637694075328902949680 : ℝ) / ((720720 : ℝ) * (28000000 : ℝ) ^ 5)
          - (29226 : ℝ) * ((((500000 : ℝ) / (28000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (28000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 27500000 28000000).filter Nat.Prime, log (p : ℝ) ≤ (500896.039921707597055 : ℝ) := by
    have hcmp :
        (29226 : ℝ) * ((17147715068139478030122696 : ℝ) / (1000000000000000000000000 : ℝ))
          - (91370012484503265414088144042408637694075328902949680 : ℝ) / ((720720 : ℝ) * (28000000 : ℝ) ^ 5)
          + (29226 : ℝ) * ((((500000 : ℝ) / (28000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (28000000 : ℝ)))) ≤ (500896.039921707597055 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (999771.274017 : ℝ) ≤ ((498875.234096272395304 : ℝ) + (500896.039921702665670 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498875.234096277973645 : ℝ) + (500896.039921707597055 : ℝ)) ≤ (999771.274018 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
