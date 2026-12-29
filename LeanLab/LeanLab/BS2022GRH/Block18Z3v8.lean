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
theorem thetaBlock_18_z3v8 : (998686.514992 : ℝ) ≤
    ∑ p ∈ (Ico 18000000 19000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 18000000 19000000).filter Nat.Prime, log (p : ℝ)) ≤ 998686.514993 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 18000000) (b := 18500000) (c := 19000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 18000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 18000000 500000 = 29791 := by decide +kernel
  have hCfull0 : ((Ico 18000000 18500000).filter Nat.Prime).card = 29791 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (18500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 18000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (11731802244885819553910650309940230112437459103091720 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 18000000 18500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 18500000 ^ (5 - 1 - j) * (18500000 - p) ^ (j + 1)) = 11731802244885819553910650309940230112437459103091720 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 18000000 18500000 11731802244885819553910650309940230112437459103091720 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 18500000 1 (Nat.log2 18500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 18500000 1 (Nat.log2 18500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 18500000 1 (Nat.log2 18500000) = 16733281290048552946773582 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 18500000 1 (Nat.log2 18500000) = 16733281290048553241133743 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 18500000 1 (Nat.log2 18500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (18500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (18500000 : ℝ) ≤ (logHi 1000000000000000000000000 18500000 1 (Nat.log2 18500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 18000000 500000 18500000 29791 11731802244885819553910650309940230112437459103091720
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498095.143874472671721 : ℝ) ≤ ∑ p ∈ (Ico 18000000 18500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498095.143874472671721 : ℝ) ≤
        (29791 : ℝ) * ((16733281290048552946773582 : ℝ) / (1000000000000000000000000 : ℝ))
          - (11731802244885819553910650309940230112437459103091720 : ℝ) / ((720720 : ℝ) * (18500000 : ℝ) ^ 5)
          - (29791 : ℝ) * ((((500000 : ℝ) / (18500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (18500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 18000000 18500000).filter Nat.Prime, log (p : ℝ) ≤ (498095.143874564832369 : ℝ) := by
    have hcmp :
        (29791 : ℝ) * ((16733281290048553241133743 : ℝ) / (1000000000000000000000000 : ℝ))
          - (11731802244885819553910650309940230112437459103091720 : ℝ) / ((720720 : ℝ) * (18500000 : ℝ) ^ 5)
          + (29791 : ℝ) * ((((500000 : ℝ) / (18500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (18500000 : ℝ)))) ≤ (498095.143874564832369 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 18500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 18500000 500000 = 29892 := by decide +kernel
  have hCfull1 : ((Ico 18500000 19000000).filter Nat.Prime).card = 29892 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (19000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 18500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (13462413623523233085566503132214892353680701608950560 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 18500000 19000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 19000000 ^ (5 - 1 - j) * (19000000 - p) ^ (j + 1)) = 13462413623523233085566503132214892353680701608950560 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 18500000 19000000 13462413623523233085566503132214892353680701608950560 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 19000000 1 (Nat.log2 19000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 19000000 1 (Nat.log2 19000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 19000000 1 (Nat.log2 19000000) = 16759949537130714271831744 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 19000000 1 (Nat.log2 19000000) = 16759949537130714566191905 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 19000000 1 (Nat.log2 19000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (19000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (19000000 : ℝ) ≤ (logHi 1000000000000000000000000 19000000 1 (Nat.log2 19000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 18500000 500000 19000000 29892 13462413623523233085566503132214892353680701608950560
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500591.371117723059213 : ℝ) ≤ ∑ p ∈ (Ico 18500000 19000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500591.371117723059213 : ℝ) ≤
        (29892 : ℝ) * ((16759949537130714271831744 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13462413623523233085566503132214892353680701608950560 : ℝ) / ((720720 : ℝ) * (19000000 : ℝ) ^ 5)
          - (29892 : ℝ) * ((((500000 : ℝ) / (19000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (19000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 18500000 19000000).filter Nat.Prime, log (p : ℝ) ≤ (500591.371117799730628 : ℝ) := by
    have hcmp :
        (29892 : ℝ) * ((16759949537130714566191905 : ℝ) / (1000000000000000000000000 : ℝ))
          - (13462413623523233085566503132214892353680701608950560 : ℝ) / ((720720 : ℝ) * (19000000 : ℝ) ^ 5)
          + (29892 : ℝ) * ((((500000 : ℝ) / (19000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (19000000 : ℝ)))) ≤ (500591.371117799730628 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (998686.514992 : ℝ) ≤ ((498095.143874472671721 : ℝ) + (500591.371117723059213 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498095.143874564832369 : ℝ) + (500591.371117799730628 : ℝ)) ≤ (998686.514993 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
