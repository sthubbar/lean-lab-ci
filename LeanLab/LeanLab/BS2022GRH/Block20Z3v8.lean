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
theorem thetaBlock_20_z3v8 : (998970.493169 : ℝ) ≤
    ∑ p ∈ (Ico 20000000 21000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 20000000 21000000).filter Nat.Prime, log (p : ℝ)) ≤ 998970.493170 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20000000) (b := 20500000) (c := 21000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 20000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 20000000 500000 = 29636 := by decide +kernel
  have hCfull0 : ((Ico 20000000 20500000).filter Nat.Prime).card = 29636 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (20500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 20000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (19530105242108779420061211304652890990791660749500320 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 20000000 20500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 20500000 ^ (5 - 1 - j) * (20500000 - p) ^ (j + 1)) = 19530105242108779420061211304652890990791660749500320 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 20000000 20500000 19530105242108779420061211304652890990791660749500320 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 20500000 1 (Nat.log2 20500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 20500000 1 (Nat.log2 20500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 20500000 1 (Nat.log2 20500000) = 16835935444108636306272248 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 20500000 1 (Nat.log2 20500000) = 16835935444108636600632409 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 20500000 1 (Nat.log2 20500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (20500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (20500000 : ℝ) ≤ (logHi 1000000000000000000000000 20500000 1 (Nat.log2 20500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 20000000 500000 20500000 29636 19530105242108779420061211304652890990791660749500320
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498584.680290818857000 : ℝ) ≤ ∑ p ∈ (Ico 20000000 20500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498584.680290818857000 : ℝ) ≤
        (29636 : ℝ) * ((16835935444108636306272248 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19530105242108779420061211304652890990791660749500320 : ℝ) / ((720720 : ℝ) * (20500000 : ℝ) ^ 5)
          - (29636 : ℝ) * ((((500000 : ℝ) / (20500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (20500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 20000000 20500000).filter Nat.Prime, log (p : ℝ) ≤ (498584.680290863430160 : ℝ) := by
    have hcmp :
        (29636 : ℝ) * ((16835935444108636600632409 : ℝ) / (1000000000000000000000000 : ℝ))
          - (19530105242108779420061211304652890990791660749500320 : ℝ) / ((720720 : ℝ) * (20500000 : ℝ) ^ 5)
          + (29636 : ℝ) * ((((500000 : ℝ) / (20500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (20500000 : ℝ)))) ≤ (498584.680290863430160 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 20500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 20500000 500000 = 29700 := by decide +kernel
  have hCfull1 : ((Ico 20500000 21000000).filter Nat.Prime).card = 29700 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (21000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 20500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (22077697681816918386116006283573709177083042149737440 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 20500000 21000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 21000000 ^ (5 - 1 - j) * (21000000 - p) ^ (j + 1)) = 22077697681816918386116006283573709177083042149737440 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 20500000 21000000 22077697681816918386116006283573709177083042149737440 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 21000000 1 (Nat.log2 21000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 21000000 1 (Nat.log2 21000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 21000000 1 (Nat.log2 21000000) = 16860032995687696808323314 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 21000000 1 (Nat.log2 21000000) = 16860032995687697102683475 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 21000000 1 (Nat.log2 21000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (21000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (21000000 : ℝ) ≤ (logHi 1000000000000000000000000 21000000 1 (Nat.log2 21000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 20500000 500000 21000000 29700 22077697681816918386116006283573709177083042149737440
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500385.812878312257497 : ℝ) ≤ ∑ p ∈ (Ico 20500000 21000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500385.812878312257497 : ℝ) ≤
        (29700 : ℝ) * ((16860032995687696808323314 : ℝ) / (1000000000000000000000000 : ℝ))
          - (22077697681816918386116006283573709177083042149737440 : ℝ) / ((720720 : ℝ) * (21000000 : ℝ) ^ 5)
          - (29700 : ℝ) * ((((500000 : ℝ) / (21000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (21000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 20500000 21000000).filter Nat.Prime, log (p : ℝ) ≤ (500385.812878349972096 : ℝ) := by
    have hcmp :
        (29700 : ℝ) * ((16860032995687697102683475 : ℝ) / (1000000000000000000000000 : ℝ))
          - (22077697681816918386116006283573709177083042149737440 : ℝ) / ((720720 : ℝ) * (21000000 : ℝ) ^ 5)
          + (29700 : ℝ) * ((((500000 : ℝ) / (21000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (21000000 : ℝ)))) ≤ (500385.812878349972096 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (998970.493169 : ℝ) ≤ ((498584.680290818857000 : ℝ) + (500385.812878312257497 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498584.680290863430160 : ℝ) + (500385.812878349972096 : ℝ)) ≤ (998970.493170 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
