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
theorem thetaBlock_97_z3v8 : (1001278.112246 : ℝ) ≤
    ∑ p ∈ (Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 97000000 98000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001278.112247 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 97000000) (b := 97500000) (c := 98000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 97000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 97000000 500000 = 27167 := by decide +kernel
  have hCfull0 : ((Ico 97000000 97500000).filter Nat.Prime).card = 27167 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (97500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 97000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (4529236011213559186672598835744587871660 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 97000000 97500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 97500000 ^ (5 - 1 - j) * (97500000 - p) ^ (j + 1)) = 4529236011213559186672598835744587871660 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 97000000 97500000 4529236011213559186672598835744587871660 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 97500000 1 (Nat.log2 97500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 97500000 1 (Nat.log2 97500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 97500000 1 (Nat.log2 97500000) = 18395362935968075280097873 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 97500000 1 (Nat.log2 97500000) = 18395362935968075598988046 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 97500000 1 (Nat.log2 97500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (97500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (97500000 : ℝ) ≤ (logHi 1000000000000000000000000 97500000 1 (Nat.log2 97500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 97000000 500000 97500000 27167 4529236011213559186672598835744587871660
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (499677.284044206257981 : ℝ) ≤ ∑ p ∈ (Ico 97000000 97500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499677.284044206257981 : ℝ) ≤
        (27167 : ℝ) * ((18395362935968075280097873 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4529236011213559186672598835744587871660 : ℝ) / ((720720 : ℝ) * (97500000 : ℝ) ^ 5)
          - (27167 : ℝ) * ((((500000 : ℝ) / (97500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (97500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 97000000 97500000).filter Nat.Prime, log (p : ℝ) ≤ (499677.284044245006813 : ℝ) := by
    have hcmp :
        (27167 : ℝ) * ((18395362935968075598988046 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4529236011213559186672598835744587871660 : ℝ) / ((720720 : ℝ) * (97500000 : ℝ) ^ 5)
          + (27167 : ℝ) * ((((500000 : ℝ) / (97500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (97500000 : ℝ)))) ≤ (499677.284044245006813 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 97500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 97500000 500000 = 27264 := by decide +kernel
  have hCfull1 : ((Ico 97500000 98000000).filter Nat.Prime).card = 27264 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (98000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 97500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (4640420514130587748493427211745743633920 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 97500000 98000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 98000000 ^ (5 - 1 - j) * (98000000 - p) ^ (j + 1)) = 4640420514130587748493427211745743633920 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 97500000 98000000 4640420514130587748493427211745743633920 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 98000000 1 (Nat.log2 98000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 98000000 1 (Nat.log2 98000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 98000000 1 (Nat.log2 98000000) = 18400478036634845707093550 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 98000000 1 (Nat.log2 98000000) = 18400478036634846025983723 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 98000000 1 (Nat.log2 98000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (98000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (98000000 : ℝ) ≤ (logHi 1000000000000000000000000 98000000 1 (Nat.log2 98000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 97500000 500000 98000000 27264 4640420514130587748493427211745743633920
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (501600.828202057251427 : ℝ) ≤ ∑ p ∈ (Ico 97500000 98000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501600.828202057251427 : ℝ) ≤
        (27264 : ℝ) * ((18400478036634845707093550 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4640420514130587748493427211745743633920 : ℝ) / ((720720 : ℝ) * (98000000 : ℝ) ^ 5)
          - (27264 : ℝ) * ((((500000 : ℝ) / (98000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (98000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 97500000 98000000).filter Nat.Prime, log (p : ℝ) ≤ (501600.828202095155887 : ℝ) := by
    have hcmp :
        (27264 : ℝ) * ((18400478036634846025983723 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4640420514130587748493427211745743633920 : ℝ) / ((720720 : ℝ) * (98000000 : ℝ) ^ 5)
          + (27264 : ℝ) * ((((500000 : ℝ) / (98000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (98000000 : ℝ)))) ≤ (501600.828202095155887 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1001278.112246 : ℝ) ≤ ((499677.284044206257981 : ℝ) + (501600.828202057251427 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((499677.284044245006813 : ℝ) + (501600.828202095155887 : ℝ)) ≤ (1001278.112247 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
