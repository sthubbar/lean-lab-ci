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
theorem thetaBlock_72_z3v8 : (1003250.155054 : ℝ) ≤
    ∑ p ∈ (Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003250.155055 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72000000) (b := 72500000) (c := 73000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 72000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 72000000 500000 = 27751 := by decide +kernel
  have hCfull0 : ((Ico 72000000 72500000).filter Nat.Prime).card = 27751 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (72500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 72000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1916889625646417246529413607911840007180 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 72000000 72500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 72500000 ^ (5 - 1 - j) * (72500000 - p) ^ (j + 1)) = 1916889625646417246529413607911840007180 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 72000000 72500000 1916889625646417246529413607911840007180 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 72500000 1 (Nat.log2 72500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 72500000 1 (Nat.log2 72500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 72500000 1 (Nat.log2 72500000) = 18099097119824902879832416 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 72500000 1 (Nat.log2 72500000) = 18099097119824903198722589 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 72500000 1 (Nat.log2 72500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (72500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (72500000 : ℝ) ≤ (logHi 1000000000000000000000000 72500000 1 (Nat.log2 72500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 72000000 500000 72500000 27751 1916889625646417246529413607911840007180
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (502171.776935260851229 : ℝ) ≤ ∑ p ∈ (Ico 72000000 72500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (502171.776935260851229 : ℝ) ≤
        (27751 : ℝ) * ((18099097119824902879832416 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1916889625646417246529413607911840007180 : ℝ) / ((720720 : ℝ) * (72500000 : ℝ) ^ 5)
          - (27751 : ℝ) * ((((500000 : ℝ) / (72500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (72500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 72000000 72500000).filter Nat.Prime, log (p : ℝ) ≤ (502171.776935435243072 : ℝ) := by
    have hcmp :
        (27751 : ℝ) * ((18099097119824903198722589 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1916889625646417246529413607911840007180 : ℝ) / ((720720 : ℝ) * (72500000 : ℝ) ^ 5)
          + (27751 : ℝ) * ((((500000 : ℝ) / (72500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (72500000 : ℝ)))) ≤ (502171.776935435243072 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 72500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 72500000 500000 = 27680 := by decide +kernel
  have hCfull1 : ((Ico 72500000 73000000).filter Nat.Prime).card = 27680 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (73000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 72500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (1941751198638571579273682038402437806400 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 72500000 73000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 73000000 ^ (5 - 1 - j) * (73000000 - p) ^ (j + 1)) = 1941751198638571579273682038402437806400 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 72500000 73000000 1941751198638571579273682038402437806400 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 73000000 1 (Nat.log2 73000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 73000000 1 (Nat.log2 73000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 73000000 1 (Nat.log2 73000000) = 18105969999112664916557722 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 73000000 1 (Nat.log2 73000000) = 18105969999112665235447895 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 73000000 1 (Nat.log2 73000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (73000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (73000000 : ℝ) ≤ (logHi 1000000000000000000000000 73000000 1 (Nat.log2 73000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 72500000 500000 73000000 27680 1941751198638571579273682038402437806400
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (501078.378118974775205 : ℝ) ≤ ∑ p ∈ (Ico 72500000 73000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501078.378118974775205 : ℝ) ≤
        (27680 : ℝ) * ((18105969999112664916557722 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1941751198638571579273682038402437806400 : ℝ) / ((720720 : ℝ) * (73000000 : ℝ) ^ 5)
          - (27680 : ℝ) * ((((500000 : ℝ) / (73000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (73000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 72500000 73000000).filter Nat.Prime, log (p : ℝ) ≤ (501078.378119142837180 : ℝ) := by
    have hcmp :
        (27680 : ℝ) * ((18105969999112665235447895 : ℝ) / (1000000000000000000000000 : ℝ))
          - (1941751198638571579273682038402437806400 : ℝ) / ((720720 : ℝ) * (73000000 : ℝ) ^ 5)
          + (27680 : ℝ) * ((((500000 : ℝ) / (73000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (73000000 : ℝ)))) ≤ (501078.378119142837180 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1003250.155054 : ℝ) ≤ ((502171.776935260851229 : ℝ) + (501078.378118974775205 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((502171.776935435243072 : ℝ) + (501078.378119142837180 : ℝ)) ≤ (1003250.155055 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
