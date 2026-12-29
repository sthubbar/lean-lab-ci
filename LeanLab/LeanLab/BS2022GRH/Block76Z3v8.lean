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
theorem thetaBlock_76_z3v8 : (997024.459758 : ℝ) ≤
    ∑ p ∈ (Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 76000000 77000000).filter Nat.Prime, log (p : ℝ)) ≤ 997024.459759 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 76000000) (b := 76500000) (c := 77000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 76000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 76000000 500000 = 27411 := by decide +kernel
  have hCfull0 : ((Ico 76000000 76500000).filter Nat.Prime).card = 27411 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (76500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 76000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2218531265961404784280660505430452737980 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 76000000 76500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 76500000 ^ (5 - 1 - j) * (76500000 - p) ^ (j + 1)) = 2218531265961404784280660505430452737980 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 76000000 76500000 2218531265961404784280660505430452737980 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 76500000 1 (Nat.log2 76500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 76500000 1 (Nat.log2 76500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 76500000 1 (Nat.log2 76500000) = 18152801298796763941088407 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 76500000 1 (Nat.log2 76500000) = 18152801298796764259978580 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 76500000 1 (Nat.log2 76500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (76500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (76500000 : ℝ) ≤ (logHi 1000000000000000000000000 76500000 1 (Nat.log2 76500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 76000000 500000 76500000 27411 2218531265961404784280660505430452737980
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (497496.558434497814352 : ℝ) ≤ ∑ p ∈ (Ico 76000000 76500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497496.558434497814352 : ℝ) ≤
        (27411 : ℝ) * ((18152801298796763941088407 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2218531265961404784280660505430452737980 : ℝ) / ((720720 : ℝ) * (76500000 : ℝ) ^ 5)
          - (27411 : ℝ) * ((((500000 : ℝ) / (76500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (76500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 76000000 76500000).filter Nat.Prime, log (p : ℝ) ≤ (497496.558434629459362 : ℝ) := by
    have hcmp :
        (27411 : ℝ) * ((18152801298796764259978580 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2218531265961404784280660505430452737980 : ℝ) / ((720720 : ℝ) * (76500000 : ℝ) ^ 5)
          + (27411 : ℝ) * ((((500000 : ℝ) / (76500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (76500000 : ℝ)))) ≤ (497496.558434629459362 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 76500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 76500000 500000 = 27513 := by decide +kernel
  have hCfull1 : ((Ico 76500000 77000000).filter Nat.Prime).card = 27513 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (77000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 76500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2263960717490761903483219239764740805940 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 76500000 77000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 77000000 ^ (5 - 1 - j) * (77000000 - p) ^ (j + 1)) = 2263960717490761903483219239764740805940 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 76500000 77000000 2263960717490761903483219239764740805940 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 77000000 1 (Nat.log2 77000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 77000000 1 (Nat.log2 77000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 77000000 1 (Nat.log2 77000000) = 18159315979817957636632911 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 77000000 1 (Nat.log2 77000000) = 18159315979817957955523084 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 77000000 1 (Nat.log2 77000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (77000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (77000000 : ℝ) ≤ (logHi 1000000000000000000000000 77000000 1 (Nat.log2 77000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 76500000 500000 77000000 27513 2263960717490761903483219239764740805940
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (499527.901323781265740 : ℝ) ≤ ∑ p ∈ (Ico 76500000 77000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (499527.901323781265740 : ℝ) ≤
        (27513 : ℝ) * ((18159315979817957636632911 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2263960717490761903483219239764740805940 : ℝ) / ((720720 : ℝ) * (77000000 : ℝ) ^ 5)
          - (27513 : ℝ) * ((((500000 : ℝ) / (77000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (77000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 76500000 77000000).filter Nat.Prime, log (p : ℝ) ≤ (499527.901323909160698 : ℝ) := by
    have hcmp :
        (27513 : ℝ) * ((18159315979817957955523084 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2263960717490761903483219239764740805940 : ℝ) / ((720720 : ℝ) * (77000000 : ℝ) ^ 5)
          + (27513 : ℝ) * ((((500000 : ℝ) / (77000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (77000000 : ℝ)))) ≤ (499527.901323909160698 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (997024.459758 : ℝ) ≤ ((497496.558434497814352 : ℝ) + (499527.901323781265740 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((497496.558434629459362 : ℝ) + (499527.901323909160698 : ℝ)) ≤ (997024.459759 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
