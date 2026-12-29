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
theorem thetaBlock_15_z3v8 : (1000423.849383 : ℝ) ≤
    ∑ p ∈ (Ico 15000000 16000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 15000000 16000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000423.849384 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 15000000) (b := 15500000) (c := 16000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 15000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 15000000 500000 = 30158 := by decide +kernel
  have hCfull0 : ((Ico 15000000 15500000).filter Nat.Prime).card = 30158 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (15500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 15000000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (4921324961652082158321467826524451277272027982901520 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 15000000 15500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 15500000 ^ (5 - 1 - j) * (15500000 - p) ^ (j + 1)) = 4921324961652082158321467826524451277272027982901520 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 15000000 15500000 4921324961652082158321467826524451277272027982901520 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 15500000 1 (Nat.log2 15500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 15500000 1 (Nat.log2 15500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 15500000 1 (Nat.log2 15500000) = 16556350581889474760228341 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 15500000 1 (Nat.log2 15500000) = 16556350581889475042609927 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 15500000 1 (Nat.log2 15500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (15500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (15500000 : ℝ) ≤ (logHi 1000000000000000000000000 15500000 1 (Nat.log2 15500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 15000000 500000 15500000 30158 4921324961652082158321467826524451277272027982901520
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498814.012644456235040 : ℝ) ≤ ∑ p ∈ (Ico 15000000 15500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498814.012644456235040 : ℝ) ≤
        (30158 : ℝ) * ((16556350581889474760228341 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4921324961652082158321467826524451277272027982901520 : ℝ) / ((720720 : ℝ) * (15500000 : ℝ) ^ 5)
          - (30158 : ℝ) * ((((500000 : ℝ) / (15500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (15500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 15000000 15500000).filter Nat.Prime, log (p : ℝ) ≤ (498814.012644779869310 : ℝ) := by
    have hcmp :
        (30158 : ℝ) * ((16556350581889475042609927 : ℝ) / (1000000000000000000000000 : ℝ))
          - (4921324961652082158321467826524451277272027982901520 : ℝ) / ((720720 : ℝ) * (15500000 : ℝ) ^ 5)
          + (30158 : ℝ) * ((((500000 : ℝ) / (15500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (15500000 : ℝ)))) ≤ (498814.012644779869310 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 15500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 15500000 500000 = 30268 := by decide +kernel
  have hCfull1 : ((Ico 15500000 16000000).filter Nat.Prime).card = 30268 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 64, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (16000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(64 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 15500000 500000) >>> r) &&& rep 64 12) % (2 ^ 64 - 1) ^ 6) /
            (2 ^ 64 - 1) ^ u) % (2 ^ 64 - 1) : ℕ) : ℤ)) = (5788916961922240843676027638386051307982716606179360 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 15500000 16000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 16000000 ^ (5 - 1 - j) * (16000000 - p) ^ (j + 1)) = 5788916961922240843676027638386051307982716606179360 :=
    theta_K_from_digits_gen 5 720720 64 12 500000 15500000 16000000 5788916961922240843676027638386051307982716606179360 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 16000000 1 (Nat.log2 16000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 16000000 1 (Nat.log2 16000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 16000000 1 (Nat.log2 16000000) = 16588099280204055060304011 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 16000000 1 (Nat.log2 16000000) = 16588099280204055343773726 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 16000000 1 (Nat.log2 16000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (16000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (16000000 : ℝ) ≤ (logHi 1000000000000000000000000 16000000 1 (Nat.log2 16000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 15500000 500000 16000000 30268 5788916961922240843676027638386051307982716606179360
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (501609.836738764077746 : ℝ) ≤ ∑ p ∈ (Ico 15500000 16000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (501609.836738764077746 : ℝ) ≤
        (30268 : ℝ) * ((16588099280204055060304011 : ℝ) / (1000000000000000000000000 : ℝ))
          - (5788916961922240843676027638386051307982716606179360 : ℝ) / ((720720 : ℝ) * (16000000 : ℝ) ^ 5)
          - (30268 : ℝ) * ((((500000 : ℝ) / (16000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (16000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 15500000 16000000).filter Nat.Prime, log (p : ℝ) ≤ (501609.836739023895282 : ℝ) := by
    have hcmp :
        (30268 : ℝ) * ((16588099280204055343773726 : ℝ) / (1000000000000000000000000 : ℝ))
          - (5788916961922240843676027638386051307982716606179360 : ℝ) / ((720720 : ℝ) * (16000000 : ℝ) ^ 5)
          + (30268 : ℝ) * ((((500000 : ℝ) / (16000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (16000000 : ℝ)))) ≤ (501609.836739023895282 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000423.849383 : ℝ) ≤ ((498814.012644456235040 : ℝ) + (501609.836738764077746 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498814.012644779869310 : ℝ) + (501609.836739023895282 : ℝ)) ≤ (1000423.849384 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
