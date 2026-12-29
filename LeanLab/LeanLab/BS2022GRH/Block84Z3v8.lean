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
theorem thetaBlock_84_z3v8 : (996427.555433 : ℝ) ≤
    ∑ p ∈ (Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 84000000 85000000).filter Nat.Prime, log (p : ℝ)) ≤ 996427.555434 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 84000000) (b := 84500000) (c := 85000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 84000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 84000000 500000 = 27333 := by decide +kernel
  have hCfull0 : ((Ico 84000000 84500000).filter Nat.Prime).card = 27333 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (84500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 84000000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (2961435630711749742992132647415032312740 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 84000000 84500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 84500000 ^ (5 - 1 - j) * (84500000 - p) ^ (j + 1)) = 2961435630711749742992132647415032312740 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 84000000 84500000 2961435630711749742992132647415032312740 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 84500000 1 (Nat.log2 84500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 84500000 1 (Nat.log2 84500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 84500000 1 (Nat.log2 84500000) = 18252262092327401950155356 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 84500000 1 (Nat.log2 84500000) = 18252262092327402269045529 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 84500000 1 (Nat.log2 84500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (84500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (84500000 : ℝ) ≤ (logHi 1000000000000000000000000 84500000 1 (Nat.log2 84500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 84000000 500000 84500000 27333 2961435630711749742992132647415032312740
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (498808.484623311997490 : ℝ) ≤ ∑ p ∈ (Ico 84000000 84500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (498808.484623311997490 : ℝ) ≤
        (27333 : ℝ) * ((18252262092327401950155356 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2961435630711749742992132647415032312740 : ℝ) / ((720720 : ℝ) * (84500000 : ℝ) ^ 5)
          - (27333 : ℝ) * ((((500000 : ℝ) / (84500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (84500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 84000000 84500000).filter Nat.Prime, log (p : ℝ) ≤ (498808.484623391785686 : ℝ) := by
    have hcmp :
        (27333 : ℝ) * ((18252262092327402269045529 : ℝ) / (1000000000000000000000000 : ℝ))
          - (2961435630711749742992132647415032312740 : ℝ) / ((720720 : ℝ) * (84500000 : ℝ) ^ 5)
          + (27333 : ℝ) * ((((500000 : ℝ) / (84500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (84500000 : ℝ)))) ≤ (498808.484623391785686 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 84500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 84500000 500000 = 27259 := by decide +kernel
  have hCfull1 : ((Ico 84500000 85000000).filter Nat.Prime).card = 27259 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 76, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (85000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(76 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 84500000 500000) >>> r) &&& rep 76 14) % (2 ^ 76 - 1) ^ 6) /
            (2 ^ 76 - 1) ^ u) % (2 ^ 76 - 1) : ℕ) : ℤ)) = (3015860924195479116032149550685194806620 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 84500000 85000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 85000000 ^ (5 - 1 - j) * (85000000 - p) ^ (j + 1)) = 3015860924195479116032149550685194806620 :=
    theta_K_from_digits_gen 5 720720 76 14 500000 84500000 85000000 3015860924195479116032149550685194806620 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 85000000 1 (Nat.log2 85000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 85000000 1 (Nat.log2 85000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 85000000 1 (Nat.log2 85000000) = 18258161814454590242315908 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 85000000 1 (Nat.log2 85000000) = 18258161814454590561206081 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 85000000 1 (Nat.log2 85000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (85000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (85000000 : ℝ) ≤ (logHi 1000000000000000000000000 85000000 1 (Nat.log2 85000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 84500000 500000 85000000 27259 3015860924195479116032149550685194806620
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (497619.070809843304565 : ℝ) ≤ ∑ p ∈ (Ico 84500000 85000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (497619.070809843304565 : ℝ) ≤
        (27259 : ℝ) * ((18258161814454590242315908 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3015860924195479116032149550685194806620 : ℝ) / ((720720 : ℝ) * (85000000 : ℝ) ^ 5)
          - (27259 : ℝ) * ((((500000 : ℝ) / (85000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (85000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 84500000 85000000).filter Nat.Prime, log (p : ℝ) ≤ (497619.070809920561308 : ℝ) := by
    have hcmp :
        (27259 : ℝ) * ((18258161814454590561206081 : ℝ) / (1000000000000000000000000 : ℝ))
          - (3015860924195479116032149550685194806620 : ℝ) / ((720720 : ℝ) * (85000000 : ℝ) ^ 5)
          + (27259 : ℝ) * ((((500000 : ℝ) / (85000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (85000000 : ℝ)))) ≤ (497619.070809920561308 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (996427.555433 : ℝ) ≤ ((498808.484623311997490 : ℝ) + (497619.070809843304565 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((498808.484623391785686 : ℝ) + (497619.070809920561308 : ℝ)) ≤ (996427.555434 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
