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
theorem thetaBlock_32_z3v8 : (1000649.581744 : ℝ) ≤
    ∑ p ∈ (Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 32000000 33000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000649.581745 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 32000000) (b := 32500000) (c := 33000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 32000000 500000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 32000000 500000 = 28934 := by decide +kernel
  have hCfull0 : ((Ico 32000000 32500000).filter Nat.Prime).card = 28934 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (32500000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 32000000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (5837984275244221045649325495379789284784054272 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 32000000 32500000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 32500000 ^ (5 - 1 - j) * (32500000 - p) ^ (j + 1)) = 5837984275244221045649325495379789284784054272 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 32000000 32500000 5837984275244221045649325495379789284784054272 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig0
  have hreg0 : redOK 32500000 1 (Nat.log2 32500000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 32500000 1 (Nat.log2 32500000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 32500000 1 (Nat.log2 32500000) = 17296750647299965610211953 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 32500000 1 (Nat.log2 32500000) = 17296750647299965907438228 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 32500000 1 (Nat.log2 32500000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (32500000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (32500000 : ℝ) ≤ (logHi 1000000000000000000000000 32500000 1 (Nat.log2 32500000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 32000000 500000 32500000 28934 5837984275244221045649325495379789284784054272
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (500240.785094477106423 : ℝ) ≤ ∑ p ∈ (Ico 32000000 32500000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500240.785094477106423 : ℝ) ≤
        (28934 : ℝ) * ((17296750647299965610211953 : ℝ) / (1000000000000000000000000 : ℝ))
          - (5837984275244221045649325495379789284784054272 : ℝ) / ((720720 : ℝ) * (32500000 : ℝ) ^ 5)
          - (28934 : ℝ) * ((((500000 : ℝ) / (32500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (32500000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 32000000 32500000).filter Nat.Prime, log (p : ℝ) ≤ (500240.785094606994481 : ℝ) := by
    have hcmp :
        (28934 : ℝ) * ((17296750647299965907438228 : ℝ) / (1000000000000000000000000 : ℝ))
          - (5837984275244221045649325495379789284784054272 : ℝ) / ((720720 : ℝ) * (32500000 : ℝ) ^ 5)
          + (28934 : ℝ) * ((((500000 : ℝ) / (32500000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (32500000 : ℝ)))) ≤ (500240.785094606994481 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 32500000 500000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 32500000 500000 = 28918 := by decide +kernel
  have hCfull1 : ((Ico 32500000 33000000).filter Nat.Prime).card = 28918 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (33000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((500000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 32500000 500000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (6209287959383534688977398897996478057728117152 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 32500000 33000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 33000000 ^ (5 - 1 - j) * (33000000 - p) ^ (j + 1)) = 6209287959383534688977398897996478057728117152 :=
    theta_K_from_digits_gen 5 720720 70 13 500000 32500000 33000000 6209287959383534688977398897996478057728117152 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by intro t ht; interval_cases t <;> decide +kernel) hdig1
  have hreg1 : redOK 33000000 1 (Nat.log2 33000000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 33000000 1 (Nat.log2 33000000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 33000000 1 (Nat.log2 33000000) = 17312018119430754041519016 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 33000000 1 (Nat.log2 33000000) = 17312018119430754341678953 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 33000000 1 (Nat.log2 33000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (33000000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (33000000 : ℝ) ≤ (logHi 1000000000000000000000000 33000000 1 (Nat.log2 33000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 32500000 500000 33000000 28918 6209287959383534688977398897996478057728117152
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (500408.796649602735504 : ℝ) ≤ ∑ p ∈ (Ico 32500000 33000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (500408.796649602735504 : ℝ) ≤
        (28918 : ℝ) * ((17312018119430754041519016 : ℝ) / (1000000000000000000000000 : ℝ))
          - (6209287959383534688977398897996478057728117152 : ℝ) / ((720720 : ℝ) * (33000000 : ℝ) ^ 5)
          - (28918 : ℝ) * ((((500000 : ℝ) / (33000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (33000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 32500000 33000000).filter Nat.Prime, log (p : ℝ) ≤ (500408.796649721161160 : ℝ) := by
    have hcmp :
        (28918 : ℝ) * ((17312018119430754341678953 : ℝ) / (1000000000000000000000000 : ℝ))
          - (6209287959383534688977398897996478057728117152 : ℝ) / ((720720 : ℝ) * (33000000 : ℝ) ^ 5)
          + (28918 : ℝ) * ((((500000 : ℝ) / (33000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (500000 : ℝ) / (33000000 : ℝ)))) ≤ (500408.796649721161160 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (hlow1))
    have hc : (1000649.581744 : ℝ) ≤ ((500240.785094477106423 : ℝ) + (500408.796649602735504 : ℝ)) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (hhigh1))
    have hc : ((500240.785094606994481 : ℝ) + (500408.796649721161160 : ℝ)) ≤ (1000649.581745 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
