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
theorem thetaBlock_30_z3v8 : (1001591.44711 : ℝ) ≤
    ∑ p ∈ (Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 30000000 31000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001591.447111 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30000000) (b := 30200000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30200000) (b := 30400000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30400000) (b := 30600000) (c := 31000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 30600000) (b := 30800000) (c := 31000000) (by decide) (by decide)]
  have hCw0 := windowCount_correct 30000000 200000 (by decide) (by decide) (by decide)
  have hCwq0 : windowCount 30000000 200000 = 11677 := by decide +kernel
  have hCfull0 : ((Ico 30000000 30200000).filter Nat.Prime).card = 11677 := hCw0.symm.trans hCwq0
  have hdig0 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (30200000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 30000000 200000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (23266853244971611500776985692712313860 : ℤ) := by
    decide +kernel
  have hK0 : (∑ p ∈ (Ico 30000000 30200000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 30200000 ^ (5 - 1 - j) * (30200000 - p) ^ (j + 1)) = 23266853244971611500776985692712313860 :=
    theta_K_from_digits_gen 5 720720 70 13 200000 30000000 30200000 23266853244971611500776985692712313860 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig0
  have hreg0 : redOK 30200000 1 (Nat.log2 30200000) = true := by decide +kernel
  have hlb0 := log_bounds 1000000000000000000000000 30200000 1 (Nat.log2 30200000) hreg0
  have hLQ0 : logLo 1000000000000000000000000 30200000 1 (Nat.log2 30200000) = 17223352482345097765945103 := by decide +kernel
  have hHQ0 : logHi 1000000000000000000000000 30200000 1 (Nat.log2 30200000) = 17223352482345098060378720 := by decide +kernel
  have hloglo0 : (logLo 1000000000000000000000000 30200000 1 (Nat.log2 30200000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (30200000 : ℝ) := by
    have h := hlb0.1
    rw [hLQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi0 : log (30200000 : ℝ) ≤ (logHi 1000000000000000000000000 30200000 1 (Nat.log2 30200000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb0.2
    rw [hHQ0] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb0 := theta_window_bound_gen 5 720720 1000000000000000000000000 30000000 200000 30200000 11677 23266853244971611500776985692712313860
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull0 hK0 hloglo0 hloghi0
  rw [hLQ0, hHQ0] at hb0
  have hlow0 : (201078.276966512117397 : ℝ) ≤ ∑ p ∈ (Ico 30000000 30200000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (201078.276966512117397 : ℝ) ≤
        (11677 : ℝ) * ((17223352482345097765945103 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23266853244971611500776985692712313860 : ℝ) / ((720720 : ℝ) * (30200000 : ℝ) ^ 5)
          - (11677 : ℝ) * ((((200000 : ℝ) / (30200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30200000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb0.1
  have hhigh0 : ∑ p ∈ (Ico 30000000 30200000).filter Nat.Prime, log (p : ℝ) ≤ (201078.276966572016065 : ℝ) := by
    have hcmp :
        (11677 : ℝ) * ((17223352482345098060378720 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23266853244971611500776985692712313860 : ℝ) / ((720720 : ℝ) * (30200000 : ℝ) ^ 5)
          + (11677 : ℝ) * ((((200000 : ℝ) / (30200000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30200000 : ℝ)))) ≤ (201078.276966572016065 : ℝ) := by
      norm_num
    exact le_trans hb0.2 hcmp

  have hCw1 := windowCount_correct 30200000 200000 (by decide) (by decide) (by decide)
  have hCwq1 : windowCount 30200000 200000 = 11663 := by decide +kernel
  have hCfull1 : ((Ico 30200000 30400000).filter Nat.Prime).card = 11663 := hCw1.symm.trans hCwq1
  have hdig1 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (30400000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 30200000 200000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (23650359212881211551622283169540712940 : ℤ) := by
    decide +kernel
  have hK1 : (∑ p ∈ (Ico 30200000 30400000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 30400000 ^ (5 - 1 - j) * (30400000 - p) ^ (j + 1)) = 23650359212881211551622283169540712940 :=
    theta_K_from_digits_gen 5 720720 70 13 200000 30200000 30400000 23650359212881211551622283169540712940 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig1
  have hreg1 : redOK 30400000 1 (Nat.log2 30400000) = true := by decide +kernel
  have hlb1 := log_bounds 1000000000000000000000000 30400000 1 (Nat.log2 30400000) hreg1
  have hLQ1 : logLo 1000000000000000000000000 30400000 1 (Nat.log2 30400000) = 17229953166376449825378998 := by decide +kernel
  have hHQ1 : logHi 1000000000000000000000000 30400000 1 (Nat.log2 30400000) = 17229953166376450119843375 := by decide +kernel
  have hloglo1 : (logLo 1000000000000000000000000 30400000 1 (Nat.log2 30400000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (30400000 : ℝ) := by
    have h := hlb1.1
    rw [hLQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi1 : log (30400000 : ℝ) ≤ (logHi 1000000000000000000000000 30400000 1 (Nat.log2 30400000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb1.2
    rw [hHQ1] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb1 := theta_window_bound_gen 5 720720 1000000000000000000000000 30200000 200000 30400000 11663 23650359212881211551622283169540712940
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull1 hK1 hloglo1 hloghi1
  rw [hLQ1, hHQ1] at hb1
  have hlow1 : (200914.522056737977871 : ℝ) ≤ ∑ p ∈ (Ico 30200000 30400000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200914.522056737977871 : ℝ) ≤
        (11663 : ℝ) * ((17229953166376449825378998 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23650359212881211551622283169540712940 : ℝ) / ((720720 : ℝ) * (30400000 : ℝ) ^ 5)
          - (11663 : ℝ) * ((((200000 : ℝ) / (30400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30400000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb1.1
  have hhigh1 : ∑ p ∈ (Ico 30200000 30400000).filter Nat.Prime, log (p : ℝ) ≤ (200914.522056795860033 : ℝ) := by
    have hcmp :
        (11663 : ℝ) * ((17229953166376450119843375 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23650359212881211551622283169540712940 : ℝ) / ((720720 : ℝ) * (30400000 : ℝ) ^ 5)
          + (11663 : ℝ) * ((((200000 : ℝ) / (30400000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30400000 : ℝ)))) ≤ (200914.522056795860033 : ℝ) := by
      norm_num
    exact le_trans hb1.2 hcmp

  have hCw2 := windowCount_correct 30400000 200000 (by decide) (by decide) (by decide)
  have hCwq2 : windowCount 30400000 200000 = 11586 := by decide +kernel
  have hCfull2 : ((Ico 30400000 30600000).filter Nat.Prime).card = 11586 := hCw2.symm.trans hCwq2
  have hdig2 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (30600000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 30400000 200000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (23790068776235332439292416701887458280 : ℤ) := by
    decide +kernel
  have hK2 : (∑ p ∈ (Ico 30400000 30600000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 30600000 ^ (5 - 1 - j) * (30600000 - p) ^ (j + 1)) = 23790068776235332439292416701887458280 :=
    theta_K_from_digits_gen 5 720720 70 13 200000 30400000 30600000 23790068776235332439292416701887458280 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig2
  have hreg2 : redOK 30600000 1 (Nat.log2 30600000) = true := by decide +kernel
  have hlb2 := log_bounds 1000000000000000000000000 30600000 1 (Nat.log2 30600000) hreg2
  have hLQ2 : logLo 1000000000000000000000000 30600000 1 (Nat.log2 30600000) = 17236510566922608900115855 := by decide +kernel
  have hHQ2 : logHi 1000000000000000000000000 30600000 1 (Nat.log2 30600000) = 17236510566922609194622912 := by decide +kernel
  have hloglo2 : (logLo 1000000000000000000000000 30600000 1 (Nat.log2 30600000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (30600000 : ℝ) := by
    have h := hlb2.1
    rw [hLQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi2 : log (30600000 : ℝ) ≤ (logHi 1000000000000000000000000 30600000 1 (Nat.log2 30600000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb2.2
    rw [hHQ2] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb2 := theta_window_bound_gen 5 720720 1000000000000000000000000 30400000 200000 30600000 11586 23790068776235332439292416701887458280
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull2 hK2 hloglo2 hloghi2
  rw [hLQ2, hHQ2] at hb2
  have hlow2 : (199664.563297620882086 : ℝ) ≤ ∑ p ∈ (Ico 30400000 30600000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199664.563297620882086 : ℝ) ≤
        (11586 : ℝ) * ((17236510566922608900115855 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23790068776235332439292416701887458280 : ℝ) / ((720720 : ℝ) * (30600000 : ℝ) ^ 5)
          - (11586 : ℝ) * ((((200000 : ℝ) / (30600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30600000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb2.1
  have hhigh2 : ∑ p ∈ (Ico 30400000 30600000).filter Nat.Prime, log (p : ℝ) ≤ (199664.563297676525126 : ℝ) := by
    have hcmp :
        (11586 : ℝ) * ((17236510566922609194622912 : ℝ) / (1000000000000000000000000 : ℝ))
          - (23790068776235332439292416701887458280 : ℝ) / ((720720 : ℝ) * (30600000 : ℝ) ^ 5)
          + (11586 : ℝ) * ((((200000 : ℝ) / (30600000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30600000 : ℝ)))) ≤ (199664.563297676525126 : ℝ) := by
      norm_num
    exact le_trans hb2.2 hcmp

  have hCw3 := windowCount_correct 30600000 200000 (by decide) (by decide) (by decide)
  have hCwq3 : windowCount 30600000 200000 = 11611 := by decide +kernel
  have hCfull3 : ((Ico 30600000 30800000).filter Nat.Prime).card = 11611 := hCw3.symm.trans hCwq3
  have hdig3 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (30800000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 30600000 200000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (24603415319537236133054423053889735580 : ℤ) := by
    decide +kernel
  have hK3 : (∑ p ∈ (Ico 30600000 30800000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 30800000 ^ (5 - 1 - j) * (30800000 - p) ^ (j + 1)) = 24603415319537236133054423053889735580 :=
    theta_K_from_digits_gen 5 720720 70 13 200000 30600000 30800000 24603415319537236133054423053889735580 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig3
  have hreg3 : redOK 30800000 1 (Nat.log2 30800000) = true := by decide +kernel
  have hlb3 := log_bounds 1000000000000000000000000 30800000 1 (Nat.log2 30800000) hreg3
  have hLQ3 : logLo 1000000000000000000000000 30800000 1 (Nat.log2 30800000) = 17243025247943802595601838 := by decide +kernel
  have hHQ3 : logHi 1000000000000000000000000 30800000 1 (Nat.log2 30800000) = 17243025247943802890167751 := by decide +kernel
  have hloglo3 : (logLo 1000000000000000000000000 30800000 1 (Nat.log2 30800000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (30800000 : ℝ) := by
    have h := hlb3.1
    rw [hLQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi3 : log (30800000 : ℝ) ≤ (logHi 1000000000000000000000000 30800000 1 (Nat.log2 30800000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb3.2
    rw [hHQ3] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb3 := theta_window_bound_gen 5 720720 1000000000000000000000000 30600000 200000 30800000 11611 24603415319537236133054423053889735580
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull3 hK3 hloglo3 hloghi3
  rw [hLQ3, hHQ3] at hb3
  have hlow3 : (200170.832388107217912 : ℝ) ≤ ∑ p ∈ (Ico 30600000 30800000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (200170.832388107217912 : ℝ) ≤
        (11611 : ℝ) * ((17243025247943802595601838 : ℝ) / (1000000000000000000000000 : ℝ))
          - (24603415319537236133054423053889735580 : ℝ) / ((720720 : ℝ) * (30800000 : ℝ) ^ 5)
          - (11611 : ℝ) * ((((200000 : ℝ) / (30800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30800000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb3.1
  have hhigh3 : ∑ p ∈ (Ico 30600000 30800000).filter Nat.Prime, log (p : ℝ) ≤ (200170.832388161191691 : ℝ) := by
    have hcmp :
        (11611 : ℝ) * ((17243025247943802890167751 : ℝ) / (1000000000000000000000000 : ℝ))
          - (24603415319537236133054423053889735580 : ℝ) / ((720720 : ℝ) * (30800000 : ℝ) ^ 5)
          + (11611 : ℝ) * ((((200000 : ℝ) / (30800000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (30800000 : ℝ)))) ≤ (200170.832388161191691 : ℝ) := by
      norm_num
    exact le_trans hb3.2 hcmp

  have hCw4 := windowCount_correct 30800000 200000 (by decide) (by decide) (by decide)
  have hCwq4 : windowCount 30800000 200000 = 11583 := by decide +kernel
  have hCfull4 : ((Ico 30800000 31000000).filter Nat.Prime).card = 11583 := hCw4.symm.trans hCwq4
  have hdig4 : (∑ r ∈ Finset.range 70, ∑ u ∈ Finset.range 6,
      (∑ j ∈ Finset.range 5,
        ((720720 / (j + 1) : ℕ) : ℤ) * (31000000 : ℤ) ^ (5 - 1 - j) *
          ∑ s ∈ Finset.range (j + 2),
            if u ≤ s then
              ((j + 1).choose s : ℤ) * ((200000 - r : ℕ) : ℤ) ^ (j + 1 - s) *
                (-(70 : ℤ)) ^ s * ((Nat.stirlingSecond s u * u.factorial : ℕ) : ℤ)
            else 0) *
        (((((((wpm 30800000 200000) >>> r) &&& rep 70 13) % (2 ^ 70 - 1) ^ 6) /
            (2 ^ 70 - 1) ^ u) % (2 ^ 70 - 1) : ℕ) : ℤ)) = (25079930359264272335476268885306797740 : ℤ) := by
    decide +kernel
  have hK4 : (∑ p ∈ (Ico 30800000 31000000).filter Nat.Prime,
      ∑ j ∈ Finset.range 5,
        (720720 / (j + 1) : ℕ) * 31000000 ^ (5 - 1 - j) * (31000000 - p) ^ (j + 1)) = 25079930359264272335476268885306797740 :=
    theta_K_from_digits_gen 5 720720 70 13 200000 30800000 31000000 25079930359264272335476268885306797740 rfl (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num) choose_bound_m5 hdig4
  have hreg4 : redOK 31000000 1 (Nat.log2 31000000) = true := by decide +kernel
  have hlb4 := log_bounds 1000000000000000000000000 31000000 1 (Nat.log2 31000000) hreg4
  have hLQ4 : logLo 1000000000000000000000000 31000000 1 (Nat.log2 31000000) = 17249497762449420057467022 := by decide +kernel
  have hHQ4 : logHi 1000000000000000000000000 31000000 1 (Nat.log2 31000000) = 17249497762449420352113614 := by decide +kernel
  have hloglo4 : (logLo 1000000000000000000000000 31000000 1 (Nat.log2 31000000) : ℝ) / (1000000000000000000000000 : ℝ) ≤ log (31000000 : ℝ) := by
    have h := hlb4.1
    rw [hLQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hloghi4 : log (31000000 : ℝ) ≤ (logHi 1000000000000000000000000 31000000 1 (Nat.log2 31000000) : ℝ) / (1000000000000000000000000 : ℝ) := by
    have h := hlb4.2
    rw [hHQ4] at h
    norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at h
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000000000000000000000 : ℝ))]
    linarith
  have hb4 := theta_window_bound_gen 5 720720 1000000000000000000000000 30800000 200000 31000000 11583 25079930359264272335476268885306797740
    (by norm_num) (fun j hj => dvd_720720 j (by omega)) (by norm_num) (by norm_num)
    rfl (by decide) (by norm_num) (by norm_num) hCfull4 hK4 hloglo4 hloghi4
  rw [hLQ4, hHQ4] at hb4
  have hlow4 : (199763.252401712931487 : ℝ) ≤ ∑ p ∈ (Ico 30800000 31000000).filter Nat.Prime, log (p : ℝ) := by
    have hcmp : (199763.252401712931487 : ℝ) ≤
        (11583 : ℝ) * ((17249497762449420057467022 : ℝ) / (1000000000000000000000000 : ℝ))
          - (25079930359264272335476268885306797740 : ℝ) / ((720720 : ℝ) * (31000000 : ℝ) ^ 5)
          - (11583 : ℝ) * ((((200000 : ℝ) / (31000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (31000000 : ℝ)))) := by
      norm_num
    exact le_trans hcmp hb4.1
  have hhigh4 : ∑ p ∈ (Ico 30800000 31000000).filter Nat.Prime, log (p : ℝ) ≤ (199763.252401765058397 : ℝ) := by
    have hcmp :
        (11583 : ℝ) * ((17249497762449420352113614 : ℝ) / (1000000000000000000000000 : ℝ))
          - (25079930359264272335476268885306797740 : ℝ) / ((720720 : ℝ) * (31000000 : ℝ) ^ 5)
          + (11583 : ℝ) * ((((200000 : ℝ) / (31000000 : ℝ)) ^ 6) /
              (((6 : ℕ) : ℝ) * (1 - (200000 : ℝ) / (31000000 : ℝ)))) ≤ (199763.252401765058397 : ℝ) := by
      norm_num
    exact le_trans hb4.2 hcmp

  constructor
  · have hLo := (add_le_add (hlow0) (add_le_add (hlow1) (add_le_add (hlow2) (add_le_add (hlow3) (hlow4)))))
    have hc : (1001591.44711 : ℝ) ≤ ((201078.276966512117397 : ℝ) + ((200914.522056737977871 : ℝ) + ((199664.563297620882086 : ℝ) + ((200170.832388107217912 : ℝ) + (199763.252401712931487 : ℝ))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add (hhigh0) (add_le_add (hhigh1) (add_le_add (hhigh2) (add_le_add (hhigh3) (hhigh4)))))
    have hc : ((201078.276966572016065 : ℝ) + ((200914.522056795860033 : ℝ) + ((199664.563297676525126 : ℝ) + ((200170.832388161191691 : ℝ) + (199763.252401765058397 : ℝ))))) ≤ (1001591.447111 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
