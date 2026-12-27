import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB79AZ3v8
import LeanLab.BS2022GRH.ChunksB79BZ3v8
import LeanLab.BS2022GRH.ChunksB79CZ3v8
import LeanLab.BS2022GRH.ChunksB79DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_79_z3v8 : (999391.074327 : ℝ) ≤
    ∑ p ∈ (Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 79000000 80000000).filter Nat.Prime, log (p : ℝ)) ≤ 999391.074328 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79000000) (b := 79050000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79050000) (b := 79100000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79100000) (b := 79150000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79150000) (b := 79200000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79200000) (b := 79250000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79250000) (b := 79300000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79300000) (b := 79350000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79350000) (b := 79400000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79400000) (b := 79450000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79450000) (b := 79500000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79500000) (b := 79550000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79550000) (b := 79600000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79600000) (b := 79650000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79650000) (b := 79700000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79700000) (b := 79750000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79750000) (b := 79800000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79800000) (b := 79850000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79850000) (b := 79900000) (c := 80000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 79900000) (b := 79950000) (c := 80000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_79_0_z3v8).1) (add_le_add ((win_79_1_z3v8).1) (add_le_add ((win_79_2_z3v8).1) (add_le_add ((win_79_3_z3v8).1) (add_le_add ((win_79_4_z3v8).1) (add_le_add ((win_79_5_z3v8).1) (add_le_add ((win_79_6_z3v8).1) (add_le_add ((win_79_7_z3v8).1) (add_le_add ((win_79_8_z3v8).1) (add_le_add ((win_79_9_z3v8).1) (add_le_add ((win_79_10_z3v8).1) (add_le_add ((win_79_11_z3v8).1) (add_le_add ((win_79_12_z3v8).1) (add_le_add ((win_79_13_z3v8).1) (add_le_add ((win_79_14_z3v8).1) (add_le_add ((win_79_15_z3v8).1) (add_le_add ((win_79_16_z3v8).1) (add_le_add ((win_79_17_z3v8).1) (add_le_add ((win_79_18_z3v8).1) ((win_79_19_z3v8).1))))))))))))))))))))
    have hc : (999391.074327 : ℝ) ≤ ((50136.803886824700644 : ℝ) + ((50611.377477108925788 : ℝ) + ((50085.728870734355741 : ℝ) + ((49796.479664343399859 : ℝ) + ((50271.088270909669274 : ℝ) + ((48617.679161002030371 : ℝ) + ((49838.026260808148942 : ℝ) + ((50440.020085569903448 : ℝ) + ((50550.900406041103546 : ℝ) + ((49897.781175569712837 : ℝ) + ((49954.080476143481630 : ℝ) + ((49519.190230350303935 : ℝ) + ((50994.525783579196766 : ℝ) + ((49340.673641218980273 : ℝ) + ((50524.991216734757188 : ℝ) + ((49671.600255526748564 : ℝ) + ((49527.736914592726978 : ℝ) + ((50421.036409067857587 : ℝ) + ((49676.720465706671261 : ℝ) + (49514.633675510523608 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_79_0_z3v8).2) (add_le_add ((win_79_1_z3v8).2) (add_le_add ((win_79_2_z3v8).2) (add_le_add ((win_79_3_z3v8).2) (add_le_add ((win_79_4_z3v8).2) (add_le_add ((win_79_5_z3v8).2) (add_le_add ((win_79_6_z3v8).2) (add_le_add ((win_79_7_z3v8).2) (add_le_add ((win_79_8_z3v8).2) (add_le_add ((win_79_9_z3v8).2) (add_le_add ((win_79_10_z3v8).2) (add_le_add ((win_79_11_z3v8).2) (add_le_add ((win_79_12_z3v8).2) (add_le_add ((win_79_13_z3v8).2) (add_le_add ((win_79_14_z3v8).2) (add_le_add ((win_79_15_z3v8).2) (add_le_add ((win_79_16_z3v8).2) (add_le_add ((win_79_17_z3v8).2) (add_le_add ((win_79_18_z3v8).2) ((win_79_19_z3v8).2))))))))))))))))))))
    have hc : ((50136.803886824702771 : ℝ) + ((50611.377477108927934 : ℝ) + ((50085.728870734357865 : ℝ) + ((49796.479664343401971 : ℝ) + ((50271.088270909671407 : ℝ) + ((48617.679161002032433 : ℝ) + ((49838.026260808151055 : ℝ) + ((50440.020085569905587 : ℝ) + ((50550.900406041105689 : ℝ) + ((49897.781175569714953 : ℝ) + ((49954.080476143483748 : ℝ) + ((49519.190230350306034 : ℝ) + ((50994.525783579198928 : ℝ) + ((49340.673641218982365 : ℝ) + ((50524.991216734759330 : ℝ) + ((49671.600255526750670 : ℝ) + ((49527.736914592729078 : ℝ) + ((50421.036409067859724 : ℝ) + ((49676.720465706673367 : ℝ) + (49514.633675510525707 : ℝ)))))))))))))))))))) ≤ (999391.074328 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
