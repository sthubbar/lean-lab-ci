import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB56AZ3v8
import LeanLab.BS2022GRH.ChunksB56BZ3v8
import LeanLab.BS2022GRH.ChunksB56CZ3v8
import LeanLab.BS2022GRH.ChunksB56DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_56_z3v8 : (1001459.325847 : ℝ) ≤
    ∑ p ∈ (Ico 56000000 57000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 56000000 57000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001459.325848 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56000000) (b := 56050000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56050000) (b := 56100000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56100000) (b := 56150000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56150000) (b := 56200000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56200000) (b := 56250000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56250000) (b := 56300000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56300000) (b := 56350000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56350000) (b := 56400000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56400000) (b := 56450000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56450000) (b := 56500000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56500000) (b := 56550000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56550000) (b := 56600000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56600000) (b := 56650000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56650000) (b := 56700000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56700000) (b := 56750000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56750000) (b := 56800000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56800000) (b := 56850000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56850000) (b := 56900000) (c := 57000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 56900000) (b := 56950000) (c := 57000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_56_0_z3v8).1) (add_le_add ((win_56_1_z3v8).1) (add_le_add ((win_56_2_z3v8).1) (add_le_add ((win_56_3_z3v8).1) (add_le_add ((win_56_4_z3v8).1) (add_le_add ((win_56_5_z3v8).1) (add_le_add ((win_56_6_z3v8).1) (add_le_add ((win_56_7_z3v8).1) (add_le_add ((win_56_8_z3v8).1) (add_le_add ((win_56_9_z3v8).1) (add_le_add ((win_56_10_z3v8).1) (add_le_add ((win_56_11_z3v8).1) (add_le_add ((win_56_12_z3v8).1) (add_le_add ((win_56_13_z3v8).1) (add_le_add ((win_56_14_z3v8).1) (add_le_add ((win_56_15_z3v8).1) (add_le_add ((win_56_16_z3v8).1) (add_le_add ((win_56_17_z3v8).1) (add_le_add ((win_56_18_z3v8).1) ((win_56_19_z3v8).1))))))))))))))))))))
    have hc : (1001459.325847 : ℝ) ≤ ((49598.837760891289659 : ℝ) + ((50814.587385157200913 : ℝ) + ((50406.723414314174691 : ℝ) + ((51354.979290881507668 : ℝ) + ((48734.340690161406133 : ℝ) + ((50432.113906136162451 : ℝ) + ((49863.544688601883373 : ℝ) + ((49437.676128308512992 : ℝ) + ((48976.069511810416771 : ℝ) + ((50210.113312346056548 : ℝ) + ((49802.049105812205826 : ℝ) + ((50393.599258890011096 : ℝ) + ((50110.457981921988298 : ℝ) + ((51184.110426457117703 : ℝ) + ((50401.056044727028678 : ℝ) + ((50439.264369780257911 : ℝ) + ((49834.651169690727136 : ℝ) + ((49801.423032017387253 : ℝ) + ((50518.155877910609250 : ℝ) + (49145.572491948646612 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_56_0_z3v8).2) (add_le_add ((win_56_1_z3v8).2) (add_le_add ((win_56_2_z3v8).2) (add_le_add ((win_56_3_z3v8).2) (add_le_add ((win_56_4_z3v8).2) (add_le_add ((win_56_5_z3v8).2) (add_le_add ((win_56_6_z3v8).2) (add_le_add ((win_56_7_z3v8).2) (add_le_add ((win_56_8_z3v8).2) (add_le_add ((win_56_9_z3v8).2) (add_le_add ((win_56_10_z3v8).2) (add_le_add ((win_56_11_z3v8).2) (add_le_add ((win_56_12_z3v8).2) (add_le_add ((win_56_13_z3v8).2) (add_le_add ((win_56_14_z3v8).2) (add_le_add ((win_56_15_z3v8).2) (add_le_add ((win_56_16_z3v8).2) (add_le_add ((win_56_17_z3v8).2) (add_le_add ((win_56_18_z3v8).2) ((win_56_19_z3v8).2))))))))))))))))))))
    have hc : ((49598.837760891291723 : ℝ) + ((50814.587385157203028 : ℝ) + ((50406.723414314176788 : ℝ) + ((51354.979290881509805 : ℝ) + ((48734.340690161408161 : ℝ) + ((50432.113906136164549 : ℝ) + ((49863.544688601885448 : ℝ) + ((49437.676128308515048 : ℝ) + ((48976.069511810418808 : ℝ) + ((50210.113312346058636 : ℝ) + ((49802.049105812207898 : ℝ) + ((50393.599258890013191 : ℝ) + ((50110.457981921990382 : ℝ) + ((51184.110426457119832 : ℝ) + ((50401.056044727030774 : ℝ) + ((50439.264369780260008 : ℝ) + ((49834.651169690729208 : ℝ) + ((49801.423032017389324 : ℝ) + ((50518.155877910611350 : ℝ) + (49145.572491948648655 : ℝ)))))))))))))))))))) ≤ (1001459.325848 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
