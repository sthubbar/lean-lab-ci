import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB87AZ3v8
import LeanLab.BS2022GRH.ChunksB87BZ3v8
import LeanLab.BS2022GRH.ChunksB87CZ3v8
import LeanLab.BS2022GRH.ChunksB87DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_87_z3v8 : (999429.064771 : ℝ) ≤
    ∑ p ∈ (Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 87000000 88000000).filter Nat.Prime, log (p : ℝ)) ≤ 999429.064772 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87000000) (b := 87050000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87050000) (b := 87100000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87100000) (b := 87150000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87150000) (b := 87200000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87200000) (b := 87250000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87250000) (b := 87300000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87300000) (b := 87350000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87350000) (b := 87400000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87400000) (b := 87450000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87450000) (b := 87500000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87500000) (b := 87550000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87550000) (b := 87600000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87600000) (b := 87650000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87650000) (b := 87700000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87700000) (b := 87750000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87750000) (b := 87800000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87800000) (b := 87850000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87850000) (b := 87900000) (c := 88000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 87900000) (b := 87950000) (c := 88000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_87_0_z3v8).1) (add_le_add ((win_87_1_z3v8).1) (add_le_add ((win_87_2_z3v8).1) (add_le_add ((win_87_3_z3v8).1) (add_le_add ((win_87_4_z3v8).1) (add_le_add ((win_87_5_z3v8).1) (add_le_add ((win_87_6_z3v8).1) (add_le_add ((win_87_7_z3v8).1) (add_le_add ((win_87_8_z3v8).1) (add_le_add ((win_87_9_z3v8).1) (add_le_add ((win_87_10_z3v8).1) (add_le_add ((win_87_11_z3v8).1) (add_le_add ((win_87_12_z3v8).1) (add_le_add ((win_87_13_z3v8).1) (add_le_add ((win_87_14_z3v8).1) (add_le_add ((win_87_15_z3v8).1) (add_le_add ((win_87_16_z3v8).1) (add_le_add ((win_87_17_z3v8).1) (add_le_add ((win_87_18_z3v8).1) ((win_87_19_z3v8).1))))))))))))))))))))
    have hc : (999429.064771 : ℝ) ≤ ((50530.629388344211664 : ℝ) + ((50312.835341576782318 : ℝ) + ((48815.229296293342546 : ℝ) + ((50407.408209975193790 : ℝ) + ((50555.259150998049669 : ℝ) + ((49843.752285240035830 : ℝ) + ((49772.168770043365625 : ℝ) + ((49353.151259323447892 : ℝ) + ((49098.700798475374298 : ℝ) + ((50160.863214676000557 : ℝ) + ((50637.904338158191078 : ℝ) + ((49761.666163596081186 : ℝ) + ((50183.851840184632892 : ℝ) + ((49709.903439625174682 : ℝ) + ((49510.265071139134178 : ℝ) + ((49822.742222425927528 : ℝ) + ((50098.654797530403147 : ℝ) + ((50502.627036018250809 : ℝ) + ((49918.853807007671037 : ℝ) + (50432.598340701123914 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_87_0_z3v8).2) (add_le_add ((win_87_1_z3v8).2) (add_le_add ((win_87_2_z3v8).2) (add_le_add ((win_87_3_z3v8).2) (add_le_add ((win_87_4_z3v8).2) (add_le_add ((win_87_5_z3v8).2) (add_le_add ((win_87_6_z3v8).2) (add_le_add ((win_87_7_z3v8).2) (add_le_add ((win_87_8_z3v8).2) (add_le_add ((win_87_9_z3v8).2) (add_le_add ((win_87_10_z3v8).2) (add_le_add ((win_87_11_z3v8).2) (add_le_add ((win_87_12_z3v8).2) (add_le_add ((win_87_13_z3v8).2) (add_le_add ((win_87_14_z3v8).2) (add_le_add ((win_87_15_z3v8).2) (add_le_add ((win_87_16_z3v8).2) (add_le_add ((win_87_17_z3v8).2) (add_le_add ((win_87_18_z3v8).2) ((win_87_19_z3v8).2))))))))))))))))))))
    have hc : ((50530.629388344213796 : ℝ) + ((50312.835341576784441 : ℝ) + ((48815.229296293344606 : ℝ) + ((50407.408209975195917 : ℝ) + ((50555.259150998051802 : ℝ) + ((49843.752285240037933 : ℝ) + ((49772.168770043367725 : ℝ) + ((49353.151259323449974 : ℝ) + ((49098.700798475376369 : ℝ) + ((50160.863214676002673 : ℝ) + ((50637.904338158193214 : ℝ) + ((49761.666163596083285 : ℝ) + ((50183.851840184635009 : ℝ) + ((49709.903439625176779 : ℝ) + ((49510.265071139136266 : ℝ) + ((49822.742222425929630 : ℝ) + ((50098.654797530405260 : ℝ) + ((50502.627036018252939 : ℝ) + ((49918.853807007673142 : ℝ) + (50432.598340701126041 : ℝ)))))))))))))))))))) ≤ (999429.064772 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
