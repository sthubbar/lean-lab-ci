import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB78AZ3v8
import LeanLab.BS2022GRH.ChunksB78BZ3v8
import LeanLab.BS2022GRH.ChunksB78CZ3v8
import LeanLab.BS2022GRH.ChunksB78DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_78_z3v8 : (998005.156451 : ℝ) ≤
    ∑ p ∈ (Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 78000000 79000000).filter Nat.Prime, log (p : ℝ)) ≤ 998005.156452 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78000000) (b := 78050000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78050000) (b := 78100000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78100000) (b := 78150000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78150000) (b := 78200000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78200000) (b := 78250000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78250000) (b := 78300000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78300000) (b := 78350000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78350000) (b := 78400000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78400000) (b := 78450000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78450000) (b := 78500000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78500000) (b := 78550000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78550000) (b := 78600000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78600000) (b := 78650000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78650000) (b := 78700000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78700000) (b := 78750000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78750000) (b := 78800000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78800000) (b := 78850000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78850000) (b := 78900000) (c := 79000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 78900000) (b := 78950000) (c := 79000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_78_0_z3v8).1) (add_le_add ((win_78_1_z3v8).1) (add_le_add ((win_78_2_z3v8).1) (add_le_add ((win_78_3_z3v8).1) (add_le_add ((win_78_4_z3v8).1) (add_le_add ((win_78_5_z3v8).1) (add_le_add ((win_78_6_z3v8).1) (add_le_add ((win_78_7_z3v8).1) (add_le_add ((win_78_8_z3v8).1) (add_le_add ((win_78_9_z3v8).1) (add_le_add ((win_78_10_z3v8).1) (add_le_add ((win_78_11_z3v8).1) (add_le_add ((win_78_12_z3v8).1) (add_le_add ((win_78_13_z3v8).1) (add_le_add ((win_78_14_z3v8).1) (add_le_add ((win_78_15_z3v8).1) (add_le_add ((win_78_16_z3v8).1) (add_le_add ((win_78_17_z3v8).1) (add_le_add ((win_78_18_z3v8).1) ((win_78_19_z3v8).1))))))))))))))))))))
    have hc : (998005.156451 : ℝ) ≤ ((50519.664025386617479 : ℝ) + ((49340.184271458378855 : ℝ) + ((50886.692840666700280 : ℝ) + ((49743.501159574249324 : ℝ) + ((49636.192809875447319 : ℝ) + ((49274.429394280273859 : ℝ) + ((49403.392203637110318 : ℝ) + ((50423.036431395702377 : ℝ) + ((48988.780083502743220 : ℝ) + ((49499.484874912318994 : ℝ) + ((50882.818460382309414 : ℝ) + ((50557.370640618748046 : ℝ) + ((49195.628591989655772 : ℝ) + ((49833.662295937954685 : ℝ) + ((51253.576167250862814 : ℝ) + ((50055.349301996224491 : ℝ) + ((49347.960596558343691 : ℝ) + ((49658.808499865995639 : ℝ) + ((49696.900699512587305 : ℝ) + (49807.723102427898263 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_78_0_z3v8).2) (add_le_add ((win_78_1_z3v8).2) (add_le_add ((win_78_2_z3v8).2) (add_le_add ((win_78_3_z3v8).2) (add_le_add ((win_78_4_z3v8).2) (add_le_add ((win_78_5_z3v8).2) (add_le_add ((win_78_6_z3v8).2) (add_le_add ((win_78_7_z3v8).2) (add_le_add ((win_78_8_z3v8).2) (add_le_add ((win_78_9_z3v8).2) (add_le_add ((win_78_10_z3v8).2) (add_le_add ((win_78_11_z3v8).2) (add_le_add ((win_78_12_z3v8).2) (add_le_add ((win_78_13_z3v8).2) (add_le_add ((win_78_14_z3v8).2) (add_le_add ((win_78_15_z3v8).2) (add_le_add ((win_78_16_z3v8).2) (add_le_add ((win_78_17_z3v8).2) (add_le_add ((win_78_18_z3v8).2) ((win_78_19_z3v8).2))))))))))))))))))))
    have hc : ((50519.664025386619624 : ℝ) + ((49340.184271458380950 : ℝ) + ((50886.692840666702440 : ℝ) + ((49743.501159574251435 : ℝ) + ((49636.192809875449425 : ℝ) + ((49274.429394280275950 : ℝ) + ((49403.392203637112415 : ℝ) + ((50423.036431395704517 : ℝ) + ((48988.780083502745299 : ℝ) + ((49499.484874912321094 : ℝ) + ((50882.818460382311573 : ℝ) + ((50557.370640618750191 : ℝ) + ((49195.628591989657860 : ℝ) + ((49833.662295937956799 : ℝ) + ((51253.576167250864988 : ℝ) + ((50055.349301996226615 : ℝ) + ((49347.960596558345784 : ℝ) + ((49658.808499865997746 : ℝ) + ((49696.900699512589413 : ℝ) + (49807.723102427900375 : ℝ)))))))))))))))))))) ≤ (998005.156452 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
