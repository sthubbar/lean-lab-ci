import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB54AZ3v8
import LeanLab.BS2022GRH.ChunksB54BZ3v8
import LeanLab.BS2022GRH.ChunksB54CZ3v8
import LeanLab.BS2022GRH.ChunksB54DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_54_z3v8 : (997513.915074 : ℝ) ≤
    ∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 54000000 55000000).filter Nat.Prime, log (p : ℝ)) ≤ 997513.915075 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54000000) (b := 54050000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54050000) (b := 54100000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54100000) (b := 54150000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54150000) (b := 54200000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54200000) (b := 54250000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54250000) (b := 54300000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54300000) (b := 54350000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54350000) (b := 54400000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54400000) (b := 54450000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54450000) (b := 54500000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54500000) (b := 54550000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54550000) (b := 54600000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54600000) (b := 54650000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54650000) (b := 54700000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54700000) (b := 54750000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54750000) (b := 54800000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54800000) (b := 54850000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54850000) (b := 54900000) (c := 55000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 54900000) (b := 54950000) (c := 55000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_54_0_z3v8).1) (add_le_add ((win_54_1_z3v8).1) (add_le_add ((win_54_2_z3v8).1) (add_le_add ((win_54_3_z3v8).1) (add_le_add ((win_54_4_z3v8).1) (add_le_add ((win_54_5_z3v8).1) (add_le_add ((win_54_6_z3v8).1) (add_le_add ((win_54_7_z3v8).1) (add_le_add ((win_54_8_z3v8).1) (add_le_add ((win_54_9_z3v8).1) (add_le_add ((win_54_10_z3v8).1) (add_le_add ((win_54_11_z3v8).1) (add_le_add ((win_54_12_z3v8).1) (add_le_add ((win_54_13_z3v8).1) (add_le_add ((win_54_14_z3v8).1) (add_le_add ((win_54_15_z3v8).1) (add_le_add ((win_54_16_z3v8).1) (add_le_add ((win_54_17_z3v8).1) (add_le_add ((win_54_18_z3v8).1) ((win_54_19_z3v8).1))))))))))))))))))))
    have hc : (997513.915074 : ℝ) ≤ ((49675.836787671071941 : ℝ) + ((50426.268363708179983 : ℝ) + ((49859.065964127285492 : ℝ) + ((49558.919459223361662 : ℝ) + ((48902.570376793722604 : ℝ) + ((50347.663584602441849 : ℝ) + ((50172.167902785598134 : ℝ) + ((49444.498867943858752 : ℝ) + ((49518.301384802766711 : ℝ) + ((49431.774845187216399 : ℝ) + ((50734.751910016918536 : ℝ) + ((50309.818239153388945 : ℝ) + ((50544.005465112971193 : ℝ) + ((49531.019685431406891 : ℝ) + ((49569.207322098233770 : ℝ) + ((49999.398934658825587 : ℝ) + ((49378.255047367809612 : ℝ) + ((49024.369825420744254 : ℝ) + ((50523.905357570548824 : ℝ) + (50562.115750761942277 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_54_0_z3v8).2) (add_le_add ((win_54_1_z3v8).2) (add_le_add ((win_54_2_z3v8).2) (add_le_add ((win_54_3_z3v8).2) (add_le_add ((win_54_4_z3v8).2) (add_le_add ((win_54_5_z3v8).2) (add_le_add ((win_54_6_z3v8).2) (add_le_add ((win_54_7_z3v8).2) (add_le_add ((win_54_8_z3v8).2) (add_le_add ((win_54_9_z3v8).2) (add_le_add ((win_54_10_z3v8).2) (add_le_add ((win_54_11_z3v8).2) (add_le_add ((win_54_12_z3v8).2) (add_le_add ((win_54_13_z3v8).2) (add_le_add ((win_54_14_z3v8).2) (add_le_add ((win_54_15_z3v8).2) (add_le_add ((win_54_16_z3v8).2) (add_le_add ((win_54_17_z3v8).2) (add_le_add ((win_54_18_z3v8).2) ((win_54_19_z3v8).2))))))))))))))))))))
    have hc : ((49675.836787671074012 : ℝ) + ((50426.268363708182086 : ℝ) + ((49859.065964127287570 : ℝ) + ((49558.919459223363728 : ℝ) + ((48902.570376793724642 : ℝ) + ((50347.663584602443947 : ℝ) + ((50172.167902785600225 : ℝ) + ((49444.498867943860813 : ℝ) + ((49518.301384802768775 : ℝ) + ((49431.774845187218459 : ℝ) + ((50734.751910016920651 : ℝ) + ((50309.818239153391042 : ℝ) + ((50544.005465112973299 : ℝ) + ((49531.019685431408955 : ℝ) + ((49569.207322098235835 : ℝ) + ((49999.398934658827670 : ℝ) + ((49378.255047367811669 : ℝ) + ((49024.369825420746297 : ℝ) + ((50523.905357570550928 : ℝ) + (50562.115750761944384 : ℝ)))))))))))))))))))) ≤ (997513.915075 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
