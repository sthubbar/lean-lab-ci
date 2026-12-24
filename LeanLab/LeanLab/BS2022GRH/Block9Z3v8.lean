import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB9AZ3v8
import LeanLab.BS2022GRH.ChunksB9BZ3v8
import LeanLab.BS2022GRH.ChunksB9CZ3v8
import LeanLab.BS2022GRH.ChunksB9DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_9_z3v8 : (997553.74779 : ℝ) ≤
    ∑ p ∈ (Ico 9000000 10000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 9000000 10000000).filter Nat.Prime, log (p : ℝ)) ≤ 997553.747791 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9000000) (b := 9050000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9050000) (b := 9100000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9100000) (b := 9150000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9150000) (b := 9200000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9200000) (b := 9250000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9250000) (b := 9300000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9300000) (b := 9350000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9350000) (b := 9400000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9400000) (b := 9450000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9450000) (b := 9500000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9500000) (b := 9550000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9550000) (b := 9600000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9600000) (b := 9650000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9650000) (b := 9700000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9700000) (b := 9750000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9750000) (b := 9800000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9800000) (b := 9850000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9850000) (b := 9900000) (c := 10000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 9900000) (b := 9950000) (c := 10000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_9_0_z3v8).1) (add_le_add ((win_9_1_z3v8).1) (add_le_add ((win_9_2_z3v8).1) (add_le_add ((win_9_3_z3v8).1) (add_le_add ((win_9_4_z3v8).1) (add_le_add ((win_9_5_z3v8).1) (add_le_add ((win_9_6_z3v8).1) (add_le_add ((win_9_7_z3v8).1) (add_le_add ((win_9_8_z3v8).1) (add_le_add ((win_9_9_z3v8).1) (add_le_add ((win_9_10_z3v8).1) (add_le_add ((win_9_11_z3v8).1) (add_le_add ((win_9_12_z3v8).1) (add_le_add ((win_9_13_z3v8).1) (add_le_add ((win_9_14_z3v8).1) (add_le_add ((win_9_15_z3v8).1) (add_le_add ((win_9_16_z3v8).1) (add_le_add ((win_9_17_z3v8).1) (add_le_add ((win_9_18_z3v8).1) ((win_9_19_z3v8).1))))))))))))))))))))
    have hc : (997553.74779 : ℝ) ≤ ((49119.683018050897460 : ℝ) + ((49921.599759387333758 : ℝ) + ((49938.698559509811031 : ℝ) + ((50164.159781631237196 : ℝ) + ((50357.540791563982224 : ℝ) + ((50053.647063388585342 : ℝ) + ((50086.503554203398415 : ℝ) + ((49798.114133992059789 : ℝ) + ((49702.252821827182559 : ℝ) + ((49525.853903228830299 : ℝ) + ((50120.511623840583196 : ℝ) + ((50699.524433425577876 : ℝ) + ((50024.554719902293254 : ℝ) + ((49734.954062745133073 : ℝ) + ((50217.576232028192283 : ℝ) + ((49734.658138764379960 : ℝ) + ((49750.299763911628688 : ℝ) + ((49766.060662922309935 : ℝ) + ((49539.998439732717791 : ℝ) + (49297.556326821400703 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_9_0_z3v8).2) (add_le_add ((win_9_1_z3v8).2) (add_le_add ((win_9_2_z3v8).2) (add_le_add ((win_9_3_z3v8).2) (add_le_add ((win_9_4_z3v8).2) (add_le_add ((win_9_5_z3v8).2) (add_le_add ((win_9_6_z3v8).2) (add_le_add ((win_9_7_z3v8).2) (add_le_add ((win_9_8_z3v8).2) (add_le_add ((win_9_9_z3v8).2) (add_le_add ((win_9_10_z3v8).2) (add_le_add ((win_9_11_z3v8).2) (add_le_add ((win_9_12_z3v8).2) (add_le_add ((win_9_13_z3v8).2) (add_le_add ((win_9_14_z3v8).2) (add_le_add ((win_9_15_z3v8).2) (add_le_add ((win_9_16_z3v8).2) (add_le_add ((win_9_17_z3v8).2) (add_le_add ((win_9_18_z3v8).2) ((win_9_19_z3v8).2))))))))))))))))))))
    have hc : ((49119.683018050899627 : ℝ) + ((49921.599759387335919 : ℝ) + ((49938.698559509813175 : ℝ) + ((50164.159781631239341 : ℝ) + ((50357.540791563984374 : ℝ) + ((50053.647063388587477 : ℝ) + ((50086.503554203400551 : ℝ) + ((49798.114133992061912 : ℝ) + ((49702.252821827184677 : ℝ) + ((49525.853903228832409 : ℝ) + ((50120.511623840585330 : ℝ) + ((50699.524433425580034 : ℝ) + ((50024.554719902295383 : ℝ) + ((49734.954062745135189 : ℝ) + ((50217.576232028194419 : ℝ) + ((49734.658138764382075 : ℝ) + ((49750.299763911630803 : ℝ) + ((49766.060662922312049 : ℝ) + ((49539.998439732719895 : ℝ) + (49297.556326821402797 : ℝ)))))))))))))))))))) ≤ (997553.747791 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
