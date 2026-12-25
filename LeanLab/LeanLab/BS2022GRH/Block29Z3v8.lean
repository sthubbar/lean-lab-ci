import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB29AZ3v8
import LeanLab.BS2022GRH.ChunksB29BZ3v8
import LeanLab.BS2022GRH.ChunksB29CZ3v8
import LeanLab.BS2022GRH.ChunksB29DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_29_z3v8 : (1000740.685159 : ℝ) ≤
    ∑ p ∈ (Ico 29000000 30000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 29000000 30000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000740.685160 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29000000) (b := 29050000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29050000) (b := 29100000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29100000) (b := 29150000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29150000) (b := 29200000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29200000) (b := 29250000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29250000) (b := 29300000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29300000) (b := 29350000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29350000) (b := 29400000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29400000) (b := 29450000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29450000) (b := 29500000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29500000) (b := 29550000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29550000) (b := 29600000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29600000) (b := 29650000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29650000) (b := 29700000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29700000) (b := 29750000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29750000) (b := 29800000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29800000) (b := 29850000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29850000) (b := 29900000) (c := 30000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 29900000) (b := 29950000) (c := 30000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_29_0_z3v8).1) (add_le_add ((win_29_1_z3v8).1) (add_le_add ((win_29_2_z3v8).1) (add_le_add ((win_29_3_z3v8).1) (add_le_add ((win_29_4_z3v8).1) (add_le_add ((win_29_5_z3v8).1) (add_le_add ((win_29_6_z3v8).1) (add_le_add ((win_29_7_z3v8).1) (add_le_add ((win_29_8_z3v8).1) (add_le_add ((win_29_9_z3v8).1) (add_le_add ((win_29_10_z3v8).1) (add_le_add ((win_29_11_z3v8).1) (add_le_add ((win_29_12_z3v8).1) (add_le_add ((win_29_13_z3v8).1) (add_le_add ((win_29_14_z3v8).1) (add_le_add ((win_29_15_z3v8).1) (add_le_add ((win_29_16_z3v8).1) (add_le_add ((win_29_17_z3v8).1) (add_le_add ((win_29_18_z3v8).1) ((win_29_19_z3v8).1))))))))))))))))))))
    have hc : (1000740.685159 : ℝ) ≤ ((50124.769657044913878 : ℝ) + ((49476.760290660936709 : ℝ) + ((49876.984699536025837 : ℝ) + ((49813.232498021752014 : ℝ) + ((48821.103355045400086 : ℝ) + ((51404.815514028356847 : ℝ) + ((50275.122103428878385 : ℝ) + ((50176.888270755367862 : ℝ) + ((48978.067253840743656 : ℝ) + ((50066.452522756436061 : ℝ) + ((50105.787753526661559 : ℝ) + ((50127.937205655744599 : ℝ) + ((49651.124132996536355 : ℝ) + ((50636.721797106866728 : ℝ) + ((50177.039376225141573 : ℝ) + ((48874.073130570039115 : ℝ) + ((50152.450571618038530 : ℝ) + ((51241.698255402078612 : ℝ) + ((50523.727017008892849 : ℝ) + (50235.929754346303875 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_29_0_z3v8).2) (add_le_add ((win_29_1_z3v8).2) (add_le_add ((win_29_2_z3v8).2) (add_le_add ((win_29_3_z3v8).2) (add_le_add ((win_29_4_z3v8).2) (add_le_add ((win_29_5_z3v8).2) (add_le_add ((win_29_6_z3v8).2) (add_le_add ((win_29_7_z3v8).2) (add_le_add ((win_29_8_z3v8).2) (add_le_add ((win_29_9_z3v8).2) (add_le_add ((win_29_10_z3v8).2) (add_le_add ((win_29_11_z3v8).2) (add_le_add ((win_29_12_z3v8).2) (add_le_add ((win_29_13_z3v8).2) (add_le_add ((win_29_14_z3v8).2) (add_le_add ((win_29_15_z3v8).2) (add_le_add ((win_29_16_z3v8).2) (add_le_add ((win_29_17_z3v8).2) (add_le_add ((win_29_18_z3v8).2) ((win_29_19_z3v8).2))))))))))))))))))))
    have hc : ((50124.769657044915959 : ℝ) + ((49476.760290660938763 : ℝ) + ((49876.984699536027907 : ℝ) + ((49813.232498021754081 : ℝ) + ((48821.103355045402112 : ℝ) + ((51404.815514028358980 : ℝ) + ((50275.122103428880471 : ℝ) + ((50176.888270755369943 : ℝ) + ((48978.067253840745687 : ℝ) + ((50066.452522756438138 : ℝ) + ((50105.787753526663637 : ℝ) + ((50127.937205655746678 : ℝ) + ((49651.124132996538413 : ℝ) + ((50636.721797106868827 : ℝ) + ((50177.039376225143653 : ℝ) + ((48874.073130570041141 : ℝ) + ((50152.450571618040608 : ℝ) + ((51241.698255402080735 : ℝ) + ((50523.727017008894943 : ℝ) + (50235.929754346305957 : ℝ)))))))))))))))))))) ≤ (1000740.685160 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
