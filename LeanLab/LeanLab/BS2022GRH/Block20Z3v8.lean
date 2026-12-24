import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB20AZ3v8
import LeanLab.BS2022GRH.ChunksB20BZ3v8
import LeanLab.BS2022GRH.ChunksB20CZ3v8
import LeanLab.BS2022GRH.ChunksB20DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_20_z3v8 : (998970.493169 : ℝ) ≤
    ∑ p ∈ (Ico 20000000 21000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 20000000 21000000).filter Nat.Prime, log (p : ℝ)) ≤ 998970.493170 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20000000) (b := 20050000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20050000) (b := 20100000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20100000) (b := 20150000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20150000) (b := 20200000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20200000) (b := 20250000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20250000) (b := 20300000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20300000) (b := 20350000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20350000) (b := 20400000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20400000) (b := 20450000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20450000) (b := 20500000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20500000) (b := 20550000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20550000) (b := 20600000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20600000) (b := 20650000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20650000) (b := 20700000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20700000) (b := 20750000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20750000) (b := 20800000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20800000) (b := 20850000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20850000) (b := 20900000) (c := 21000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 20900000) (b := 20950000) (c := 21000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_20_0_z3v8).1) (add_le_add ((win_20_1_z3v8).1) (add_le_add ((win_20_2_z3v8).1) (add_le_add ((win_20_3_z3v8).1) (add_le_add ((win_20_4_z3v8).1) (add_le_add ((win_20_5_z3v8).1) (add_le_add ((win_20_6_z3v8).1) (add_le_add ((win_20_7_z3v8).1) (add_le_add ((win_20_8_z3v8).1) (add_le_add ((win_20_9_z3v8).1) (add_le_add ((win_20_10_z3v8).1) (add_le_add ((win_20_11_z3v8).1) (add_le_add ((win_20_12_z3v8).1) (add_le_add ((win_20_13_z3v8).1) (add_le_add ((win_20_14_z3v8).1) (add_le_add ((win_20_15_z3v8).1) (add_le_add ((win_20_16_z3v8).1) (add_le_add ((win_20_17_z3v8).1) (add_le_add ((win_20_18_z3v8).1) ((win_20_19_z3v8).1))))))))))))))))))))
    have hc : (998970.493169 : ℝ) ≤ ((50302.971518758434505 : ℝ) + ((50075.015640811738616 : ℝ) + ((49678.818032270560880 : ℝ) + ((50157.085094399718755 : ℝ) + ((49508.433477654670422 : ℝ) + ((49683.914116829833359 : ℝ) + ((49876.291165737630617 : ℝ) + ((50203.326455460238327 : ℝ) + ((49049.235541344485137 : ℝ) + ((50049.589247571031722 : ℝ) + ((50275.727214183144962 : ℝ) + ((50468.267706844221153 : ℝ) + ((49279.743405273142757 : ℝ) + ((50988.110076752679321 : ℝ) + ((50237.280810591935610 : ℝ) + ((49941.208102571049500 : ℝ) + ((49543.924307808765729 : ℝ) + ((50241.958087651925331 : ℝ) + ((49372.559177140216890 : ℝ) + (50037.033989511666828 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_20_0_z3v8).2) (add_le_add ((win_20_1_z3v8).2) (add_le_add ((win_20_2_z3v8).2) (add_le_add ((win_20_3_z3v8).2) (add_le_add ((win_20_4_z3v8).2) (add_le_add ((win_20_5_z3v8).2) (add_le_add ((win_20_6_z3v8).2) (add_le_add ((win_20_7_z3v8).2) (add_le_add ((win_20_8_z3v8).2) (add_le_add ((win_20_9_z3v8).2) (add_le_add ((win_20_10_z3v8).2) (add_le_add ((win_20_11_z3v8).2) (add_le_add ((win_20_12_z3v8).2) (add_le_add ((win_20_13_z3v8).2) (add_le_add ((win_20_14_z3v8).2) (add_le_add ((win_20_15_z3v8).2) (add_le_add ((win_20_16_z3v8).2) (add_le_add ((win_20_17_z3v8).2) (add_le_add ((win_20_18_z3v8).2) ((win_20_19_z3v8).2))))))))))))))))))))
    have hc : ((50302.971518758436639 : ℝ) + ((50075.015640811740740 : ℝ) + ((49678.818032270562987 : ℝ) + ((50157.085094399720882 : ℝ) + ((49508.433477654672522 : ℝ) + ((49683.914116829835465 : ℝ) + ((49876.291165737632731 : ℝ) + ((50203.326455460240455 : ℝ) + ((49049.235541344487216 : ℝ) + ((50049.589247571033843 : ℝ) + ((50275.727214183147092 : ℝ) + ((50468.267706844223291 : ℝ) + ((49279.743405273144844 : ℝ) + ((50988.110076752681480 : ℝ) + ((50237.280810591937737 : ℝ) + ((49941.208102571051614 : ℝ) + ((49543.924307808767826 : ℝ) + ((50241.958087651927458 : ℝ) + ((49372.559177140218980 : ℝ) + (50037.033989511668945 : ℝ)))))))))))))))))))) ≤ (998970.493170 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
