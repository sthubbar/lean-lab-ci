import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB72AZ3v8
import LeanLab.BS2022GRH.ChunksB72BZ3v8
import LeanLab.BS2022GRH.ChunksB72CZ3v8
import LeanLab.BS2022GRH.ChunksB72DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_72_z3v8 : (1003250.155054 : ℝ) ≤
    ∑ p ∈ (Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 72000000 73000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003250.155055 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72000000) (b := 72050000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72050000) (b := 72100000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72100000) (b := 72150000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72150000) (b := 72200000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72200000) (b := 72250000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72250000) (b := 72300000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72300000) (b := 72350000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72350000) (b := 72400000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72400000) (b := 72450000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72450000) (b := 72500000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72500000) (b := 72550000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72550000) (b := 72600000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72600000) (b := 72650000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72650000) (b := 72700000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72700000) (b := 72750000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72750000) (b := 72800000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72800000) (b := 72850000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72850000) (b := 72900000) (c := 73000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 72900000) (b := 72950000) (c := 73000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_72_0_z3v8).1) (add_le_add ((win_72_1_z3v8).1) (add_le_add ((win_72_2_z3v8).1) (add_le_add ((win_72_3_z3v8).1) (add_le_add ((win_72_4_z3v8).1) (add_le_add ((win_72_5_z3v8).1) (add_le_add ((win_72_6_z3v8).1) (add_le_add ((win_72_7_z3v8).1) (add_le_add ((win_72_8_z3v8).1) (add_le_add ((win_72_9_z3v8).1) (add_le_add ((win_72_10_z3v8).1) (add_le_add ((win_72_11_z3v8).1) (add_le_add ((win_72_12_z3v8).1) (add_le_add ((win_72_13_z3v8).1) (add_le_add ((win_72_14_z3v8).1) (add_le_add ((win_72_15_z3v8).1) (add_le_add ((win_72_16_z3v8).1) (add_le_add ((win_72_17_z3v8).1) (add_le_add ((win_72_18_z3v8).1) ((win_72_19_z3v8).1))))))))))))))))))))
    have hc : (1003250.155054 : ℝ) ≤ ((50369.592262981951634 : ℝ) + ((50697.199084093373431 : ℝ) + ((50228.702820184361154 : ℝ) + ((50574.425279193377624 : ℝ) + ((50612.533372478026160 : ℝ) + ((50759.257338890170933 : ℝ) + ((49856.352029311762960 : ℝ) + ((49912.552497731632495 : ℝ) + ((50041.144519183296813 : ℝ) + ((49120.017731285524846 : ℝ) + ((50443.145731466236545 : ℝ) + ((49576.240275957591508 : ℝ) + ((49849.654623620500901 : ℝ) + ((50050.676340522222236 : ℝ) + ((50396.512417043766106 : ℝ) + ((48914.002537066585703 : ℝ) + ((51233.099075801387820 : ℝ) + ((49841.020120773266014 : ℝ) + ((50440.370418821574773 : ℝ) + (50333.656577971674826 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_72_0_z3v8).2) (add_le_add ((win_72_1_z3v8).2) (add_le_add ((win_72_2_z3v8).2) (add_le_add ((win_72_3_z3v8).2) (add_le_add ((win_72_4_z3v8).2) (add_le_add ((win_72_5_z3v8).2) (add_le_add ((win_72_6_z3v8).2) (add_le_add ((win_72_7_z3v8).2) (add_le_add ((win_72_8_z3v8).2) (add_le_add ((win_72_9_z3v8).2) (add_le_add ((win_72_10_z3v8).2) (add_le_add ((win_72_11_z3v8).2) (add_le_add ((win_72_12_z3v8).2) (add_le_add ((win_72_13_z3v8).2) (add_le_add ((win_72_14_z3v8).2) (add_le_add ((win_72_15_z3v8).2) (add_le_add ((win_72_16_z3v8).2) (add_le_add ((win_72_17_z3v8).2) (add_le_add ((win_72_18_z3v8).2) ((win_72_19_z3v8).2))))))))))))))))))))
    have hc : ((50369.592262981953782 : ℝ) + ((50697.199084093375592 : ℝ) + ((50228.702820184363295 : ℝ) + ((50574.425279193379780 : ℝ) + ((50612.533372478028317 : ℝ) + ((50759.257338890173097 : ℝ) + ((49856.352029311765085 : ℝ) + ((49912.552497731634622 : ℝ) + ((50041.144519183298946 : ℝ) + ((49120.017731285526940 : ℝ) + ((50443.145731466238695 : ℝ) + ((49576.240275957593621 : ℝ) + ((49849.654623620503025 : ℝ) + ((50050.676340522224369 : ℝ) + ((50396.512417043768253 : ℝ) + ((48914.002537066587788 : ℝ) + ((51233.099075801390003 : ℝ) + ((49841.020120773268138 : ℝ) + ((50440.370418821576922 : ℝ) + (50333.656577971676971 : ℝ)))))))))))))))))))) ≤ (1003250.155055 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
