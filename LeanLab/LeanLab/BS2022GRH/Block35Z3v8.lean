import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB35AZ3v8
import LeanLab.BS2022GRH.ChunksB35BZ3v8
import LeanLab.BS2022GRH.ChunksB35CZ3v8
import LeanLab.BS2022GRH.ChunksB35DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_35_z3v8 : (999412.134546 : ℝ) ≤
    ∑ p ∈ (Ico 35000000 36000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 35000000 36000000).filter Nat.Prime, log (p : ℝ)) ≤ 999412.134547 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35000000) (b := 35050000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35050000) (b := 35100000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35100000) (b := 35150000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35150000) (b := 35200000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35200000) (b := 35250000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35250000) (b := 35300000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35300000) (b := 35350000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35350000) (b := 35400000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35400000) (b := 35450000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35450000) (b := 35500000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35500000) (b := 35550000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35550000) (b := 35600000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35600000) (b := 35650000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35650000) (b := 35700000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35700000) (b := 35750000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35750000) (b := 35800000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35800000) (b := 35850000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35850000) (b := 35900000) (c := 36000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 35900000) (b := 35950000) (c := 36000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_35_0_z3v8).1) (add_le_add ((win_35_1_z3v8).1) (add_le_add ((win_35_2_z3v8).1) (add_le_add ((win_35_3_z3v8).1) (add_le_add ((win_35_4_z3v8).1) (add_le_add ((win_35_5_z3v8).1) (add_le_add ((win_35_6_z3v8).1) (add_le_add ((win_35_7_z3v8).1) (add_le_add ((win_35_8_z3v8).1) (add_le_add ((win_35_9_z3v8).1) (add_le_add ((win_35_10_z3v8).1) (add_le_add ((win_35_11_z3v8).1) (add_le_add ((win_35_12_z3v8).1) (add_le_add ((win_35_13_z3v8).1) (add_le_add ((win_35_14_z3v8).1) (add_le_add ((win_35_15_z3v8).1) (add_le_add ((win_35_16_z3v8).1) (add_le_add ((win_35_17_z3v8).1) (add_le_add ((win_35_18_z3v8).1) ((win_35_19_z3v8).1))))))))))))))))))))
    have hc : (999412.134546 : ℝ) ≤ ((49682.708045141537537 : ℝ) + ((49252.462747917546977 : ℝ) + ((50194.699399321926101 : ℝ) + ((49938.168052120359621 : ℝ) + ((50619.979997304217860 : ℝ) + ((49564.004905539046888 : ℝ) + ((50541.327848316104356 : ℝ) + ((49867.594104087639812 : ℝ) + ((50271.408225820995919 : ℝ) + ((49562.745041604453868 : ℝ) + ((50505.605483792773957 : ℝ) + ((49431.674432782059462 : ℝ) + ((50339.880997772918680 : ℝ) + ((50117.863720021182660 : ℝ) + ((50034.981920863659528 : ℝ) + ((50195.507957430559129 : ℝ) + ((49834.271760662562515 : ℝ) + ((49298.989741637865704 : ℝ) + ((49598.685870498013267 : ℝ) + (50559.574293704520173 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_35_0_z3v8).2) (add_le_add ((win_35_1_z3v8).2) (add_le_add ((win_35_2_z3v8).2) (add_le_add ((win_35_3_z3v8).2) (add_le_add ((win_35_4_z3v8).2) (add_le_add ((win_35_5_z3v8).2) (add_le_add ((win_35_6_z3v8).2) (add_le_add ((win_35_7_z3v8).2) (add_le_add ((win_35_8_z3v8).2) (add_le_add ((win_35_9_z3v8).2) (add_le_add ((win_35_10_z3v8).2) (add_le_add ((win_35_11_z3v8).2) (add_le_add ((win_35_12_z3v8).2) (add_le_add ((win_35_13_z3v8).2) (add_le_add ((win_35_14_z3v8).2) (add_le_add ((win_35_15_z3v8).2) (add_le_add ((win_35_16_z3v8).2) (add_le_add ((win_35_17_z3v8).2) (add_le_add ((win_35_18_z3v8).2) ((win_35_19_z3v8).2))))))))))))))))))))
    have hc : ((49682.708045141539660 : ℝ) + ((49252.462747917549082 : ℝ) + ((50194.699399321928245 : ℝ) + ((49938.168052120361755 : ℝ) + ((50619.979997304220023 : ℝ) + ((49564.004905539049005 : ℝ) + ((50541.327848316106515 : ℝ) + ((49867.594104087641941 : ℝ) + ((50271.408225820998066 : ℝ) + ((49562.745041604455985 : ℝ) + ((50505.605483792776114 : ℝ) + ((49431.674432782061572 : ℝ) + ((50339.880997772920829 : ℝ) + ((50117.863720021184800 : ℝ) + ((50034.981920863661664 : ℝ) + ((50195.507957430561271 : ℝ) + ((49834.271760662564642 : ℝ) + ((49298.989741637867808 : ℝ) + ((49598.685870498015384 : ℝ) + (50559.574293704522330 : ℝ)))))))))))))))))))) ≤ (999412.134547 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
