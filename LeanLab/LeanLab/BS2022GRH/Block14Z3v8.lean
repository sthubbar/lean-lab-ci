import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB14AZ3v8
import LeanLab.BS2022GRH.ChunksB14BZ3v8
import LeanLab.BS2022GRH.ChunksB14CZ3v8
import LeanLab.BS2022GRH.ChunksB14DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_14_z3v8 : (999703.426649 : ℝ) ≤
    ∑ p ∈ (Ico 14000000 15000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 14000000 15000000).filter Nat.Prime, log (p : ℝ)) ≤ 999703.426650 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14000000) (b := 14050000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14050000) (b := 14100000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14100000) (b := 14150000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14150000) (b := 14200000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14200000) (b := 14250000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14250000) (b := 14300000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14300000) (b := 14350000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14350000) (b := 14400000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14400000) (b := 14450000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14450000) (b := 14500000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14500000) (b := 14550000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14550000) (b := 14600000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14600000) (b := 14650000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14650000) (b := 14700000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14700000) (b := 14750000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14750000) (b := 14800000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14800000) (b := 14850000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14850000) (b := 14900000) (c := 15000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 14900000) (b := 14950000) (c := 15000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_14_0_z3v8).1) (add_le_add ((win_14_1_z3v8).1) (add_le_add ((win_14_2_z3v8).1) (add_le_add ((win_14_3_z3v8).1) (add_le_add ((win_14_4_z3v8).1) (add_le_add ((win_14_5_z3v8).1) (add_le_add ((win_14_6_z3v8).1) (add_le_add ((win_14_7_z3v8).1) (add_le_add ((win_14_8_z3v8).1) (add_le_add ((win_14_9_z3v8).1) (add_le_add ((win_14_10_z3v8).1) (add_le_add ((win_14_11_z3v8).1) (add_le_add ((win_14_12_z3v8).1) (add_le_add ((win_14_13_z3v8).1) (add_le_add ((win_14_14_z3v8).1) (add_le_add ((win_14_15_z3v8).1) (add_le_add ((win_14_16_z3v8).1) (add_le_add ((win_14_17_z3v8).1) (add_le_add ((win_14_18_z3v8).1) ((win_14_19_z3v8).1))))))))))))))))))))
    have hc : (999703.426649 : ℝ) ≤ ((49714.624022112829059 : ℝ) + ((50186.273595393846326 : ℝ) + ((50312.300046060822608 : ℝ) + ((49236.275261397903974 : ℝ) + ((50136.248124617886354 : ℝ) + ((50344.589104609143844 : ℝ) + ((50042.217248050460528 : ℝ) + ((51272.355755938151884 : ℝ) + ((49535.863742657165300 : ℝ) + ((49612.162610212436869 : ℝ) + ((49952.388268458721907 : ℝ) + ((50589.618549463781255 : ℝ) + ((48752.296808110748699 : ℝ) + ((50495.035593504636626 : ℝ) + ((50059.838925417504557 : ℝ) + ((50383.744715530630517 : ℝ) + ((50245.475754361475899 : ℝ) + ((49562.093898823619011 : ℝ) + ((49968.667201520214976 : ℝ) + (49301.357422983758848 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_14_0_z3v8).2) (add_le_add ((win_14_1_z3v8).2) (add_le_add ((win_14_2_z3v8).2) (add_le_add ((win_14_3_z3v8).2) (add_le_add ((win_14_4_z3v8).2) (add_le_add ((win_14_5_z3v8).2) (add_le_add ((win_14_6_z3v8).2) (add_le_add ((win_14_7_z3v8).2) (add_le_add ((win_14_8_z3v8).2) (add_le_add ((win_14_9_z3v8).2) (add_le_add ((win_14_10_z3v8).2) (add_le_add ((win_14_11_z3v8).2) (add_le_add ((win_14_12_z3v8).2) (add_le_add ((win_14_13_z3v8).2) (add_le_add ((win_14_14_z3v8).2) (add_le_add ((win_14_15_z3v8).2) (add_le_add ((win_14_16_z3v8).2) (add_le_add ((win_14_17_z3v8).2) (add_le_add ((win_14_18_z3v8).2) ((win_14_19_z3v8).2))))))))))))))))))))
    have hc : ((49714.624022112831126 : ℝ) + ((50186.273595393848413 : ℝ) + ((50312.300046060824699 : ℝ) + ((49236.275261397906020 : ℝ) + ((50136.248124617888437 : ℝ) + ((50344.589104609145935 : ℝ) + ((50042.217248050462606 : ℝ) + ((51272.355755938154013 : ℝ) + ((49535.863742657167357 : ℝ) + ((49612.162610212438928 : ℝ) + ((49952.388268458723980 : ℝ) + ((50589.618549463783354 : ℝ) + ((48752.296808110750721 : ℝ) + ((50495.035593504638720 : ℝ) + ((50059.838925417506633 : ℝ) + ((50383.744715530632605 : ℝ) + ((50245.475754361477982 : ℝ) + ((49562.093898823621065 : ℝ) + ((49968.667201520217046 : ℝ) + (49301.357422983760890 : ℝ)))))))))))))))))))) ≤ (999703.426650 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
