import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB81AZ3v8
import LeanLab.BS2022GRH.ChunksB81BZ3v8
import LeanLab.BS2022GRH.ChunksB81CZ3v8
import LeanLab.BS2022GRH.ChunksB81DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_81_z3v8 : (1002267.875728 : ℝ) ≤
    ∑ p ∈ (Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 81000000 82000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002267.875729 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81000000) (b := 81050000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81050000) (b := 81100000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81100000) (b := 81150000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81150000) (b := 81200000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81200000) (b := 81250000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81250000) (b := 81300000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81300000) (b := 81350000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81350000) (b := 81400000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81400000) (b := 81450000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81450000) (b := 81500000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81500000) (b := 81550000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81550000) (b := 81600000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81600000) (b := 81650000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81650000) (b := 81700000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81700000) (b := 81750000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81750000) (b := 81800000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81800000) (b := 81850000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81850000) (b := 81900000) (c := 82000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 81900000) (b := 81950000) (c := 82000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_81_0_z3v8).1) (add_le_add ((win_81_1_z3v8).1) (add_le_add ((win_81_2_z3v8).1) (add_le_add ((win_81_3_z3v8).1) (add_le_add ((win_81_4_z3v8).1) (add_le_add ((win_81_5_z3v8).1) (add_le_add ((win_81_6_z3v8).1) (add_le_add ((win_81_7_z3v8).1) (add_le_add ((win_81_8_z3v8).1) (add_le_add ((win_81_9_z3v8).1) (add_le_add ((win_81_10_z3v8).1) (add_le_add ((win_81_11_z3v8).1) (add_le_add ((win_81_12_z3v8).1) (add_le_add ((win_81_13_z3v8).1) (add_le_add ((win_81_14_z3v8).1) (add_le_add ((win_81_15_z3v8).1) (add_le_add ((win_81_16_z3v8).1) (add_le_add ((win_81_17_z3v8).1) (add_le_add ((win_81_18_z3v8).1) ((win_81_19_z3v8).1))))))))))))))))))))
    have hc : (1002267.875728 : ℝ) ≤ ((50915.894601879256661 : ℝ) + ((50972.264544594834252 : ℝ) + ((50609.763727653401545 : ℝ) + ((49937.628360140580888 : ℝ) + ((50176.094025729800484 : ℝ) + ((49394.600811714317026 : ℝ) + ((49633.057414725206450 : ℝ) + ((50053.659942591707731 : ℝ) + ((50802.169316903137058 : ℝ) + ((50512.429704084825836 : ℝ) + ((48983.964473535334908 : ℝ) + ((50169.714162253284948 : ℝ) + ((49624.863668687887647 : ℝ) + ((50227.733597510902842 : ℝ) + ((50029.021858282225404 : ℝ) + ((49119.723583661735141 : ℝ) + ((50706.523036024901088 : ℝ) + ((50034.063469896637921 : ℝ) + ((49707.747896954294947 : ℝ) + (50656.957531604910655 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_81_0_z3v8).2) (add_le_add ((win_81_1_z3v8).2) (add_le_add ((win_81_2_z3v8).2) (add_le_add ((win_81_3_z3v8).2) (add_le_add ((win_81_4_z3v8).2) (add_le_add ((win_81_5_z3v8).2) (add_le_add ((win_81_6_z3v8).2) (add_le_add ((win_81_7_z3v8).2) (add_le_add ((win_81_8_z3v8).2) (add_le_add ((win_81_9_z3v8).2) (add_le_add ((win_81_10_z3v8).2) (add_le_add ((win_81_11_z3v8).2) (add_le_add ((win_81_12_z3v8).2) (add_le_add ((win_81_13_z3v8).2) (add_le_add ((win_81_14_z3v8).2) (add_le_add ((win_81_15_z3v8).2) (add_le_add ((win_81_16_z3v8).2) (add_le_add ((win_81_17_z3v8).2) (add_le_add ((win_81_18_z3v8).2) ((win_81_19_z3v8).2))))))))))))))))))))
    have hc : ((50915.894601879258818 : ℝ) + ((50972.264544594836411 : ℝ) + ((50609.763727653403689 : ℝ) + ((49937.628360140583003 : ℝ) + ((50176.094025729802610 : ℝ) + ((49394.600811714319118 : ℝ) + ((49633.057414725208552 : ℝ) + ((50053.659942591709851 : ℝ) + ((50802.169316903139209 : ℝ) + ((50512.429704084827975 : ℝ) + ((48983.964473535336982 : ℝ) + ((50169.714162253287073 : ℝ) + ((49624.863668687889748 : ℝ) + ((50227.733597510904968 : ℝ) + ((50029.021858282227522 : ℝ) + ((49119.723583661737221 : ℝ) + ((50706.523036024903234 : ℝ) + ((50034.063469896640040 : ℝ) + ((49707.747896954297051 : ℝ) + (50656.957531604912800 : ℝ)))))))))))))))))))) ≤ (1002267.875729 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
