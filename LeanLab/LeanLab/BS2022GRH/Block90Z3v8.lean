import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB90AZ3v8
import LeanLab.BS2022GRH.ChunksB90BZ3v8
import LeanLab.BS2022GRH.ChunksB90CZ3v8
import LeanLab.BS2022GRH.ChunksB90DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_90_z3v8 : (1002241.841031 : ℝ) ≤
    ∑ p ∈ (Ico 90000000 91000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 90000000 91000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002241.841032 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90000000) (b := 90050000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90050000) (b := 90100000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90100000) (b := 90150000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90150000) (b := 90200000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90200000) (b := 90250000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90250000) (b := 90300000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90300000) (b := 90350000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90350000) (b := 90400000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90400000) (b := 90450000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90450000) (b := 90500000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90500000) (b := 90550000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90550000) (b := 90600000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90600000) (b := 90650000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90650000) (b := 90700000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90700000) (b := 90750000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90750000) (b := 90800000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90800000) (b := 90850000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90850000) (b := 90900000) (c := 91000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 90900000) (b := 90950000) (c := 91000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_90_0_z3v8).1) (add_le_add ((win_90_1_z3v8).1) (add_le_add ((win_90_2_z3v8).1) (add_le_add ((win_90_3_z3v8).1) (add_le_add ((win_90_4_z3v8).1) (add_le_add ((win_90_5_z3v8).1) (add_le_add ((win_90_6_z3v8).1) (add_le_add ((win_90_7_z3v8).1) (add_le_add ((win_90_8_z3v8).1) (add_le_add ((win_90_9_z3v8).1) (add_le_add ((win_90_10_z3v8).1) (add_le_add ((win_90_11_z3v8).1) (add_le_add ((win_90_12_z3v8).1) (add_le_add ((win_90_13_z3v8).1) (add_le_add ((win_90_14_z3v8).1) (add_le_add ((win_90_15_z3v8).1) (add_le_add ((win_90_16_z3v8).1) (add_le_add ((win_90_17_z3v8).1) (add_le_add ((win_90_18_z3v8).1) ((win_90_19_z3v8).1))))))))))))))))))))
    have hc : (1002241.841031 : ℝ) ≤ ((50093.152107773600787 : ℝ) + ((50845.636495952354158 : ℝ) + ((50206.100421680108192 : ℝ) + ((50812.084798369522510 : ℝ) + ((49806.155174740856614 : ℝ) + ((50320.575761374795106 : ℝ) + ((50560.234135788965668 : ℝ) + ((49535.864795851306436 : ℝ) + ((50105.282930520070332 : ℝ) + ((50638.088463492762990 : ℝ) + ((49302.168598646244627 : ℝ) + ((49963.239216016953502 : ℝ) + ((49854.814689939872168 : ℝ) + ((49947.940731964947079 : ℝ) + ((49821.170209645944119 : ℝ) + ((50500.650232998678551 : ℝ) + ((49860.812761346614101 : ℝ) + ((49843.992695214827905 : ℝ) + ((51329.859589660144308 : ℝ) + (48894.017220963125716 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_90_0_z3v8).2) (add_le_add ((win_90_1_z3v8).2) (add_le_add ((win_90_2_z3v8).2) (add_le_add ((win_90_3_z3v8).2) (add_le_add ((win_90_4_z3v8).2) (add_le_add ((win_90_5_z3v8).2) (add_le_add ((win_90_6_z3v8).2) (add_le_add ((win_90_7_z3v8).2) (add_le_add ((win_90_8_z3v8).2) (add_le_add ((win_90_9_z3v8).2) (add_le_add ((win_90_10_z3v8).2) (add_le_add ((win_90_11_z3v8).2) (add_le_add ((win_90_12_z3v8).2) (add_le_add ((win_90_13_z3v8).2) (add_le_add ((win_90_14_z3v8).2) (add_le_add ((win_90_15_z3v8).2) (add_le_add ((win_90_16_z3v8).2) (add_le_add ((win_90_17_z3v8).2) (add_le_add ((win_90_18_z3v8).2) ((win_90_19_z3v8).2))))))))))))))))))))
    have hc : ((50093.152107773602897 : ℝ) + ((50845.636495952356299 : ℝ) + ((50206.100421680110307 : ℝ) + ((50812.084798369524650 : ℝ) + ((49806.155174740858712 : ℝ) + ((50320.575761374797225 : ℝ) + ((50560.234135788967797 : ℝ) + ((49535.864795851308522 : ℝ) + ((50105.282930520072441 : ℝ) + ((50638.088463492765122 : ℝ) + ((49302.168598646246702 : ℝ) + ((49963.239216016955605 : ℝ) + ((49854.814689939874267 : ℝ) + ((49947.940731964949182 : ℝ) + ((49821.170209645946217 : ℝ) + ((50500.650232998680676 : ℝ) + ((49860.812761346616200 : ℝ) + ((49843.992695214830003 : ℝ) + ((51329.859589660146469 : ℝ) + (48894.017220963127775 : ℝ)))))))))))))))))))) ≤ (1002241.841032 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
