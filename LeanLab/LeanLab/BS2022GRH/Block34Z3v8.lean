import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB34AZ3v8
import LeanLab.BS2022GRH.ChunksB34BZ3v8
import LeanLab.BS2022GRH.ChunksB34CZ3v8
import LeanLab.BS2022GRH.ChunksB34DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_34_z3v8 : (996191.549469 : ℝ) ≤
    ∑ p ∈ (Ico 34000000 35000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 34000000 35000000).filter Nat.Prime, log (p : ℝ)) ≤ 996191.549470 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34000000) (b := 34050000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34050000) (b := 34100000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34100000) (b := 34150000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34150000) (b := 34200000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34200000) (b := 34250000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34250000) (b := 34300000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34300000) (b := 34350000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34350000) (b := 34400000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34400000) (b := 34450000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34450000) (b := 34500000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34500000) (b := 34550000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34550000) (b := 34600000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34600000) (b := 34650000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34650000) (b := 34700000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34700000) (b := 34750000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34750000) (b := 34800000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34800000) (b := 34850000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34850000) (b := 34900000) (c := 35000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 34900000) (b := 34950000) (c := 35000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_34_0_z3v8).1) (add_le_add ((win_34_1_z3v8).1) (add_le_add ((win_34_2_z3v8).1) (add_le_add ((win_34_3_z3v8).1) (add_le_add ((win_34_4_z3v8).1) (add_le_add ((win_34_5_z3v8).1) (add_le_add ((win_34_6_z3v8).1) (add_le_add ((win_34_7_z3v8).1) (add_le_add ((win_34_8_z3v8).1) (add_le_add ((win_34_9_z3v8).1) (add_le_add ((win_34_10_z3v8).1) (add_le_add ((win_34_11_z3v8).1) (add_le_add ((win_34_12_z3v8).1) (add_le_add ((win_34_13_z3v8).1) (add_le_add ((win_34_14_z3v8).1) (add_le_add ((win_34_15_z3v8).1) (add_le_add ((win_34_16_z3v8).1) (add_le_add ((win_34_17_z3v8).1) (add_le_add ((win_34_18_z3v8).1) ((win_34_19_z3v8).1))))))))))))))))))))
    have hc : (996191.549469 : ℝ) ≤ ((49686.570670907024727 : ℝ) + ((49395.935770614770392 : ℝ) + ((49764.345081956205120 : ℝ) + ((49092.031219752780405 : ℝ) + ((49564.555167974019316 : ℝ) + ((50245.390072889682187 : ℝ) + ((48896.197103949663979 : ℝ) + ((49507.657084392037850 : ℝ) + ((49876.219354084680748 : ℝ) + ((50539.911779152281483 : ℝ) + ((50266.413590529007864 : ℝ) + ((50183.831375744568413 : ℝ) + ((49458.868489108442426 : ℝ) + ((49237.314960502043756 : ℝ) + ((49588.626347922279475 : ℝ) + ((50408.901624192579534 : ℝ) + ((49127.966463885093077 : ℝ) + ((51268.193101962721935 : ℝ) + ((49848.186201989024535 : ℝ) + (50234.434008040062788 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_34_0_z3v8).2) (add_le_add ((win_34_1_z3v8).2) (add_le_add ((win_34_2_z3v8).2) (add_le_add ((win_34_3_z3v8).2) (add_le_add ((win_34_4_z3v8).2) (add_le_add ((win_34_5_z3v8).2) (add_le_add ((win_34_6_z3v8).2) (add_le_add ((win_34_7_z3v8).2) (add_le_add ((win_34_8_z3v8).2) (add_le_add ((win_34_9_z3v8).2) (add_le_add ((win_34_10_z3v8).2) (add_le_add ((win_34_11_z3v8).2) (add_le_add ((win_34_12_z3v8).2) (add_le_add ((win_34_13_z3v8).2) (add_le_add ((win_34_14_z3v8).2) (add_le_add ((win_34_15_z3v8).2) (add_le_add ((win_34_16_z3v8).2) (add_le_add ((win_34_17_z3v8).2) (add_le_add ((win_34_18_z3v8).2) ((win_34_19_z3v8).2))))))))))))))))))))
    have hc : ((49686.570670907026854 : ℝ) + ((49395.935770614772507 : ℝ) + ((49764.345081956207250 : ℝ) + ((49092.031219752782506 : ℝ) + ((49564.555167974021437 : ℝ) + ((50245.390072889684337 : ℝ) + ((48896.197103949666071 : ℝ) + ((49507.657084392039968 : ℝ) + ((49876.219354084682882 : ℝ) + ((50539.911779152283645 : ℝ) + ((50266.413590529010014 : ℝ) + ((50183.831375744570560 : ℝ) + ((49458.868489108444541 : ℝ) + ((49237.314960502045861 : ℝ) + ((49588.626347922281595 : ℝ) + ((50408.901624192581689 : ℝ) + ((49127.966463885095177 : ℝ) + ((51268.193101962724126 : ℝ) + ((49848.186201989026666 : ℝ) + (50234.434008040064935 : ℝ)))))))))))))))))))) ≤ (996191.549470 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
