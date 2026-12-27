import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB57AZ3v8
import LeanLab.BS2022GRH.ChunksB57BZ3v8
import LeanLab.BS2022GRH.ChunksB57CZ3v8
import LeanLab.BS2022GRH.ChunksB57DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_57_z3v8 : (998797.973941 : ℝ) ≤
    ∑ p ∈ (Ico 57000000 58000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 57000000 58000000).filter Nat.Prime, log (p : ℝ)) ≤ 998797.973942 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57000000) (b := 57050000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57050000) (b := 57100000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57100000) (b := 57150000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57150000) (b := 57200000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57200000) (b := 57250000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57250000) (b := 57300000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57300000) (b := 57350000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57350000) (b := 57400000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57400000) (b := 57450000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57450000) (b := 57500000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57500000) (b := 57550000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57550000) (b := 57600000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57600000) (b := 57650000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57650000) (b := 57700000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57700000) (b := 57750000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57750000) (b := 57800000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57800000) (b := 57850000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57850000) (b := 57900000) (c := 58000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 57900000) (b := 57950000) (c := 58000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_57_0_z3v8).1) (add_le_add ((win_57_1_z3v8).1) (add_le_add ((win_57_2_z3v8).1) (add_le_add ((win_57_3_z3v8).1) (add_le_add ((win_57_4_z3v8).1) (add_le_add ((win_57_5_z3v8).1) (add_le_add ((win_57_6_z3v8).1) (add_le_add ((win_57_7_z3v8).1) (add_le_add ((win_57_8_z3v8).1) (add_le_add ((win_57_9_z3v8).1) (add_le_add ((win_57_10_z3v8).1) (add_le_add ((win_57_11_z3v8).1) (add_le_add ((win_57_12_z3v8).1) (add_le_add ((win_57_13_z3v8).1) (add_le_add ((win_57_14_z3v8).1) (add_le_add ((win_57_15_z3v8).1) (add_le_add ((win_57_16_z3v8).1) (add_le_add ((win_57_17_z3v8).1) (add_le_add ((win_57_18_z3v8).1) ((win_57_19_z3v8).1))))))))))))))))))))
    have hc : (998797.973941 : ℝ) ≤ ((49612.293936856507635 : ℝ) + ((50454.145190828305659 : ℝ) + ((50420.904249996193389 : ℝ) + ((49440.985583759044673 : ℝ) + ((50247.219137768448430 : ℝ) + ((50946.353812799840592 : ℝ) + ((50913.119859768876332 : ℝ) + ((49557.847681655867149 : ℝ) + ((49310.125587765640086 : ℝ) + ((49973.617526767487499 : ℝ) + ((50154.719708241367260 : ℝ) + ((49942.729739993404963 : ℝ) + ((49480.559029114080901 : ℝ) + ((49768.871439253437504 : ℝ) + ((49842.780817662088019 : ℝ) + ((50041.798156209842426 : ℝ) + ((49168.435213067234948 : ℝ) + ((50386.230172829376296 : ℝ) + ((49870.304471793905075 : ℝ) + (49264.932625124550634 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_57_0_z3v8).2) (add_le_add ((win_57_1_z3v8).2) (add_le_add ((win_57_2_z3v8).2) (add_le_add ((win_57_3_z3v8).2) (add_le_add ((win_57_4_z3v8).2) (add_le_add ((win_57_5_z3v8).2) (add_le_add ((win_57_6_z3v8).2) (add_le_add ((win_57_7_z3v8).2) (add_le_add ((win_57_8_z3v8).2) (add_le_add ((win_57_9_z3v8).2) (add_le_add ((win_57_10_z3v8).2) (add_le_add ((win_57_11_z3v8).2) (add_le_add ((win_57_12_z3v8).2) (add_le_add ((win_57_13_z3v8).2) (add_le_add ((win_57_14_z3v8).2) (add_le_add ((win_57_15_z3v8).2) (add_le_add ((win_57_16_z3v8).2) (add_le_add ((win_57_17_z3v8).2) (add_le_add ((win_57_18_z3v8).2) ((win_57_19_z3v8).2))))))))))))))))))))
    have hc : ((49612.293936856509698 : ℝ) + ((50454.145190828307756 : ℝ) + ((50420.904249996195485 : ℝ) + ((49440.985583759046728 : ℝ) + ((50247.219137768450518 : ℝ) + ((50946.353812799842709 : ℝ) + ((50913.119859768878448 : ℝ) + ((49557.847681655869208 : ℝ) + ((49310.125587765642135 : ℝ) + ((49973.617526767489575 : ℝ) + ((50154.719708241369344 : ℝ) + ((49942.729739993407038 : ℝ) + ((49480.559029114082956 : ℝ) + ((49768.871439253439571 : ℝ) + ((49842.780817662090089 : ℝ) + ((50041.798156209844504 : ℝ) + ((49168.435213067236990 : ℝ) + ((50386.230172829378388 : ℝ) + ((49870.304471793907146 : ℝ) + (49264.932625124552680 : ℝ)))))))))))))))))))) ≤ (998797.973942 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
