import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB22AZ3v8
import LeanLab.BS2022GRH.ChunksB22BZ3v8
import LeanLab.BS2022GRH.ChunksB22CZ3v8
import LeanLab.BS2022GRH.ChunksB22DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_22_z3v8 : (998132.060535 : ℝ) ≤
    ∑ p ∈ (Ico 22000000 23000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 22000000 23000000).filter Nat.Prime, log (p : ℝ)) ≤ 998132.060536 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22000000) (b := 22050000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22050000) (b := 22100000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22100000) (b := 22150000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22150000) (b := 22200000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22200000) (b := 22250000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22250000) (b := 22300000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22300000) (b := 22350000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22350000) (b := 22400000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22400000) (b := 22450000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22450000) (b := 22500000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22500000) (b := 22550000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22550000) (b := 22600000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22600000) (b := 22650000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22650000) (b := 22700000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22700000) (b := 22750000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22750000) (b := 22800000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22800000) (b := 22850000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22850000) (b := 22900000) (c := 23000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 22900000) (b := 22950000) (c := 23000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_22_0_z3v8).1) (add_le_add ((win_22_1_z3v8).1) (add_le_add ((win_22_2_z3v8).1) (add_le_add ((win_22_3_z3v8).1) (add_le_add ((win_22_4_z3v8).1) (add_le_add ((win_22_5_z3v8).1) (add_le_add ((win_22_6_z3v8).1) (add_le_add ((win_22_7_z3v8).1) (add_le_add ((win_22_8_z3v8).1) (add_le_add ((win_22_9_z3v8).1) (add_le_add ((win_22_10_z3v8).1) (add_le_add ((win_22_11_z3v8).1) (add_le_add ((win_22_12_z3v8).1) (add_le_add ((win_22_13_z3v8).1) (add_le_add ((win_22_14_z3v8).1) (add_le_add ((win_22_15_z3v8).1) (add_le_add ((win_22_16_z3v8).1) (add_le_add ((win_22_17_z3v8).1) (add_le_add ((win_22_18_z3v8).1) ((win_22_19_z3v8).1))))))))))))))))))))
    have hc : (998132.060535 : ℝ) ≤ ((50909.077913857835580 : ℝ) + ((48633.032059586079481 : ℝ) + ((49823.409220709940855 : ℝ) + ((49271.850921635595742 : ℝ) + ((49312.260658707048756 : ℝ) + ((49944.805190616283288 : ℝ) + ((49866.791380678398175 : ℝ) + ((49704.186643637857820 : ℝ) + ((49439.914069923616233 : ℝ) + ((50123.546448743080928 : ℝ) + ((50451.810656353247613 : ℝ) + ((50559.997986328423545 : ℝ) + ((49601.324047182504525 : ℝ) + ((50742.602481325903405 : ℝ) + ((49969.983116057387977 : ℝ) + ((49417.381667627397195 : ℝ) + ((50304.882462924285999 : ℝ) + ((50294.415792047412895 : ℝ) + ((49894.130139556381628 : ℝ) + (49866.657677717243806 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_22_0_z3v8).2) (add_le_add ((win_22_1_z3v8).2) (add_le_add ((win_22_2_z3v8).2) (add_le_add ((win_22_3_z3v8).2) (add_le_add ((win_22_4_z3v8).2) (add_le_add ((win_22_5_z3v8).2) (add_le_add ((win_22_6_z3v8).2) (add_le_add ((win_22_7_z3v8).2) (add_le_add ((win_22_8_z3v8).2) (add_le_add ((win_22_9_z3v8).2) (add_le_add ((win_22_10_z3v8).2) (add_le_add ((win_22_11_z3v8).2) (add_le_add ((win_22_12_z3v8).2) (add_le_add ((win_22_13_z3v8).2) (add_le_add ((win_22_14_z3v8).2) (add_le_add ((win_22_15_z3v8).2) (add_le_add ((win_22_16_z3v8).2) (add_le_add ((win_22_17_z3v8).2) (add_le_add ((win_22_18_z3v8).2) ((win_22_19_z3v8).2))))))))))))))))))))
    have hc : ((50909.077913857837728 : ℝ) + ((48633.032059586081532 : ℝ) + ((49823.409220709942957 : ℝ) + ((49271.850921635597820 : ℝ) + ((49312.260658707050836 : ℝ) + ((49944.805190616285393 : ℝ) + ((49866.791380678400277 : ℝ) + ((49704.186643637859915 : ℝ) + ((49439.914069923618317 : ℝ) + ((50123.546448743083040 : ℝ) + ((50451.810656353249739 : ℝ) + ((50559.997986328425675 : ℝ) + ((49601.324047182506615 : ℝ) + ((50742.602481325905542 : ℝ) + ((49969.983116057390082 : ℝ) + ((49417.381667627399276 : ℝ) + ((50304.882462924288117 : ℝ) + ((50294.415792047415012 : ℝ) + ((49894.130139556383728 : ℝ) + (49866.657677717245905 : ℝ)))))))))))))))))))) ≤ (998132.060536 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
