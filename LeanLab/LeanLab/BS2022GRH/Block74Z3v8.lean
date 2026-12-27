import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB74AZ3v8
import LeanLab.BS2022GRH.ChunksB74BZ3v8
import LeanLab.BS2022GRH.ChunksB74CZ3v8
import LeanLab.BS2022GRH.ChunksB74DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_74_z3v8 : (997853.523649 : ℝ) ≤
    ∑ p ∈ (Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 74000000 75000000).filter Nat.Prime, log (p : ℝ)) ≤ 997853.523650 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74000000) (b := 74050000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74050000) (b := 74100000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74100000) (b := 74150000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74150000) (b := 74200000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74200000) (b := 74250000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74250000) (b := 74300000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74300000) (b := 74350000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74350000) (b := 74400000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74400000) (b := 74450000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74450000) (b := 74500000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74500000) (b := 74550000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74550000) (b := 74600000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74600000) (b := 74650000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74650000) (b := 74700000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74700000) (b := 74750000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74750000) (b := 74800000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74800000) (b := 74850000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74850000) (b := 74900000) (c := 75000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 74900000) (b := 74950000) (c := 75000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_74_0_z3v8).1) (add_le_add ((win_74_1_z3v8).1) (add_le_add ((win_74_2_z3v8).1) (add_le_add ((win_74_3_z3v8).1) (add_le_add ((win_74_4_z3v8).1) (add_le_add ((win_74_5_z3v8).1) (add_le_add ((win_74_6_z3v8).1) (add_le_add ((win_74_7_z3v8).1) (add_le_add ((win_74_8_z3v8).1) (add_le_add ((win_74_9_z3v8).1) (add_le_add ((win_74_10_z3v8).1) (add_le_add ((win_74_11_z3v8).1) (add_le_add ((win_74_12_z3v8).1) (add_le_add ((win_74_13_z3v8).1) (add_le_add ((win_74_14_z3v8).1) (add_le_add ((win_74_15_z3v8).1) (add_le_add ((win_74_16_z3v8).1) (add_le_add ((win_74_17_z3v8).1) (add_le_add ((win_74_18_z3v8).1) ((win_74_19_z3v8).1))))))))))))))))))))
    have hc : (997853.523649 : ℝ) ≤ ((49286.158943117787416 : ℝ) + ((48816.867407493036622 : ℝ) + ((50304.617131470464158 : ℝ) + ((49690.353423231338631 : ℝ) + ((50109.007902616062665 : ℝ) + ((49585.308683581644473 : ℝ) + ((50130.870786678013991 : ℝ) + ((50513.348408569589849 : ℝ) + ((49989.593522250830138 : ℝ) + ((49103.259835821788703 : ℝ) + ((50373.946917385284035 : ℝ) + ((49995.156913917047180 : ℝ) + ((49833.830768225884696 : ℝ) + ((49672.519749805611782 : ℝ) + ((49910.027548602848032 : ℝ) + ((50709.587471067513231 : ℝ) + ((49623.614413487630225 : ℝ) + ((50731.481592143483614 : ℝ) + ((49736.070559891237624 : ℝ) + (49737.901670339916970 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_74_0_z3v8).2) (add_le_add ((win_74_1_z3v8).2) (add_le_add ((win_74_2_z3v8).2) (add_le_add ((win_74_3_z3v8).2) (add_le_add ((win_74_4_z3v8).2) (add_le_add ((win_74_5_z3v8).2) (add_le_add ((win_74_6_z3v8).2) (add_le_add ((win_74_7_z3v8).2) (add_le_add ((win_74_8_z3v8).2) (add_le_add ((win_74_9_z3v8).2) (add_le_add ((win_74_10_z3v8).2) (add_le_add ((win_74_11_z3v8).2) (add_le_add ((win_74_12_z3v8).2) (add_le_add ((win_74_13_z3v8).2) (add_le_add ((win_74_14_z3v8).2) (add_le_add ((win_74_15_z3v8).2) (add_le_add ((win_74_16_z3v8).2) (add_le_add ((win_74_17_z3v8).2) (add_le_add ((win_74_18_z3v8).2) ((win_74_19_z3v8).2))))))))))))))))))))
    have hc : ((49286.158943117789514 : ℝ) + ((48816.867407493038700 : ℝ) + ((50304.617131470466300 : ℝ) + ((49690.353423231340746 : ℝ) + ((50109.007902616064798 : ℝ) + ((49585.308683581646583 : ℝ) + ((50130.870786678016125 : ℝ) + ((50513.348408569591999 : ℝ) + ((49989.593522250832266 : ℝ) + ((49103.259835821790792 : ℝ) + ((50373.946917385286178 : ℝ) + ((49995.156913917049307 : ℝ) + ((49833.830768225886816 : ℝ) + ((49672.519749805613896 : ℝ) + ((49910.027548602850156 : ℝ) + ((50709.587471067515388 : ℝ) + ((49623.614413487632336 : ℝ) + ((50731.481592143485772 : ℝ) + ((49736.070559891239740 : ℝ) + (49737.901670339919086 : ℝ)))))))))))))))))))) ≤ (997853.523650 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
