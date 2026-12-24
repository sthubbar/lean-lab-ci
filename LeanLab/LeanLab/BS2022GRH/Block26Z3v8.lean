import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB26AZ3v8
import LeanLab.BS2022GRH.ChunksB26BZ3v8
import LeanLab.BS2022GRH.ChunksB26CZ3v8
import LeanLab.BS2022GRH.ChunksB26DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_26_z3v8 : (1000566.757792 : ℝ) ≤
    ∑ p ∈ (Ico 26000000 27000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 26000000 27000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000566.757793 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26000000) (b := 26050000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26050000) (b := 26100000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26100000) (b := 26150000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26150000) (b := 26200000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26200000) (b := 26250000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26250000) (b := 26300000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26300000) (b := 26350000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26350000) (b := 26400000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26400000) (b := 26450000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26450000) (b := 26500000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26500000) (b := 26550000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26550000) (b := 26600000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26600000) (b := 26650000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26650000) (b := 26700000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26700000) (b := 26750000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26750000) (b := 26800000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26800000) (b := 26850000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26850000) (b := 26900000) (c := 27000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 26900000) (b := 26950000) (c := 27000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_26_0_z3v8).1) (add_le_add ((win_26_1_z3v8).1) (add_le_add ((win_26_2_z3v8).1) (add_le_add ((win_26_3_z3v8).1) (add_le_add ((win_26_4_z3v8).1) (add_le_add ((win_26_5_z3v8).1) (add_le_add ((win_26_6_z3v8).1) (add_le_add ((win_26_7_z3v8).1) (add_le_add ((win_26_8_z3v8).1) (add_le_add ((win_26_9_z3v8).1) (add_le_add ((win_26_10_z3v8).1) (add_le_add ((win_26_11_z3v8).1) (add_le_add ((win_26_12_z3v8).1) (add_le_add ((win_26_13_z3v8).1) (add_le_add ((win_26_14_z3v8).1) (add_le_add ((win_26_15_z3v8).1) (add_le_add ((win_26_16_z3v8).1) (add_le_add ((win_26_17_z3v8).1) (add_le_add ((win_26_18_z3v8).1) ((win_26_19_z3v8).1))))))))))))))))))))
    have hc : (1000566.757792 : ℝ) ≤ ((49806.514699125178224 : ℝ) + ((50119.490682844262319 : ℝ) + ((50090.962687180096529 : ℝ) + ((49362.095771971850998 : ℝ) + ((49401.732202067681907 : ℝ) + ((50534.858546832653556 : ℝ) + ((49754.516075355060006 : ℝ) + ((50358.132089651671094 : ℝ) + ((50056.022547625776989 : ℝ) + ((50711.120946511661658 : ℝ) + ((50494.503752963209921 : ℝ) + ((50072.669786286082420 : ℝ) + ((49753.339899005835851 : ℝ) + ((49878.455951605329819 : ℝ) + ((49524.781126200433189 : ℝ) + ((49889.404618772362239 : ℝ) + ((49775.097198000142737 : ℝ) + ((50635.853097167181267 : ℝ) + ((49957.015326833716516 : ℝ) + (50390.190786589691094 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_26_0_z3v8).2) (add_le_add ((win_26_1_z3v8).2) (add_le_add ((win_26_2_z3v8).2) (add_le_add ((win_26_3_z3v8).2) (add_le_add ((win_26_4_z3v8).2) (add_le_add ((win_26_5_z3v8).2) (add_le_add ((win_26_6_z3v8).2) (add_le_add ((win_26_7_z3v8).2) (add_le_add ((win_26_8_z3v8).2) (add_le_add ((win_26_9_z3v8).2) (add_le_add ((win_26_10_z3v8).2) (add_le_add ((win_26_11_z3v8).2) (add_le_add ((win_26_12_z3v8).2) (add_le_add ((win_26_13_z3v8).2) (add_le_add ((win_26_14_z3v8).2) (add_le_add ((win_26_15_z3v8).2) (add_le_add ((win_26_16_z3v8).2) (add_le_add ((win_26_17_z3v8).2) (add_le_add ((win_26_18_z3v8).2) ((win_26_19_z3v8).2))))))))))))))))))))
    have hc : ((49806.514699125180305 : ℝ) + ((50119.490682844264413 : ℝ) + ((50090.962687180098621 : ℝ) + ((49362.095771971853060 : ℝ) + ((49401.732202067683970 : ℝ) + ((50534.858546832655666 : ℝ) + ((49754.516075355062083 : ℝ) + ((50358.132089651673196 : ℝ) + ((50056.022547625779078 : ℝ) + ((50711.120946511663774 : ℝ) + ((50494.503752963212028 : ℝ) + ((50072.669786286084509 : ℝ) + ((49753.339899005837927 : ℝ) + ((49878.455951605331899 : ℝ) + ((49524.781126200435255 : ℝ) + ((49889.404618772364320 : ℝ) + ((49775.097198000144813 : ℝ) + ((50635.853097167183378 : ℝ) + ((49957.015326833718599 : ℝ) + (50390.190786589693195 : ℝ)))))))))))))))))))) ≤ (1000566.757793 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
