import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB4AZ3v8
import LeanLab.BS2022GRH.ChunksB4BZ3v8
import LeanLab.BS2022GRH.ChunksB4CZ3v8
import LeanLab.BS2022GRH.ChunksB4DZ3v8
import LeanLab.BS2022GRH.ChunksB4EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_4_z3v8 : (1001247.594716 : ℝ) ≤
    ∑ p ∈ (Ico 4000000 5000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 4000000 5000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001247.594717 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4000000) (b := 4050000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4050000) (b := 4100000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4100000) (b := 4150000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4150000) (b := 4200000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4200000) (b := 4250000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4250000) (b := 4300000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4300000) (b := 4350000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4350000) (b := 4400000) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4400000) (b := 4444444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4444444) (b := 4494444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4494444) (b := 4544444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4544444) (b := 4594444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4594444) (b := 4644444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4644444) (b := 4694444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4694444) (b := 4744444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4744444) (b := 4794444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4794444) (b := 4844444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4844444) (b := 4894444) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4894444) (b := 4938271) (c := 5000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 4938271) (b := 4988271) (c := 5000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_4_0_z3v8).1) (add_le_add ((win_4_1_z3v8).1) (add_le_add ((win_4_2_z3v8).1) (add_le_add ((win_4_3_z3v8).1) (add_le_add ((win_4_4_z3v8).1) (add_le_add ((win_4_5_z3v8).1) (add_le_add ((win_4_6_z3v8).1) (add_le_add ((win_4_7_z3v8).1) (add_le_add ((win_4_8_z3v8).1) (add_le_add ((win_4_9_z3v8).1) (add_le_add ((win_4_10_z3v8).1) (add_le_add ((win_4_11_z3v8).1) (add_le_add ((win_4_12_z3v8).1) (add_le_add ((win_4_13_z3v8).1) (add_le_add ((win_4_14_z3v8).1) (add_le_add ((win_4_15_z3v8).1) (add_le_add ((win_4_16_z3v8).1) (add_le_add ((win_4_17_z3v8).1) (add_le_add ((win_4_18_z3v8).1) (add_le_add ((win_4_19_z3v8).1) ((win_4_20_z3v8).1)))))))))))))))))))))
    have hc : (1001247.594716 : ℝ) ≤ ((50855.774193741321426 : ℝ) + ((49983.826703062643348 : ℝ) + ((49292.641443868569318 : ℝ) + ((50368.132696044606829 : ℝ) + ((49873.473866495542785 : ℝ) + ((49484.410426838873726 : ℝ) + ((49812.428140385471706 : ℝ) + ((49712.342893402123361 : ℝ) + ((45325.068425068094870 : ℝ) + ((50394.321198926941123 : ℝ) + ((49327.566005112851953 : ℝ) + ((50267.771566563469772 : ℝ) + ((49812.329346365196991 : ℝ) + ((50077.726142093179780 : ℝ) + ((50450.500853313054054 : ℝ) + ((49193.414400939094105 : ℝ) + ((50180.767622915506586 : ℝ) + ((50553.343134011550642 : ℝ) + ((43928.361998783747654 : ℝ) + ((50708.450326432243662 : ℝ) + (11644.943332333984023 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_4_0_z3v8).2) (add_le_add ((win_4_1_z3v8).2) (add_le_add ((win_4_2_z3v8).2) (add_le_add ((win_4_3_z3v8).2) (add_le_add ((win_4_4_z3v8).2) (add_le_add ((win_4_5_z3v8).2) (add_le_add ((win_4_6_z3v8).2) (add_le_add ((win_4_7_z3v8).2) (add_le_add ((win_4_8_z3v8).2) (add_le_add ((win_4_9_z3v8).2) (add_le_add ((win_4_10_z3v8).2) (add_le_add ((win_4_11_z3v8).2) (add_le_add ((win_4_12_z3v8).2) (add_le_add ((win_4_13_z3v8).2) (add_le_add ((win_4_14_z3v8).2) (add_le_add ((win_4_15_z3v8).2) (add_le_add ((win_4_16_z3v8).2) (add_le_add ((win_4_17_z3v8).2) (add_le_add ((win_4_18_z3v8).2) (add_le_add ((win_4_19_z3v8).2) ((win_4_20_z3v8).2)))))))))))))))))))))
    have hc : ((50855.774193741323692 : ℝ) + ((49983.826703062645509 : ℝ) + ((49292.641443868571440 : ℝ) + ((50368.132696044608994 : ℝ) + ((49873.473866495544928 : ℝ) + ((49484.410426838875849 : ℝ) + ((49812.428140385473843 : ℝ) + ((49712.342893402125492 : ℝ) + ((45325.068425068096811 : ℝ) + ((50394.321198926943352 : ℝ) + ((49327.566005112854074 : ℝ) + ((50267.771566563471922 : ℝ) + ((49812.329346365199118 : ℝ) + ((50077.726142093181917 : ℝ) + ((50450.500853313056205 : ℝ) + ((49193.414400939096201 : ℝ) + ((50180.767622915508723 : ℝ) + ((50553.343134011552794 : ℝ) + ((43928.361998783749522 : ℝ) + ((50708.450326432245817 : ℝ) + (11644.943332333984518 : ℝ))))))))))))))))))))) ≤ (1001247.594717 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
