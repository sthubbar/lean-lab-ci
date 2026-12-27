import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB62AZ3v8
import LeanLab.BS2022GRH.ChunksB62BZ3v8
import LeanLab.BS2022GRH.ChunksB62CZ3v8
import LeanLab.BS2022GRH.ChunksB62DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_62_z3v8 : (999959.474193 : ℝ) ≤
    ∑ p ∈ (Ico 62000000 63000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 62000000 63000000).filter Nat.Prime, log (p : ℝ)) ≤ 999959.474194 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62000000) (b := 62050000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62050000) (b := 62100000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62100000) (b := 62150000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62150000) (b := 62200000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62200000) (b := 62250000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62250000) (b := 62300000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62300000) (b := 62350000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62350000) (b := 62400000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62400000) (b := 62450000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62450000) (b := 62500000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62500000) (b := 62550000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62550000) (b := 62600000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62600000) (b := 62650000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62650000) (b := 62700000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62700000) (b := 62750000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62750000) (b := 62800000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62800000) (b := 62850000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62850000) (b := 62900000) (c := 63000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 62900000) (b := 62950000) (c := 63000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_62_0_z3v8).1) (add_le_add ((win_62_1_z3v8).1) (add_le_add ((win_62_2_z3v8).1) (add_le_add ((win_62_3_z3v8).1) (add_le_add ((win_62_4_z3v8).1) (add_le_add ((win_62_5_z3v8).1) (add_le_add ((win_62_6_z3v8).1) (add_le_add ((win_62_7_z3v8).1) (add_le_add ((win_62_8_z3v8).1) (add_le_add ((win_62_9_z3v8).1) (add_le_add ((win_62_10_z3v8).1) (add_le_add ((win_62_11_z3v8).1) (add_le_add ((win_62_12_z3v8).1) (add_le_add ((win_62_13_z3v8).1) (add_le_add ((win_62_14_z3v8).1) (add_le_add ((win_62_15_z3v8).1) (add_le_add ((win_62_16_z3v8).1) (add_le_add ((win_62_17_z3v8).1) (add_le_add ((win_62_18_z3v8).1) ((win_62_19_z3v8).1))))))))))))))))))))
    have hc : (999959.474193 : ℝ) ≤ ((49666.341974810796826 : ℝ) + ((50942.598653617048469 : ℝ) + ((50693.656655433499108 : ℝ) + ((49439.758176087026787 : ℝ) + ((49531.701429414769230 : ℝ) + ((49713.388953971241265 : ℝ) + ((51259.117660088882274 : ℝ) + ((49233.208426343368830 : ℝ) + ((50330.323450556080327 : ℝ) + ((49668.411541689291467 : ℝ) + ((49886.031466041873744 : ℝ) + ((49349.723072412248340 : ℝ) + ((49513.474395685393602 : ℝ) + ((50323.591394828505855 : ℝ) + ((50271.961685657391763 : ℝ) + ((50812.847993038257977 : ℝ) + ((49486.366369871090582 : ℝ) + ((49883.603683142957336 : ℝ) + ((50514.314103084138547 : ℝ) + (49439.053107546882210 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_62_0_z3v8).2) (add_le_add ((win_62_1_z3v8).2) (add_le_add ((win_62_2_z3v8).2) (add_le_add ((win_62_3_z3v8).2) (add_le_add ((win_62_4_z3v8).2) (add_le_add ((win_62_5_z3v8).2) (add_le_add ((win_62_6_z3v8).2) (add_le_add ((win_62_7_z3v8).2) (add_le_add ((win_62_8_z3v8).2) (add_le_add ((win_62_9_z3v8).2) (add_le_add ((win_62_10_z3v8).2) (add_le_add ((win_62_11_z3v8).2) (add_le_add ((win_62_12_z3v8).2) (add_le_add ((win_62_13_z3v8).2) (add_le_add ((win_62_14_z3v8).2) (add_le_add ((win_62_15_z3v8).2) (add_le_add ((win_62_16_z3v8).2) (add_le_add ((win_62_17_z3v8).2) (add_le_add ((win_62_18_z3v8).2) ((win_62_19_z3v8).2))))))))))))))))))))
    have hc : ((49666.341974810798881 : ℝ) + ((50942.598653617050576 : ℝ) + ((50693.656655433501205 : ℝ) + ((49439.758176087028832 : ℝ) + ((49531.701429414771279 : ℝ) + ((49713.388953971243321 : ℝ) + ((51259.117660088884394 : ℝ) + ((49233.208426343370866 : ℝ) + ((50330.323450556082409 : ℝ) + ((49668.411541689293521 : ℝ) + ((49886.031466041875807 : ℝ) + ((49349.723072412250381 : ℝ) + ((49513.474395685395650 : ℝ) + ((50323.591394828507936 : ℝ) + ((50271.961685657393841 : ℝ) + ((50812.847993038260078 : ℝ) + ((49486.366369871092628 : ℝ) + ((49883.603683142959398 : ℝ) + ((50514.314103084140635 : ℝ) + (49439.053107546884254 : ℝ)))))))))))))))))))) ≤ (999959.474194 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
