import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB37AZ3v8
import LeanLab.BS2022GRH.ChunksB37BZ3v8
import LeanLab.BS2022GRH.ChunksB37CZ3v8
import LeanLab.BS2022GRH.ChunksB37DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_37_z3v8 : (1000050.143209 : ℝ) ≤
    ∑ p ∈ (Ico 37000000 38000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 37000000 38000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000050.143210 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37000000) (b := 37050000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37050000) (b := 37100000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37100000) (b := 37150000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37150000) (b := 37200000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37200000) (b := 37250000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37250000) (b := 37300000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37300000) (b := 37350000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37350000) (b := 37400000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37400000) (b := 37450000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37450000) (b := 37500000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37500000) (b := 37550000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37550000) (b := 37600000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37600000) (b := 37650000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37650000) (b := 37700000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37700000) (b := 37750000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37750000) (b := 37800000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37800000) (b := 37850000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37850000) (b := 37900000) (c := 38000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 37900000) (b := 37950000) (c := 38000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_37_0_z3v8).1) (add_le_add ((win_37_1_z3v8).1) (add_le_add ((win_37_2_z3v8).1) (add_le_add ((win_37_3_z3v8).1) (add_le_add ((win_37_4_z3v8).1) (add_le_add ((win_37_5_z3v8).1) (add_le_add ((win_37_6_z3v8).1) (add_le_add ((win_37_7_z3v8).1) (add_le_add ((win_37_8_z3v8).1) (add_le_add ((win_37_9_z3v8).1) (add_le_add ((win_37_10_z3v8).1) (add_le_add ((win_37_11_z3v8).1) (add_le_add ((win_37_12_z3v8).1) (add_le_add ((win_37_13_z3v8).1) (add_le_add ((win_37_14_z3v8).1) (add_le_add ((win_37_15_z3v8).1) (add_le_add ((win_37_16_z3v8).1) (add_le_add ((win_37_17_z3v8).1) (add_le_add ((win_37_18_z3v8).1) ((win_37_19_z3v8).1))))))))))))))))))))
    have hc : (1000050.143209 : ℝ) ≤ ((50381.749589485642147 : ℝ) + ((50211.378672957066454 : ℝ) + ((51487.618542652997404 : ℝ) + ((49504.466693401248412 : ℝ) + ((49734.892573724973258 : ℝ) + ((49076.250517351764315 : ℝ) + ((50126.120649179464479 : ℝ) + ((50583.321688946502316 : ℝ) + ((49070.089701989969089 : ℝ) + ((50625.948920780342761 : ℝ) + ((50786.772998436658734 : ℝ) + ((49517.423535406025723 : ℝ) + ((50306.140536945364090 : ℝ) + ((49804.069397059197242 : ℝ) + ((50261.451783974279476 : ℝ) + ((49567.384542357855354 : ℝ) + ((49850.322473128373803 : ℝ) + ((49470.191542190461594 : ℝ) + ((49788.033260159263782 : ℝ) + (49896.515589488535664 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_37_0_z3v8).2) (add_le_add ((win_37_1_z3v8).2) (add_le_add ((win_37_2_z3v8).2) (add_le_add ((win_37_3_z3v8).2) (add_le_add ((win_37_4_z3v8).2) (add_le_add ((win_37_5_z3v8).2) (add_le_add ((win_37_6_z3v8).2) (add_le_add ((win_37_7_z3v8).2) (add_le_add ((win_37_8_z3v8).2) (add_le_add ((win_37_9_z3v8).2) (add_le_add ((win_37_10_z3v8).2) (add_le_add ((win_37_11_z3v8).2) (add_le_add ((win_37_12_z3v8).2) (add_le_add ((win_37_13_z3v8).2) (add_le_add ((win_37_14_z3v8).2) (add_le_add ((win_37_15_z3v8).2) (add_le_add ((win_37_16_z3v8).2) (add_le_add ((win_37_17_z3v8).2) (add_le_add ((win_37_18_z3v8).2) ((win_37_19_z3v8).2))))))))))))))))))))
    have hc : ((50381.749589485644294 : ℝ) + ((50211.378672957068593 : ℝ) + ((51487.618542652999597 : ℝ) + ((49504.466693401250520 : ℝ) + ((49734.892573724975376 : ℝ) + ((49076.250517351766405 : ℝ) + ((50126.120649179466613 : ℝ) + ((50583.321688946504469 : ℝ) + ((49070.089701989971178 : ℝ) + ((50625.948920780344916 : ℝ) + ((50786.772998436660896 : ℝ) + ((49517.423535406027831 : ℝ) + ((50306.140536945366231 : ℝ) + ((49804.069397059199361 : ℝ) + ((50261.451783974281615 : ℝ) + ((49567.384542357857463 : ℝ) + ((49850.322473128375924 : ℝ) + ((49470.191542190463699 : ℝ) + ((49788.033260159265900 : ℝ) + (49896.515589488537787 : ℝ)))))))))))))))))))) ≤ (1000050.143210 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
