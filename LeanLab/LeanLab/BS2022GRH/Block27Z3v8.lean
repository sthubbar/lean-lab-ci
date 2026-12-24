import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB27AZ3v8
import LeanLab.BS2022GRH.ChunksB27BZ3v8
import LeanLab.BS2022GRH.ChunksB27CZ3v8
import LeanLab.BS2022GRH.ChunksB27DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_27_z3v8 : (999771.274017 : ℝ) ≤
    ∑ p ∈ (Ico 27000000 28000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 27000000 28000000).filter Nat.Prime, log (p : ℝ)) ≤ 999771.274018 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27000000) (b := 27050000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27050000) (b := 27100000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27100000) (b := 27150000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27150000) (b := 27200000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27200000) (b := 27250000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27250000) (b := 27300000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27300000) (b := 27350000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27350000) (b := 27400000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27400000) (b := 27450000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27450000) (b := 27500000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27500000) (b := 27550000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27550000) (b := 27600000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27600000) (b := 27650000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27650000) (b := 27700000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27700000) (b := 27750000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27750000) (b := 27800000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27800000) (b := 27850000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27850000) (b := 27900000) (c := 28000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 27900000) (b := 27950000) (c := 28000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_27_0_z3v8).1) (add_le_add ((win_27_1_z3v8).1) (add_le_add ((win_27_2_z3v8).1) (add_le_add ((win_27_3_z3v8).1) (add_le_add ((win_27_4_z3v8).1) (add_le_add ((win_27_5_z3v8).1) (add_le_add ((win_27_6_z3v8).1) (add_le_add ((win_27_7_z3v8).1) (add_le_add ((win_27_8_z3v8).1) (add_le_add ((win_27_9_z3v8).1) (add_le_add ((win_27_10_z3v8).1) (add_le_add ((win_27_11_z3v8).1) (add_le_add ((win_27_12_z3v8).1) (add_le_add ((win_27_13_z3v8).1) (add_le_add ((win_27_14_z3v8).1) (add_le_add ((win_27_15_z3v8).1) (add_le_add ((win_27_16_z3v8).1) (add_le_add ((win_27_17_z3v8).1) (add_le_add ((win_27_18_z3v8).1) ((win_27_19_z3v8).1))))))))))))))))))))
    have hc : (999771.274017 : ℝ) ≤ ((49608.468350250447717 : ℝ) + ((51273.932149295880009 : ℝ) + ((49910.198625560917673 : ℝ) + ((49401.975841554345458 : ℝ) + ((49664.077919703430370 : ℝ) + ((49566.682895465883485 : ℝ) + ((49845.965412444371686 : ℝ) + ((50279.437546345214278 : ℝ) + ((50301.916369696440685 : ℝ) + ((49022.578985957893575 : ℝ) + ((50603.797698220332484 : ℝ) + ((50986.112043081975638 : ℝ) + ((49689.266181180308738 : ℝ) + ((49334.656170583865526 : ℝ) + ((51173.619862282202339 : ℝ) + ((49105.089327913992693 : ℝ) + ((49315.912289463464930 : ℝ) + ((50555.432032658492153 : ℝ) + ((50423.534424083407189 : ℝ) + (49708.619892236768632 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_27_0_z3v8).2) (add_le_add ((win_27_1_z3v8).2) (add_le_add ((win_27_2_z3v8).2) (add_le_add ((win_27_3_z3v8).2) (add_le_add ((win_27_4_z3v8).2) (add_le_add ((win_27_5_z3v8).2) (add_le_add ((win_27_6_z3v8).2) (add_le_add ((win_27_7_z3v8).2) (add_le_add ((win_27_8_z3v8).2) (add_le_add ((win_27_9_z3v8).2) (add_le_add ((win_27_10_z3v8).2) (add_le_add ((win_27_11_z3v8).2) (add_le_add ((win_27_12_z3v8).2) (add_le_add ((win_27_13_z3v8).2) (add_le_add ((win_27_14_z3v8).2) (add_le_add ((win_27_15_z3v8).2) (add_le_add ((win_27_16_z3v8).2) (add_le_add ((win_27_17_z3v8).2) (add_le_add ((win_27_18_z3v8).2) ((win_27_19_z3v8).2))))))))))))))))))))
    have hc : ((49608.468350250449785 : ℝ) + ((51273.932149295882146 : ℝ) + ((49910.198625560919753 : ℝ) + ((49401.975841554347516 : ℝ) + ((49664.077919703432439 : ℝ) + ((49566.682895465885550 : ℝ) + ((49845.965412444373763 : ℝ) + ((50279.437546345216372 : ℝ) + ((50301.916369696442780 : ℝ) + ((49022.578985957895617 : ℝ) + ((50603.797698220334591 : ℝ) + ((50986.112043081977761 : ℝ) + ((49689.266181180310806 : ℝ) + ((49334.656170583867580 : ℝ) + ((51173.619862282204469 : ℝ) + ((49105.089327913994736 : ℝ) + ((49315.912289463466982 : ℝ) + ((50555.432032658494257 : ℝ) + ((50423.534424083409287 : ℝ) + (49708.619892236770700 : ℝ)))))))))))))))))))) ≤ (999771.274018 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
