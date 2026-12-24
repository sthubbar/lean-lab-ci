import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB3AZ3v8
import LeanLab.BS2022GRH.ChunksB3BZ3v8
import LeanLab.BS2022GRH.ChunksB3CZ3v8
import LeanLab.BS2022GRH.ChunksB3DZ3v8
import LeanLab.BS2022GRH.ChunksB3EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_3_z3v8 : (999215.961632 : ℝ) ≤
    ∑ p ∈ (Ico 3000000 4000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 3000000 4000000).filter Nat.Prime, log (p : ℝ)) ≤ 999215.961633 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3000000) (b := 3050000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3050000) (b := 3100000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3100000) (b := 3150000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3150000) (b := 3200000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3200000) (b := 3250000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3250000) (b := 3300000) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3300000) (b := 3333333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3333333) (b := 3383333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3383333) (b := 3433333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3433333) (b := 3483333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3483333) (b := 3533333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3533333) (b := 3583333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3583333) (b := 3633333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3633333) (b := 3683333) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3683333) (b := 3703703) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3703703) (b := 3753703) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3753703) (b := 3803703) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3803703) (b := 3853703) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3853703) (b := 3903703) (c := 4000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 3903703) (b := 3953703) (c := 4000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_3_0_z3v8).1) (add_le_add ((win_3_1_z3v8).1) (add_le_add ((win_3_2_z3v8).1) (add_le_add ((win_3_3_z3v8).1) (add_le_add ((win_3_4_z3v8).1) (add_le_add ((win_3_5_z3v8).1) (add_le_add ((win_3_6_z3v8).1) (add_le_add ((win_3_7_z3v8).1) (add_le_add ((win_3_8_z3v8).1) (add_le_add ((win_3_9_z3v8).1) (add_le_add ((win_3_10_z3v8).1) (add_le_add ((win_3_11_z3v8).1) (add_le_add ((win_3_12_z3v8).1) (add_le_add ((win_3_13_z3v8).1) (add_le_add ((win_3_14_z3v8).1) (add_le_add ((win_3_15_z3v8).1) (add_le_add ((win_3_16_z3v8).1) (add_le_add ((win_3_17_z3v8).1) (add_le_add ((win_3_18_z3v8).1) (add_le_add ((win_3_19_z3v8).1) ((win_3_20_z3v8).1)))))))))))))))))))))
    have hc : (999215.961632 : ℝ) ≤ ((49542.328351034970525 : ℝ) + ((50134.657891854181711 : ℝ) + ((49994.259294855906726 : ℝ) + ((50511.541985119940013 : ℝ) + ((50474.103822003458090 : ℝ) + ((49850.910222066711759 : ℝ) + ((33317.078037434899607 : ℝ) + ((49679.167968649221407 : ℝ) + ((50449.911756354819778 : ℝ) + ((49308.992737474981882 : ℝ) + ((49190.511739577550490 : ℝ) + ((49779.835231502712474 : ℝ) + ((51033.880096161579276 : ℝ) + ((49660.022339545800934 : ℝ) + ((20535.822445840527192 : ℝ) + ((50418.410360221646465 : ℝ) + ((49281.605942423557874 : ℝ) + ((50445.801764604313479 : ℝ) + ((49851.972957999269961 : ℝ) + ((50288.771309265917578 : ℝ) + (45466.375378215326271 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_3_0_z3v8).2) (add_le_add ((win_3_1_z3v8).2) (add_le_add ((win_3_2_z3v8).2) (add_le_add ((win_3_3_z3v8).2) (add_le_add ((win_3_4_z3v8).2) (add_le_add ((win_3_5_z3v8).2) (add_le_add ((win_3_6_z3v8).2) (add_le_add ((win_3_7_z3v8).2) (add_le_add ((win_3_8_z3v8).2) (add_le_add ((win_3_9_z3v8).2) (add_le_add ((win_3_10_z3v8).2) (add_le_add ((win_3_11_z3v8).2) (add_le_add ((win_3_12_z3v8).2) (add_le_add ((win_3_13_z3v8).2) (add_le_add ((win_3_14_z3v8).2) (add_le_add ((win_3_15_z3v8).2) (add_le_add ((win_3_16_z3v8).2) (add_le_add ((win_3_17_z3v8).2) (add_le_add ((win_3_18_z3v8).2) (add_le_add ((win_3_19_z3v8).2) ((win_3_20_z3v8).2)))))))))))))))))))))
    have hc : ((49542.328351034972678 : ℝ) + ((50134.657891854183818 : ℝ) + ((49994.259294855908820 : ℝ) + ((50511.541985119942126 : ℝ) + ((50474.103822003460200 : ℝ) + ((49850.910222066713841 : ℝ) + ((33317.078037434900997 : ℝ) + ((49679.167968649223551 : ℝ) + ((50449.911756354821885 : ℝ) + ((49308.992737474983933 : ℝ) + ((49190.511739577552534 : ℝ) + ((49779.835231502714541 : ℝ) + ((51033.880096161581393 : ℝ) + ((49660.022339545802992 : ℝ) + ((20535.822445840528044 : ℝ) + ((50418.410360221648556 : ℝ) + ((49281.605942423559915 : ℝ) + ((50445.801764604315566 : ℝ) + ((49851.972957999272022 : ℝ) + ((50288.771309265919656 : ℝ) + (45466.375378215328148 : ℝ))))))))))))))))))))) ≤ (999215.961633 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
