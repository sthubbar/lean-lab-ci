import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB75AZ3v8
import LeanLab.BS2022GRH.ChunksB75BZ3v8
import LeanLab.BS2022GRH.ChunksB75CZ3v8
import LeanLab.BS2022GRH.ChunksB75DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_75_z3v8 : (1003249.108599 : ℝ) ≤
    ∑ p ∈ (Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 75000000 76000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003249.108600 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75000000) (b := 75050000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75050000) (b := 75100000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75100000) (b := 75150000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75150000) (b := 75200000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75200000) (b := 75250000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75250000) (b := 75300000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75300000) (b := 75350000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75350000) (b := 75400000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75400000) (b := 75450000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75450000) (b := 75500000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75500000) (b := 75550000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75550000) (b := 75600000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75600000) (b := 75650000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75650000) (b := 75700000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75700000) (b := 75750000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75750000) (b := 75800000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75800000) (b := 75850000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75850000) (b := 75900000) (c := 76000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 75900000) (b := 75950000) (c := 76000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_75_0_z3v8).1) (add_le_add ((win_75_1_z3v8).1) (add_le_add ((win_75_2_z3v8).1) (add_le_add ((win_75_3_z3v8).1) (add_le_add ((win_75_4_z3v8).1) (add_le_add ((win_75_5_z3v8).1) (add_le_add ((win_75_6_z3v8).1) (add_le_add ((win_75_7_z3v8).1) (add_le_add ((win_75_8_z3v8).1) (add_le_add ((win_75_9_z3v8).1) (add_le_add ((win_75_10_z3v8).1) (add_le_add ((win_75_11_z3v8).1) (add_le_add ((win_75_12_z3v8).1) (add_le_add ((win_75_13_z3v8).1) (add_le_add ((win_75_14_z3v8).1) (add_le_add ((win_75_15_z3v8).1) (add_le_add ((win_75_16_z3v8).1) (add_le_add ((win_75_17_z3v8).1) (add_le_add ((win_75_18_z3v8).1) ((win_75_19_z3v8).1))))))))))))))))))))
    have hc : (1003249.108599 : ℝ) ≤ ((49268.267438039630950 : ℝ) + ((50575.723383786821308 : ℝ) + ((49761.515069443343579 : ℝ) + ((50543.160534501792960 : ℝ) + ((50581.280969421682921 : ℝ) + ((50057.176328864166667 : ℝ) + ((50204.103754743167812 : ℝ) + ((50296.639821884480492 : ℝ) + ((50407.298733613722011 : ℝ) + ((50173.337571462592224 : ℝ) + ((49612.823458501377282 : ℝ) + ((49433.226258959230116 : ℝ) + ((50596.082493001189083 : ℝ) + ((50089.951484575045849 : ℝ) + ((49892.209731385242721 : ℝ) + ((50111.734783007211440 : ℝ) + ((50657.875399158436038 : ℝ) + ((50187.957644588212997 : ℝ) + ((49518.397141313553904 : ℝ) + (51280.346598932352753 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_75_0_z3v8).2) (add_le_add ((win_75_1_z3v8).2) (add_le_add ((win_75_2_z3v8).2) (add_le_add ((win_75_3_z3v8).2) (add_le_add ((win_75_4_z3v8).2) (add_le_add ((win_75_5_z3v8).2) (add_le_add ((win_75_6_z3v8).2) (add_le_add ((win_75_7_z3v8).2) (add_le_add ((win_75_8_z3v8).2) (add_le_add ((win_75_9_z3v8).2) (add_le_add ((win_75_10_z3v8).2) (add_le_add ((win_75_11_z3v8).2) (add_le_add ((win_75_12_z3v8).2) (add_le_add ((win_75_13_z3v8).2) (add_le_add ((win_75_14_z3v8).2) (add_le_add ((win_75_15_z3v8).2) (add_le_add ((win_75_16_z3v8).2) (add_le_add ((win_75_17_z3v8).2) (add_le_add ((win_75_18_z3v8).2) ((win_75_19_z3v8).2))))))))))))))))))))
    have hc : ((49268.267438039633046 : ℝ) + ((50575.723383786823459 : ℝ) + ((49761.515069443345696 : ℝ) + ((50543.160534501795109 : ℝ) + ((50581.280969421685072 : ℝ) + ((50057.176328864168796 : ℝ) + ((50204.103754743169947 : ℝ) + ((50296.639821884482631 : ℝ) + ((50407.298733613724155 : ℝ) + ((50173.337571462594357 : ℝ) + ((49612.823458501379391 : ℝ) + ((49433.226258959232218 : ℝ) + ((50596.082493001191234 : ℝ) + ((50089.951484575047979 : ℝ) + ((49892.209731385244842 : ℝ) + ((50111.734783007213571 : ℝ) + ((50657.875399158438191 : ℝ) + ((50187.957644588215131 : ℝ) + ((49518.397141313556009 : ℝ) + (51280.346598932354933 : ℝ)))))))))))))))))))) ≤ (1003249.108600 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
