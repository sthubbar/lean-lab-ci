import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB49AZ3v8
import LeanLab.BS2022GRH.ChunksB49BZ3v8
import LeanLab.BS2022GRH.ChunksB49CZ3v8
import LeanLab.BS2022GRH.ChunksB49DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_49_z3v8 : (1002861.658805 : ℝ) ≤
    ∑ p ∈ (Ico 49000000 50000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 49000000 50000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002861.658806 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49000000) (b := 49050000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49050000) (b := 49100000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49100000) (b := 49150000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49150000) (b := 49200000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49200000) (b := 49250000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49250000) (b := 49300000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49300000) (b := 49350000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49350000) (b := 49400000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49400000) (b := 49450000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49450000) (b := 49500000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49500000) (b := 49550000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49550000) (b := 49600000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49600000) (b := 49650000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49650000) (b := 49700000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49700000) (b := 49750000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49750000) (b := 49800000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49800000) (b := 49850000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49850000) (b := 49900000) (c := 50000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 49900000) (b := 49950000) (c := 50000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_49_0_z3v8).1) (add_le_add ((win_49_1_z3v8).1) (add_le_add ((win_49_2_z3v8).1) (add_le_add ((win_49_3_z3v8).1) (add_le_add ((win_49_4_z3v8).1) (add_le_add ((win_49_5_z3v8).1) (add_le_add ((win_49_6_z3v8).1) (add_le_add ((win_49_7_z3v8).1) (add_le_add ((win_49_8_z3v8).1) (add_le_add ((win_49_9_z3v8).1) (add_le_add ((win_49_10_z3v8).1) (add_le_add ((win_49_11_z3v8).1) (add_le_add ((win_49_12_z3v8).1) (add_le_add ((win_49_13_z3v8).1) (add_le_add ((win_49_14_z3v8).1) (add_le_add ((win_49_15_z3v8).1) (add_le_add ((win_49_16_z3v8).1) (add_le_add ((win_49_17_z3v8).1) (add_le_add ((win_49_18_z3v8).1) ((win_49_19_z3v8).1))))))))))))))))))))
    have hc : (1002861.658805 : ℝ) ≤ ((49900.702520795375816 : ℝ) + ((50275.458667514280411 : ℝ) + ((49623.084355634791970 : ℝ) + ((50369.798290769132316 : ℝ) + ((50496.648787998866892 : ℝ) + ((49702.474946634095876 : ℝ) + ((50041.895868544701740 : ℝ) + ((50841.929898286777903 : ℝ) + ((49870.454008129855699 : ℝ) + ((50688.288842413985393 : ℝ) + ((49947.004628487492976 : ℝ) + ((50942.121866869109367 : ℝ) + ((49757.767898234700057 : ℝ) + ((49990.974040180737454 : ℝ) + ((49993.828379265831916 : ℝ) + ((49961.200730903437297 : ℝ) + ((50034.939012137972265 : ℝ) + ((50711.322247272562432 : ℝ) + ((49455.628336616320725 : ℝ) + (50256.135479182347710 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_49_0_z3v8).2) (add_le_add ((win_49_1_z3v8).2) (add_le_add ((win_49_2_z3v8).2) (add_le_add ((win_49_3_z3v8).2) (add_le_add ((win_49_4_z3v8).2) (add_le_add ((win_49_5_z3v8).2) (add_le_add ((win_49_6_z3v8).2) (add_le_add ((win_49_7_z3v8).2) (add_le_add ((win_49_8_z3v8).2) (add_le_add ((win_49_9_z3v8).2) (add_le_add ((win_49_10_z3v8).2) (add_le_add ((win_49_11_z3v8).2) (add_le_add ((win_49_12_z3v8).2) (add_le_add ((win_49_13_z3v8).2) (add_le_add ((win_49_14_z3v8).2) (add_le_add ((win_49_15_z3v8).2) (add_le_add ((win_49_16_z3v8).2) (add_le_add ((win_49_17_z3v8).2) (add_le_add ((win_49_18_z3v8).2) ((win_49_19_z3v8).2))))))))))))))))))))
    have hc : ((49900.702520795377908 : ℝ) + ((50275.458667514282518 : ℝ) + ((49623.084355634794050 : ℝ) + ((50369.798290769134428 : ℝ) + ((50496.648787998869008 : ℝ) + ((49702.474946634097959 : ℝ) + ((50041.895868544703837 : ℝ) + ((50841.929898286780034 : ℝ) + ((49870.454008129857788 : ℝ) + ((50688.288842413987517 : ℝ) + ((49947.004628487495069 : ℝ) + ((50942.121866869111501 : ℝ) + ((49757.767898234702142 : ℝ) + ((49990.974040180739548 : ℝ) + ((49993.828379265834011 : ℝ) + ((49961.200730903439390 : ℝ) + ((50034.939012137974361 : ℝ) + ((50711.322247272564556 : ℝ) + ((49455.628336616322796 : ℝ) + (50256.135479182349815 : ℝ)))))))))))))))))))) ≤ (1002861.658806 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
