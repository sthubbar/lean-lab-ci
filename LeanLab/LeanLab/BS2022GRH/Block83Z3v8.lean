import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB83AZ3v8
import LeanLab.BS2022GRH.ChunksB83BZ3v8
import LeanLab.BS2022GRH.ChunksB83CZ3v8
import LeanLab.BS2022GRH.ChunksB83DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_83_z3v8 : (999973.690213 : ℝ) ≤
    ∑ p ∈ (Ico 83000000 84000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 83000000 84000000).filter Nat.Prime, log (p : ℝ)) ≤ 999973.690214 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83000000) (b := 83050000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83050000) (b := 83100000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83100000) (b := 83150000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83150000) (b := 83200000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83200000) (b := 83250000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83250000) (b := 83300000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83300000) (b := 83350000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83350000) (b := 83400000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83400000) (b := 83450000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83450000) (b := 83500000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83500000) (b := 83550000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83550000) (b := 83600000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83600000) (b := 83650000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83650000) (b := 83700000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83700000) (b := 83750000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83750000) (b := 83800000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83800000) (b := 83850000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83850000) (b := 83900000) (c := 84000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 83900000) (b := 83950000) (c := 84000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_83_0_z3v8).1) (add_le_add ((win_83_1_z3v8).1) (add_le_add ((win_83_2_z3v8).1) (add_le_add ((win_83_3_z3v8).1) (add_le_add ((win_83_4_z3v8).1) (add_le_add ((win_83_5_z3v8).1) (add_le_add ((win_83_6_z3v8).1) (add_le_add ((win_83_7_z3v8).1) (add_le_add ((win_83_8_z3v8).1) (add_le_add ((win_83_9_z3v8).1) (add_le_add ((win_83_10_z3v8).1) (add_le_add ((win_83_11_z3v8).1) (add_le_add ((win_83_12_z3v8).1) (add_le_add ((win_83_13_z3v8).1) (add_le_add ((win_83_14_z3v8).1) (add_le_add ((win_83_15_z3v8).1) (add_le_add ((win_83_16_z3v8).1) (add_le_add ((win_83_17_z3v8).1) (add_le_add ((win_83_18_z3v8).1) ((win_83_19_z3v8).1))))))))))))))))))))
    have hc : (999973.690213 : ℝ) ≤ ((50181.761802392747330 : ℝ) + ((49089.308020344955853 : ℝ) + ((49966.252081552790386 : ℝ) + ((48910.176649115953343 : ℝ) + ((49568.322912464813859 : ℝ) + ((50737.170770257362964 : ℝ) + ((49407.449468596140491 : ℝ) + ((49573.220726588391705 : ℝ) + ((50304.424081418254514 : ℝ) + ((50141.924284131573857 : ℝ) + ((49614.585340933198630 : ℝ) + ((50272.896507335417496 : ℝ) + ((48869.907752287795931 : ℝ) + ((50002.551058168213935 : ℝ) + ((51244.732118476715783 : ℝ) + ((48947.692714081777211 : ℝ) + ((51229.823595693872942 : ℝ) + ((50082.078215616757813 : ℝ) + ((51543.356909688218647 : ℝ) + (50286.055203926985200 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_83_0_z3v8).2) (add_le_add ((win_83_1_z3v8).2) (add_le_add ((win_83_2_z3v8).2) (add_le_add ((win_83_3_z3v8).2) (add_le_add ((win_83_4_z3v8).2) (add_le_add ((win_83_5_z3v8).2) (add_le_add ((win_83_6_z3v8).2) (add_le_add ((win_83_7_z3v8).2) (add_le_add ((win_83_8_z3v8).2) (add_le_add ((win_83_9_z3v8).2) (add_le_add ((win_83_10_z3v8).2) (add_le_add ((win_83_11_z3v8).2) (add_le_add ((win_83_12_z3v8).2) (add_le_add ((win_83_13_z3v8).2) (add_le_add ((win_83_14_z3v8).2) (add_le_add ((win_83_15_z3v8).2) (add_le_add ((win_83_16_z3v8).2) (add_le_add ((win_83_17_z3v8).2) (add_le_add ((win_83_18_z3v8).2) ((win_83_19_z3v8).2))))))))))))))))))))
    have hc : ((50181.761802392749452 : ℝ) + ((49089.308020344957930 : ℝ) + ((49966.252081552792500 : ℝ) + ((48910.176649115955411 : ℝ) + ((49568.322912464815955 : ℝ) + ((50737.170770257365110 : ℝ) + ((49407.449468596142581 : ℝ) + ((49573.220726588393802 : ℝ) + ((50304.424081418256641 : ℝ) + ((50141.924284131575978 : ℝ) + ((49614.585340933200728 : ℝ) + ((50272.896507335419622 : ℝ) + ((48869.907752287797998 : ℝ) + ((50002.551058168216049 : ℝ) + ((51244.732118476717950 : ℝ) + ((48947.692714081779280 : ℝ) + ((51229.823595693875108 : ℝ) + ((50082.078215616759930 : ℝ) + ((51543.356909688220826 : ℝ) + (50286.055203926987326 : ℝ)))))))))))))))))))) ≤ (999973.690214 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
