import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB69AZ3v8
import LeanLab.BS2022GRH.ChunksB69BZ3v8
import LeanLab.BS2022GRH.ChunksB69CZ3v8
import LeanLab.BS2022GRH.ChunksB69DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_69_z3v8 : (1000167.594677 : ℝ) ≤
    ∑ p ∈ (Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 69000000 70000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000167.594678 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69000000) (b := 69050000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69050000) (b := 69100000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69100000) (b := 69150000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69150000) (b := 69200000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69200000) (b := 69250000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69250000) (b := 69300000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69300000) (b := 69350000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69350000) (b := 69400000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69400000) (b := 69450000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69450000) (b := 69500000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69500000) (b := 69550000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69550000) (b := 69600000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69600000) (b := 69650000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69650000) (b := 69700000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69700000) (b := 69750000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69750000) (b := 69800000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69800000) (b := 69850000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69850000) (b := 69900000) (c := 70000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 69900000) (b := 69950000) (c := 70000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_69_0_z3v8).1) (add_le_add ((win_69_1_z3v8).1) (add_le_add ((win_69_2_z3v8).1) (add_le_add ((win_69_3_z3v8).1) (add_le_add ((win_69_4_z3v8).1) (add_le_add ((win_69_5_z3v8).1) (add_le_add ((win_69_6_z3v8).1) (add_le_add ((win_69_7_z3v8).1) (add_le_add ((win_69_8_z3v8).1) (add_le_add ((win_69_9_z3v8).1) (add_le_add ((win_69_10_z3v8).1) (add_le_add ((win_69_11_z3v8).1) (add_le_add ((win_69_12_z3v8).1) (add_le_add ((win_69_13_z3v8).1) (add_le_add ((win_69_14_z3v8).1) (add_le_add ((win_69_15_z3v8).1) (add_le_add ((win_69_16_z3v8).1) (add_le_add ((win_69_17_z3v8).1) (add_le_add ((win_69_18_z3v8).1) ((win_69_19_z3v8).1))))))))))))))))))))
    have hc : (1000167.594677 : ℝ) ≤ ((49763.787001710074647 : ℝ) + ((50217.058337324098756 : ℝ) + ((49695.581893754191791 : ℝ) + ((49589.259937515130986 : ℝ) + ((49139.910544288733801 : ℝ) + ((49918.193550510732958 : ℝ) + ((50245.158927117348850 : ℝ) + ((51149.917940295735550 : ℝ) + ((50610.292417407767563 : ℝ) + ((49890.047680166883902 : ℝ) + ((50217.063056567017932 : ℝ) + ((50237.105528236723729 : ℝ) + ((50004.359983731873228 : ℝ) + ((50620.362589331006884 : ℝ) + ((49701.305943582196739 : ℝ) + ((50516.002354553930305 : ℝ) + ((50301.292813794562544 : ℝ) + ((49075.052283053870850 : ℝ) + ((50214.960220332707602 : ℝ) + (49060.881674237514084 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_69_0_z3v8).2) (add_le_add ((win_69_1_z3v8).2) (add_le_add ((win_69_2_z3v8).2) (add_le_add ((win_69_3_z3v8).2) (add_le_add ((win_69_4_z3v8).2) (add_le_add ((win_69_5_z3v8).2) (add_le_add ((win_69_6_z3v8).2) (add_le_add ((win_69_7_z3v8).2) (add_le_add ((win_69_8_z3v8).2) (add_le_add ((win_69_9_z3v8).2) (add_le_add ((win_69_10_z3v8).2) (add_le_add ((win_69_11_z3v8).2) (add_le_add ((win_69_12_z3v8).2) (add_le_add ((win_69_13_z3v8).2) (add_le_add ((win_69_14_z3v8).2) (add_le_add ((win_69_15_z3v8).2) (add_le_add ((win_69_16_z3v8).2) (add_le_add ((win_69_17_z3v8).2) (add_le_add ((win_69_18_z3v8).2) ((win_69_19_z3v8).2))))))))))))))))))))
    have hc : ((49763.787001710076774 : ℝ) + ((50217.058337324100902 : ℝ) + ((49695.581893754193915 : ℝ) + ((49589.259937515133105 : ℝ) + ((49139.910544288735900 : ℝ) + ((49918.193550510735091 : ℝ) + ((50245.158927117350997 : ℝ) + ((51149.917940295737735 : ℝ) + ((50610.292417407769725 : ℝ) + ((49890.047680166886033 : ℝ) + ((50217.063056567020077 : ℝ) + ((50237.105528236725875 : ℝ) + ((50004.359983731875364 : ℝ) + ((50620.362589331009046 : ℝ) + ((49701.305943582198861 : ℝ) + ((50516.002354553932462 : ℝ) + ((50301.292813794564693 : ℝ) + ((49075.052283053872945 : ℝ) + ((50214.960220332709746 : ℝ) + (49060.881674237516179 : ℝ)))))))))))))))))))) ≤ (1000167.594678 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
