import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB42AZ3v8
import LeanLab.BS2022GRH.ChunksB42BZ3v8
import LeanLab.BS2022GRH.ChunksB42CZ3v8
import LeanLab.BS2022GRH.ChunksB42DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_42_z3v8 : (999710.053649 : ℝ) ≤
    ∑ p ∈ (Ico 42000000 43000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 42000000 43000000).filter Nat.Prime, log (p : ℝ)) ≤ 999710.053650 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42000000) (b := 42050000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42050000) (b := 42100000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42100000) (b := 42150000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42150000) (b := 42200000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42200000) (b := 42250000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42250000) (b := 42300000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42300000) (b := 42350000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42350000) (b := 42400000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42400000) (b := 42450000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42450000) (b := 42500000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42500000) (b := 42550000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42550000) (b := 42600000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42600000) (b := 42650000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42650000) (b := 42700000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42700000) (b := 42750000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42750000) (b := 42800000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42800000) (b := 42850000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42850000) (b := 42900000) (c := 43000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 42900000) (b := 42950000) (c := 43000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_42_0_z3v8).1) (add_le_add ((win_42_1_z3v8).1) (add_le_add ((win_42_2_z3v8).1) (add_le_add ((win_42_3_z3v8).1) (add_le_add ((win_42_4_z3v8).1) (add_le_add ((win_42_5_z3v8).1) (add_le_add ((win_42_6_z3v8).1) (add_le_add ((win_42_7_z3v8).1) (add_le_add ((win_42_8_z3v8).1) (add_le_add ((win_42_9_z3v8).1) (add_le_add ((win_42_10_z3v8).1) (add_le_add ((win_42_11_z3v8).1) (add_le_add ((win_42_12_z3v8).1) (add_le_add ((win_42_13_z3v8).1) (add_le_add ((win_42_14_z3v8).1) (add_le_add ((win_42_15_z3v8).1) (add_le_add ((win_42_16_z3v8).1) (add_le_add ((win_42_17_z3v8).1) (add_le_add ((win_42_18_z3v8).1) ((win_42_19_z3v8).1))))))))))))))))))))
    have hc : (999710.053649 : ℝ) ≤ ((49887.835976040563553 : ℝ) + ((49908.773773865558221 : ℝ) + ((50386.168654266278889 : ℝ) + ((49950.618651771300258 : ℝ) + ((50937.284037597024965 : ℝ) + ((50677.338370597071027 : ℝ) + ((49697.304827703140002 : ℝ) + ((50104.572370341582209 : ℝ) + ((49686.442708837955292 : ℝ) + ((50603.118185805900373 : ℝ) + ((49517.427884077888139 : ℝ) + ((49573.438346454286296 : ℝ) + ((49945.681368968511227 : ℝ) + ((50353.092920667464338 : ℝ) + ((49829.355388927162584 : ℝ) + ((50236.829259213058259 : ℝ) + ((49976.564365712828840 : ℝ) + ((48872.728088725557264 : ℝ) + ((50106.234725661749179 : ℝ) + (49459.243744691123556 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_42_0_z3v8).2) (add_le_add ((win_42_1_z3v8).2) (add_le_add ((win_42_2_z3v8).2) (add_le_add ((win_42_3_z3v8).2) (add_le_add ((win_42_4_z3v8).2) (add_le_add ((win_42_5_z3v8).2) (add_le_add ((win_42_6_z3v8).2) (add_le_add ((win_42_7_z3v8).2) (add_le_add ((win_42_8_z3v8).2) (add_le_add ((win_42_9_z3v8).2) (add_le_add ((win_42_10_z3v8).2) (add_le_add ((win_42_11_z3v8).2) (add_le_add ((win_42_12_z3v8).2) (add_le_add ((win_42_13_z3v8).2) (add_le_add ((win_42_14_z3v8).2) (add_le_add ((win_42_15_z3v8).2) (add_le_add ((win_42_16_z3v8).2) (add_le_add ((win_42_17_z3v8).2) (add_le_add ((win_42_18_z3v8).2) ((win_42_19_z3v8).2))))))))))))))))))))
    have hc : ((49887.835976040565662 : ℝ) + ((49908.773773865560332 : ℝ) + ((50386.168654266281020 : ℝ) + ((49950.618651771302370 : ℝ) + ((50937.284037597027119 : ℝ) + ((50677.338370597073169 : ℝ) + ((49697.304827703142103 : ℝ) + ((50104.572370341584327 : ℝ) + ((49686.442708837957392 : ℝ) + ((50603.118185805902512 : ℝ) + ((49517.427884077890232 : ℝ) + ((49573.438346454288391 : ℝ) + ((49945.681368968513338 : ℝ) + ((50353.092920667466465 : ℝ) + ((49829.355388927164690 : ℝ) + ((50236.829259213060381 : ℝ) + ((49976.564365712830951 : ℝ) + ((48872.728088725559329 : ℝ) + ((50106.234725661751295 : ℝ) + (49459.243744691125645 : ℝ)))))))))))))))))))) ≤ (999710.053650 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
