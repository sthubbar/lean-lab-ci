import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB55AZ3v8
import LeanLab.BS2022GRH.ChunksB55BZ3v8
import LeanLab.BS2022GRH.ChunksB55CZ3v8
import LeanLab.BS2022GRH.ChunksB55DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_55_z3v8 : (1000903.299161 : ℝ) ≤
    ∑ p ∈ (Ico 55000000 56000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 55000000 56000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000903.299162 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55000000) (b := 55050000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55050000) (b := 55100000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55100000) (b := 55150000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55150000) (b := 55200000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55200000) (b := 55250000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55250000) (b := 55300000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55300000) (b := 55350000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55350000) (b := 55400000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55400000) (b := 55450000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55450000) (b := 55500000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55500000) (b := 55550000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55550000) (b := 55600000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55600000) (b := 55650000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55650000) (b := 55700000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55700000) (b := 55750000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55750000) (b := 55800000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55800000) (b := 55850000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55850000) (b := 55900000) (c := 56000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 55900000) (b := 55950000) (c := 56000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_55_0_z3v8).1) (add_le_add ((win_55_1_z3v8).1) (add_le_add ((win_55_2_z3v8).1) (add_le_add ((win_55_3_z3v8).1) (add_le_add ((win_55_4_z3v8).1) (add_le_add ((win_55_5_z3v8).1) (add_le_add ((win_55_6_z3v8).1) (add_le_add ((win_55_7_z3v8).1) (add_le_add ((win_55_8_z3v8).1) (add_le_add ((win_55_9_z3v8).1) (add_le_add ((win_55_10_z3v8).1) (add_le_add ((win_55_11_z3v8).1) (add_le_add ((win_55_12_z3v8).1) (add_le_add ((win_55_13_z3v8).1) (add_le_add ((win_55_14_z3v8).1) (add_le_add ((win_55_15_z3v8).1) (add_le_add ((win_55_16_z3v8).1) (add_le_add ((win_55_17_z3v8).1) (add_le_add ((win_55_18_z3v8).1) ((win_55_19_z3v8).1))))))))))))))))))))
    have hc : (1000903.299161 : ℝ) ≤ ((50243.882029099279493 : ℝ) + ((50977.224975276593494 : ℝ) + ((49446.863528283820215 : ℝ) + ((49841.551577538556629 : ℝ) + ((50521.508904768542652 : ℝ) + ((48830.429343378167388 : ℝ) + ((50455.309073268582192 : ℝ) + ((50029.966761019871252 : ℝ) + ((50371.283447992887515 : ℝ) + ((49624.907146467100527 : ℝ) + ((49056.776088239484920 : ℝ) + ((49968.744030283440394 : ℝ) + ((50720.301473242422190 : ℝ) + ((50152.140911545566935 : ℝ) + ((50796.753476661217857 : ℝ) + ((49729.077002409657059 : ℝ) + ((50462.936931771454150 : ℝ) + ((49787.612662796953214 : ℝ) + ((49451.161305891153201 : ℝ) + (50434.868491781211667 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_55_0_z3v8).2) (add_le_add ((win_55_1_z3v8).2) (add_le_add ((win_55_2_z3v8).2) (add_le_add ((win_55_3_z3v8).2) (add_le_add ((win_55_4_z3v8).2) (add_le_add ((win_55_5_z3v8).2) (add_le_add ((win_55_6_z3v8).2) (add_le_add ((win_55_7_z3v8).2) (add_le_add ((win_55_8_z3v8).2) (add_le_add ((win_55_9_z3v8).2) (add_le_add ((win_55_10_z3v8).2) (add_le_add ((win_55_11_z3v8).2) (add_le_add ((win_55_12_z3v8).2) (add_le_add ((win_55_13_z3v8).2) (add_le_add ((win_55_14_z3v8).2) (add_le_add ((win_55_15_z3v8).2) (add_le_add ((win_55_16_z3v8).2) (add_le_add ((win_55_17_z3v8).2) (add_le_add ((win_55_18_z3v8).2) ((win_55_19_z3v8).2))))))))))))))))))))
    have hc : ((50243.882029099281586 : ℝ) + ((50977.224975276595617 : ℝ) + ((49446.863528283822275 : ℝ) + ((49841.551577538558704 : ℝ) + ((50521.508904768544756 : ℝ) + ((48830.429343378169422 : ℝ) + ((50455.309073268584293 : ℝ) + ((50029.966761019873335 : ℝ) + ((50371.283447992889612 : ℝ) + ((49624.907146467102593 : ℝ) + ((49056.776088239486962 : ℝ) + ((49968.744030283442474 : ℝ) + ((50720.301473242424301 : ℝ) + ((50152.140911545569022 : ℝ) + ((50796.753476661219971 : ℝ) + ((49729.077002409659129 : ℝ) + ((50462.936931771456251 : ℝ) + ((49787.612662796955286 : ℝ) + ((49451.161305891155259 : ℝ) + (50434.868491781213766 : ℝ)))))))))))))))))))) ≤ (1000903.299162 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
