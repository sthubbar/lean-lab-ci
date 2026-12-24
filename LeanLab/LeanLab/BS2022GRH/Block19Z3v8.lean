import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB19AZ3v8
import LeanLab.BS2022GRH.ChunksB19BZ3v8
import LeanLab.BS2022GRH.ChunksB19CZ3v8
import LeanLab.BS2022GRH.ChunksB19DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_19_z3v8 : (999713.779467 : ℝ) ≤
    ∑ p ∈ (Ico 19000000 20000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 19000000 20000000).filter Nat.Prime, log (p : ℝ)) ≤ 999713.779468 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19000000) (b := 19050000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19050000) (b := 19100000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19100000) (b := 19150000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19150000) (b := 19200000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19200000) (b := 19250000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19250000) (b := 19300000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19300000) (b := 19350000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19350000) (b := 19400000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19400000) (b := 19450000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19450000) (b := 19500000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19500000) (b := 19550000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19550000) (b := 19600000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19600000) (b := 19650000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19650000) (b := 19700000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19700000) (b := 19750000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19750000) (b := 19800000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19800000) (b := 19850000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19850000) (b := 19900000) (c := 20000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 19900000) (b := 19950000) (c := 20000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_19_0_z3v8).1) (add_le_add ((win_19_1_z3v8).1) (add_le_add ((win_19_2_z3v8).1) (add_le_add ((win_19_3_z3v8).1) (add_le_add ((win_19_4_z3v8).1) (add_le_add ((win_19_5_z3v8).1) (add_le_add ((win_19_6_z3v8).1) (add_le_add ((win_19_7_z3v8).1) (add_le_add ((win_19_8_z3v8).1) (add_le_add ((win_19_9_z3v8).1) (add_le_add ((win_19_10_z3v8).1) (add_le_add ((win_19_11_z3v8).1) (add_le_add ((win_19_12_z3v8).1) (add_le_add ((win_19_13_z3v8).1) (add_le_add ((win_19_14_z3v8).1) (add_le_add ((win_19_15_z3v8).1) (add_le_add ((win_19_16_z3v8).1) (add_le_add ((win_19_17_z3v8).1) (add_le_add ((win_19_18_z3v8).1) ((win_19_19_z3v8).1))))))))))))))))))))
    have hc : (999713.779467 : ℝ) ≤ ((49898.315284247481646 : ℝ) + ((49637.880104103554210 : ℝ) + ((49930.679444117290598 : ℝ) + ((50089.371001080370444 : ℝ) + ((49426.290045364784312 : ℝ) + ((49668.723937843667238 : ℝ) + ((50297.105494000758128 : ℝ) + ((50573.355492208252527 : ℝ) + ((50698.624184097189874 : ℝ) + ((49330.041043992896371 : ℝ) + ((49589.378784597321141 : ℝ) + ((49210.820514677146419 : ℝ) + ((50242.573419348162728 : ℝ) + ((50099.093793471017319 : ℝ) + ((50207.437192657119540 : ℝ) + ((50450.211017656391302 : ℝ) + ((49987.300266033702156 : ℝ) + ((49692.275652523046931 : ℝ) + ((50657.762569377620723 : ℝ) + (50026.540226303400564 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_19_0_z3v8).2) (add_le_add ((win_19_1_z3v8).2) (add_le_add ((win_19_2_z3v8).2) (add_le_add ((win_19_3_z3v8).2) (add_le_add ((win_19_4_z3v8).2) (add_le_add ((win_19_5_z3v8).2) (add_le_add ((win_19_6_z3v8).2) (add_le_add ((win_19_7_z3v8).2) (add_le_add ((win_19_8_z3v8).2) (add_le_add ((win_19_9_z3v8).2) (add_le_add ((win_19_10_z3v8).2) (add_le_add ((win_19_11_z3v8).2) (add_le_add ((win_19_12_z3v8).2) (add_le_add ((win_19_13_z3v8).2) (add_le_add ((win_19_14_z3v8).2) (add_le_add ((win_19_15_z3v8).2) (add_le_add ((win_19_16_z3v8).2) (add_le_add ((win_19_17_z3v8).2) (add_le_add ((win_19_18_z3v8).2) ((win_19_19_z3v8).2))))))))))))))))))))
    have hc : ((49898.315284247483769 : ℝ) + ((49637.880104103556322 : ℝ) + ((49930.679444117292723 : ℝ) + ((50089.371001080372575 : ℝ) + ((49426.290045364786415 : ℝ) + ((49668.723937843669350 : ℝ) + ((50297.105494000760267 : ℝ) + ((50573.355492208254677 : ℝ) + ((50698.624184097192028 : ℝ) + ((49330.041043992898467 : ℝ) + ((49589.378784597323249 : ℝ) + ((49210.820514677148509 : ℝ) + ((50242.573419348164862 : ℝ) + ((50099.093793471019447 : ℝ) + ((50207.437192657121673 : ℝ) + ((50450.211017656393444 : ℝ) + ((49987.300266033704278 : ℝ) + ((49692.275652523049040 : ℝ) + ((50657.762569377622873 : ℝ) + (50026.540226303402687 : ℝ)))))))))))))))))))) ≤ (999713.779468 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
