import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB63AZ3v8
import LeanLab.BS2022GRH.ChunksB63BZ3v8
import LeanLab.BS2022GRH.ChunksB63CZ3v8
import LeanLab.BS2022GRH.ChunksB63DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_63_z3v8 : (1002174.028987 : ℝ) ≤
    ∑ p ∈ (Ico 63000000 64000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 63000000 64000000).filter Nat.Prime, log (p : ℝ)) ≤ 1002174.028988 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63000000) (b := 63050000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63050000) (b := 63100000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63100000) (b := 63150000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63150000) (b := 63200000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63200000) (b := 63250000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63250000) (b := 63300000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63300000) (b := 63350000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63350000) (b := 63400000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63400000) (b := 63450000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63450000) (b := 63500000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63500000) (b := 63550000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63550000) (b := 63600000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63600000) (b := 63650000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63650000) (b := 63700000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63700000) (b := 63750000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63750000) (b := 63800000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63800000) (b := 63850000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63850000) (b := 63900000) (c := 64000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 63900000) (b := 63950000) (c := 64000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_63_0_z3v8).1) (add_le_add ((win_63_1_z3v8).1) (add_le_add ((win_63_2_z3v8).1) (add_le_add ((win_63_3_z3v8).1) (add_le_add ((win_63_4_z3v8).1) (add_le_add ((win_63_5_z3v8).1) (add_le_add ((win_63_6_z3v8).1) (add_le_add ((win_63_7_z3v8).1) (add_le_add ((win_63_8_z3v8).1) (add_le_add ((win_63_9_z3v8).1) (add_le_add ((win_63_10_z3v8).1) (add_le_add ((win_63_11_z3v8).1) (add_le_add ((win_63_12_z3v8).1) (add_le_add ((win_63_13_z3v8).1) (add_le_add ((win_63_14_z3v8).1) (add_le_add ((win_63_15_z3v8).1) (add_le_add ((win_63_16_z3v8).1) (add_le_add ((win_63_17_z3v8).1) (add_le_add ((win_63_18_z3v8).1) ((win_63_19_z3v8).1))))))))))))))))))))
    have hc : (1002174.028987 : ℝ) ≤ ((49459.188524894148112 : ℝ) + ((50485.087293052629066 : ℝ) + ((49445.602933246920708 : ℝ) + ((50489.551737861611018 : ℝ) + ((50348.076483109696448 : ℝ) + ((49991.030959361174212 : ℝ) + ((49095.038074219422569 : ℝ) + ((50857.725897311885743 : ℝ) + ((50482.694867262308334 : ℝ) + ((50143.544556938681247 : ℝ) + ((49750.482427581004480 : ℝ) + ((50129.963540578797212 : ℝ) + ((49754.823452262027516 : ℝ) + ((49846.838275664030032 : ℝ) + ((50244.374645845691304 : ℝ) + ((50659.894493490672859 : ℝ) + ((50608.179523128336699 : ℝ) + ((50179.053664966412728 : ℝ) + ((50037.438006507320015 : ℝ) + (50165.439630677847045 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_63_0_z3v8).2) (add_le_add ((win_63_1_z3v8).2) (add_le_add ((win_63_2_z3v8).2) (add_le_add ((win_63_3_z3v8).2) (add_le_add ((win_63_4_z3v8).2) (add_le_add ((win_63_5_z3v8).2) (add_le_add ((win_63_6_z3v8).2) (add_le_add ((win_63_7_z3v8).2) (add_le_add ((win_63_8_z3v8).2) (add_le_add ((win_63_9_z3v8).2) (add_le_add ((win_63_10_z3v8).2) (add_le_add ((win_63_11_z3v8).2) (add_le_add ((win_63_12_z3v8).2) (add_le_add ((win_63_13_z3v8).2) (add_le_add ((win_63_14_z3v8).2) (add_le_add ((win_63_15_z3v8).2) (add_le_add ((win_63_16_z3v8).2) (add_le_add ((win_63_17_z3v8).2) (add_le_add ((win_63_18_z3v8).2) ((win_63_19_z3v8).2))))))))))))))))))))
    have hc : ((49459.188524894150159 : ℝ) + ((50485.087293052631155 : ℝ) + ((49445.602933246922755 : ℝ) + ((50489.551737861613108 : ℝ) + ((50348.076483109698532 : ℝ) + ((49991.030959361176280 : ℝ) + ((49095.038074219424601 : ℝ) + ((50857.725897311887848 : ℝ) + ((50482.694867262310423 : ℝ) + ((50143.544556938683322 : ℝ) + ((49750.482427581006538 : ℝ) + ((50129.963540578799286 : ℝ) + ((49754.823452262029575 : ℝ) + ((49846.838275664032094 : ℝ) + ((50244.374645845693383 : ℝ) + ((50659.894493490674955 : ℝ) + ((50608.179523128338793 : ℝ) + ((50179.053664966414804 : ℝ) + ((50037.438006507322084 : ℝ) + (50165.439630677849119 : ℝ)))))))))))))))))))) ≤ (1002174.028988 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
