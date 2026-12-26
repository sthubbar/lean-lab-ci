import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB50AZ3v8
import LeanLab.BS2022GRH.ChunksB50BZ3v8
import LeanLab.BS2022GRH.ChunksB50CZ3v8
import LeanLab.BS2022GRH.ChunksB50DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_50_z3v8 : (999683.815358 : ℝ) ≤
    ∑ p ∈ (Ico 50000000 51000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 50000000 51000000).filter Nat.Prime, log (p : ℝ)) ≤ 999683.815359 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50000000) (b := 50050000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50050000) (b := 50100000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50100000) (b := 50150000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50150000) (b := 50200000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50200000) (b := 50250000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50250000) (b := 50300000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50300000) (b := 50350000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50350000) (b := 50400000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50400000) (b := 50450000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50450000) (b := 50500000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50500000) (b := 50550000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50550000) (b := 50600000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50600000) (b := 50650000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50650000) (b := 50700000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50700000) (b := 50750000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50750000) (b := 50800000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50800000) (b := 50850000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50850000) (b := 50900000) (c := 51000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 50900000) (b := 50950000) (c := 51000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_50_0_z3v8).1) (add_le_add ((win_50_1_z3v8).1) (add_le_add ((win_50_2_z3v8).1) (add_le_add ((win_50_3_z3v8).1) (add_le_add ((win_50_4_z3v8).1) (add_le_add ((win_50_5_z3v8).1) (add_le_add ((win_50_6_z3v8).1) (add_le_add ((win_50_7_z3v8).1) (add_le_add ((win_50_8_z3v8).1) (add_le_add ((win_50_9_z3v8).1) (add_le_add ((win_50_10_z3v8).1) (add_le_add ((win_50_11_z3v8).1) (add_le_add ((win_50_12_z3v8).1) (add_le_add ((win_50_13_z3v8).1) (add_le_add ((win_50_14_z3v8).1) (add_le_add ((win_50_15_z3v8).1) (add_le_add ((win_50_16_z3v8).1) (add_le_add ((win_50_17_z3v8).1) (add_le_add ((win_50_18_z3v8).1) ((win_50_19_z3v8).1))))))))))))))))))))
    have hc : (999683.815358 : ℝ) ≤ ((49496.680404155565572 : ℝ) + ((49659.022783629526148 : ℝ) + ((50441.920444193424270 : ℝ) + ((49451.831645229496557 : ℝ) + ((50128.420083804016633 : ℝ) + ((50095.791605017158784 : ℝ) + ((50630.605671584002144 : ℝ) + ((49321.056475347537798 : ℝ) + ((49802.691409654213458 : ℝ) + ((50355.310367022381966 : ℝ) + ((50092.050286415148981 : ℝ) + ((50609.264885478395723 : ℝ) + ((49742.840376951941547 : ℝ) + ((49958.504536067567366 : ℝ) + ((50475.814056207609968 : ℝ) + ((49733.383239384672293 : ℝ) + ((50641.091249736471710 : ℝ) + ((49330.757295536527821 : ℝ) + ((49777.139543208104777 : ℝ) + (49939.638999725138246 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_50_0_z3v8).2) (add_le_add ((win_50_1_z3v8).2) (add_le_add ((win_50_2_z3v8).2) (add_le_add ((win_50_3_z3v8).2) (add_le_add ((win_50_4_z3v8).2) (add_le_add ((win_50_5_z3v8).2) (add_le_add ((win_50_6_z3v8).2) (add_le_add ((win_50_7_z3v8).2) (add_le_add ((win_50_8_z3v8).2) (add_le_add ((win_50_9_z3v8).2) (add_le_add ((win_50_10_z3v8).2) (add_le_add ((win_50_11_z3v8).2) (add_le_add ((win_50_12_z3v8).2) (add_le_add ((win_50_13_z3v8).2) (add_le_add ((win_50_14_z3v8).2) (add_le_add ((win_50_15_z3v8).2) (add_le_add ((win_50_16_z3v8).2) (add_le_add ((win_50_17_z3v8).2) (add_le_add ((win_50_18_z3v8).2) ((win_50_19_z3v8).2))))))))))))))))))))
    have hc : ((49496.680404155567644 : ℝ) + ((49659.022783629528227 : ℝ) + ((50441.920444193426382 : ℝ) + ((49451.831645229498627 : ℝ) + ((50128.420083804018731 : ℝ) + ((50095.791605017160881 : ℝ) + ((50630.605671584004263 : ℝ) + ((49321.056475347539863 : ℝ) + ((49802.691409654215542 : ℝ) + ((50355.310367022384074 : ℝ) + ((50092.050286415151077 : ℝ) + ((50609.264885478397841 : ℝ) + ((49742.840376951943629 : ℝ) + ((49958.504536067569456 : ℝ) + ((50475.814056207612080 : ℝ) + ((49733.383239384674373 : ℝ) + ((50641.091249736473829 : ℝ) + ((49330.757295536529884 : ℝ) + ((49777.139543208106859 : ℝ) + (49939.638999725140335 : ℝ)))))))))))))))))))) ≤ (999683.815359 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
