import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB89AZ3v8
import LeanLab.BS2022GRH.ChunksB89BZ3v8
import LeanLab.BS2022GRH.ChunksB89CZ3v8
import LeanLab.BS2022GRH.ChunksB89DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_89_z3v8 : (995848.311677 : ℝ) ≤
    ∑ p ∈ (Ico 89000000 90000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 89000000 90000000).filter Nat.Prime, log (p : ℝ)) ≤ 995848.311678 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89000000) (b := 89050000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89050000) (b := 89100000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89100000) (b := 89150000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89150000) (b := 89200000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89200000) (b := 89250000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89250000) (b := 89300000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89300000) (b := 89350000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89350000) (b := 89400000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89400000) (b := 89450000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89450000) (b := 89500000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89500000) (b := 89550000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89550000) (b := 89600000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89600000) (b := 89650000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89650000) (b := 89700000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89700000) (b := 89750000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89750000) (b := 89800000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89800000) (b := 89850000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89850000) (b := 89900000) (c := 90000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 89900000) (b := 89950000) (c := 90000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_89_0_z3v8).1) (add_le_add ((win_89_1_z3v8).1) (add_le_add ((win_89_2_z3v8).1) (add_le_add ((win_89_3_z3v8).1) (add_le_add ((win_89_4_z3v8).1) (add_le_add ((win_89_5_z3v8).1) (add_le_add ((win_89_6_z3v8).1) (add_le_add ((win_89_7_z3v8).1) (add_le_add ((win_89_8_z3v8).1) (add_le_add ((win_89_9_z3v8).1) (add_le_add ((win_89_10_z3v8).1) (add_le_add ((win_89_11_z3v8).1) (add_le_add ((win_89_12_z3v8).1) (add_le_add ((win_89_13_z3v8).1) (add_le_add ((win_89_14_z3v8).1) (add_le_add ((win_89_15_z3v8).1) (add_le_add ((win_89_16_z3v8).1) (add_le_add ((win_89_17_z3v8).1) (add_le_add ((win_89_18_z3v8).1) ((win_89_19_z3v8).1))))))))))))))))))))
    have hc : (995848.311677 : ℝ) ≤ ((49238.917188074654195 : ℝ) + ((49990.925401658106546 : ℝ) + ((50010.757620871121441 : ℝ) + ((50964.209088262649373 : ℝ) + ((50379.967163731268470 : ℝ) + ((50198.432895139392349 : ℝ) + ((49650.735876615344697 : ℝ) + ((48864.992680716765829 : ℝ) + ((49965.006286027098759 : ℝ) + ((49929.922926878030617 : ℝ) + ((49345.522371000879245 : ℝ) + ((49694.928391836833416 : ℝ) + ((49842.924454014717992 : ℝ) + ((49240.168101718096171 : ℝ) + ((49571.289868638710106 : ℝ) + ((49078.354557653466678 : ℝ) + ((50160.337485694721749 : ℝ) + ((50088.595643184471034 : ℝ) + ((49613.939769706056236 : ℝ) + (50018.383905843241848 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_89_0_z3v8).2) (add_le_add ((win_89_1_z3v8).2) (add_le_add ((win_89_2_z3v8).2) (add_le_add ((win_89_3_z3v8).2) (add_le_add ((win_89_4_z3v8).2) (add_le_add ((win_89_5_z3v8).2) (add_le_add ((win_89_6_z3v8).2) (add_le_add ((win_89_7_z3v8).2) (add_le_add ((win_89_8_z3v8).2) (add_le_add ((win_89_9_z3v8).2) (add_le_add ((win_89_10_z3v8).2) (add_le_add ((win_89_11_z3v8).2) (add_le_add ((win_89_12_z3v8).2) (add_le_add ((win_89_13_z3v8).2) (add_le_add ((win_89_14_z3v8).2) (add_le_add ((win_89_15_z3v8).2) (add_le_add ((win_89_16_z3v8).2) (add_le_add ((win_89_17_z3v8).2) (add_le_add ((win_89_18_z3v8).2) ((win_89_19_z3v8).2))))))))))))))))))))
    have hc : ((49238.917188074656270 : ℝ) + ((49990.925401658108652 : ℝ) + ((50010.757620871123549 : ℝ) + ((50964.209088262651520 : ℝ) + ((50379.967163731270592 : ℝ) + ((50198.432895139394464 : ℝ) + ((49650.735876615346789 : ℝ) + ((48864.992680716767887 : ℝ) + ((49965.006286027100864 : ℝ) + ((49929.922926878032720 : ℝ) + ((49345.522371000881323 : ℝ) + ((49694.928391836835510 : ℝ) + ((49842.924454014720091 : ℝ) + ((49240.168101718098245 : ℝ) + ((49571.289868638712194 : ℝ) + ((49078.354557653468745 : ℝ) + ((50160.337485694723862 : ℝ) + ((50088.595643184473144 : ℝ) + ((49613.939769706058325 : ℝ) + (50018.383905843243954 : ℝ)))))))))))))))))))) ≤ (995848.311678 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
