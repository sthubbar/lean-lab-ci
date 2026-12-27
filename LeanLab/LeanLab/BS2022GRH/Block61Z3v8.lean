import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB61AZ3v8
import LeanLab.BS2022GRH.ChunksB61BZ3v8
import LeanLab.BS2022GRH.ChunksB61CZ3v8
import LeanLab.BS2022GRH.ChunksB61DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_61_z3v8 : (996353.896012 : ℝ) ≤
    ∑ p ∈ (Ico 61000000 62000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 61000000 62000000).filter Nat.Prime, log (p : ℝ)) ≤ 996353.896013 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61000000) (b := 61050000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61050000) (b := 61100000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61100000) (b := 61150000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61150000) (b := 61200000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61200000) (b := 61250000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61250000) (b := 61300000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61300000) (b := 61350000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61350000) (b := 61400000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61400000) (b := 61450000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61450000) (b := 61500000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61500000) (b := 61550000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61550000) (b := 61600000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61600000) (b := 61650000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61650000) (b := 61700000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61700000) (b := 61750000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61750000) (b := 61800000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61800000) (b := 61850000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61850000) (b := 61900000) (c := 62000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 61900000) (b := 61950000) (c := 62000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_61_0_z3v8).1) (add_le_add ((win_61_1_z3v8).1) (add_le_add ((win_61_2_z3v8).1) (add_le_add ((win_61_3_z3v8).1) (add_le_add ((win_61_4_z3v8).1) (add_le_add ((win_61_5_z3v8).1) (add_le_add ((win_61_6_z3v8).1) (add_le_add ((win_61_7_z3v8).1) (add_le_add ((win_61_8_z3v8).1) (add_le_add ((win_61_9_z3v8).1) (add_le_add ((win_61_10_z3v8).1) (add_le_add ((win_61_11_z3v8).1) (add_le_add ((win_61_12_z3v8).1) (add_le_add ((win_61_13_z3v8).1) (add_le_add ((win_61_14_z3v8).1) (add_le_add ((win_61_15_z3v8).1) (add_le_add ((win_61_16_z3v8).1) (add_le_add ((win_61_17_z3v8).1) (add_le_add ((win_61_18_z3v8).1) ((win_61_19_z3v8).1))))))))))))))))))))
    have hc : (996353.896012 : ℝ) ≤ ((49890.268803988935619 : ℝ) + ((49139.578164483060179 : ℝ) + ((50127.894539986457747 : ℝ) + ((48749.638048831800415 : ℝ) + ((50204.174903742406150 : ℝ) + ((49543.013157987143759 : ℝ) + ((49240.441716943498745 : ℝ) + ((50354.495957388320216 : ℝ) + ((49944.333424942542664 : ℝ) + ((50430.806896313831833 : ℝ) + ((49339.064948610072546 : ℝ) + ((49592.395613506687028 : ℝ) + ((49594.635600533178628 : ℝ) + ((50152.933180705142927 : ℝ) + ((50029.641753920725090 : ℝ) + ((49583.416487683871220 : ℝ) + ((50464.713178538913162 : ℝ) + ((49785.230639760566834 : ℝ) + ((50397.495415240731822 : ℝ) + (49789.723579256109713 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_61_0_z3v8).2) (add_le_add ((win_61_1_z3v8).2) (add_le_add ((win_61_2_z3v8).2) (add_le_add ((win_61_3_z3v8).2) (add_le_add ((win_61_4_z3v8).2) (add_le_add ((win_61_5_z3v8).2) (add_le_add ((win_61_6_z3v8).2) (add_le_add ((win_61_7_z3v8).2) (add_le_add ((win_61_8_z3v8).2) (add_le_add ((win_61_9_z3v8).2) (add_le_add ((win_61_10_z3v8).2) (add_le_add ((win_61_11_z3v8).2) (add_le_add ((win_61_12_z3v8).2) (add_le_add ((win_61_13_z3v8).2) (add_le_add ((win_61_14_z3v8).2) (add_le_add ((win_61_15_z3v8).2) (add_le_add ((win_61_16_z3v8).2) (add_le_add ((win_61_17_z3v8).2) (add_le_add ((win_61_18_z3v8).2) ((win_61_19_z3v8).2))))))))))))))))))))
    have hc : ((49890.268803988937685 : ℝ) + ((49139.578164483062214 : ℝ) + ((50127.894539986459822 : ℝ) + ((48749.638048831802433 : ℝ) + ((50204.174903742408229 : ℝ) + ((49543.013157987145811 : ℝ) + ((49240.441716943500784 : ℝ) + ((50354.495957388322300 : ℝ) + ((49944.333424942544732 : ℝ) + ((50430.806896313833920 : ℝ) + ((49339.064948610074589 : ℝ) + ((49592.395613506689081 : ℝ) + ((49594.635600533180680 : ℝ) + ((50152.933180705145003 : ℝ) + ((50029.641753920727161 : ℝ) + ((49583.416487683873272 : ℝ) + ((50464.713178538915250 : ℝ) + ((49785.230639760568895 : ℝ) + ((50397.495415240733908 : ℝ) + (49789.723579256111773 : ℝ)))))))))))))))))))) ≤ (996353.896013 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
