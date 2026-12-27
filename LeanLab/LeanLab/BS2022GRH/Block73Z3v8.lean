import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB73AZ3v8
import LeanLab.BS2022GRH.ChunksB73BZ3v8
import LeanLab.BS2022GRH.ChunksB73CZ3v8
import LeanLab.BS2022GRH.ChunksB73DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_73_z3v8 : (999192.371061 : ℝ) ≤
    ∑ p ∈ (Ico 73000000 74000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 73000000 74000000).filter Nat.Prime, log (p : ℝ)) ≤ 999192.371062 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73000000) (b := 73050000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73050000) (b := 73100000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73100000) (b := 73150000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73150000) (b := 73200000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73200000) (b := 73250000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73250000) (b := 73300000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73300000) (b := 73350000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73350000) (b := 73400000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73400000) (b := 73450000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73450000) (b := 73500000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73500000) (b := 73550000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73550000) (b := 73600000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73600000) (b := 73650000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73650000) (b := 73700000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73700000) (b := 73750000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73750000) (b := 73800000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73800000) (b := 73850000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73850000) (b := 73900000) (c := 74000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 73900000) (b := 73950000) (c := 74000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_73_0_z3v8).1) (add_le_add ((win_73_1_z3v8).1) (add_le_add ((win_73_2_z3v8).1) (add_le_add ((win_73_3_z3v8).1) (add_le_add ((win_73_4_z3v8).1) (add_le_add ((win_73_5_z3v8).1) (add_le_add ((win_73_6_z3v8).1) (add_le_add ((win_73_7_z3v8).1) (add_le_add ((win_73_8_z3v8).1) (add_le_add ((win_73_9_z3v8).1) (add_le_add ((win_73_10_z3v8).1) (add_le_add ((win_73_11_z3v8).1) (add_le_add ((win_73_12_z3v8).1) (add_le_add ((win_73_13_z3v8).1) (add_le_add ((win_73_14_z3v8).1) (add_le_add ((win_73_15_z3v8).1) (add_le_add ((win_73_16_z3v8).1) (add_le_add ((win_73_17_z3v8).1) (add_le_add ((win_73_18_z3v8).1) ((win_73_19_z3v8).1))))))))))))))))))))
    have hc : (999192.371061 : ℝ) ≤ ((50009.642409241697927 : ℝ) + ((49667.490055623870164 : ℝ) + ((49868.555828380010442 : ℝ) + ((49091.784413932400631 : ℝ) + ((49745.552449679296379 : ℝ) + ((50182.059056940513265 : ℝ) + ((50383.163133264027298 : ℝ) + ((50022.841135796287546 : ℝ) + ((49390.821092228836280 : ℝ) + ((49501.347808249417470 : ℝ) + ((50408.856652734482449 : ℝ) + ((51044.727826591988833 : ℝ) + ((49488.808630980630519 : ℝ) + ((50704.372297975345375 : ℝ) + ((49673.660382038436718 : ℝ) + ((49621.172893649836815 : ℝ) + ((49804.194777525645498 : ℝ) + ((50856.901649657302703 : ℝ) + ((49554.259824634485572 : ℝ) + (50172.158741978948370 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_73_0_z3v8).2) (add_le_add ((win_73_1_z3v8).2) (add_le_add ((win_73_2_z3v8).2) (add_le_add ((win_73_3_z3v8).2) (add_le_add ((win_73_4_z3v8).2) (add_le_add ((win_73_5_z3v8).2) (add_le_add ((win_73_6_z3v8).2) (add_le_add ((win_73_7_z3v8).2) (add_le_add ((win_73_8_z3v8).2) (add_le_add ((win_73_9_z3v8).2) (add_le_add ((win_73_10_z3v8).2) (add_le_add ((win_73_11_z3v8).2) (add_le_add ((win_73_12_z3v8).2) (add_le_add ((win_73_13_z3v8).2) (add_le_add ((win_73_14_z3v8).2) (add_le_add ((win_73_15_z3v8).2) (add_le_add ((win_73_16_z3v8).2) (add_le_add ((win_73_17_z3v8).2) (add_le_add ((win_73_18_z3v8).2) ((win_73_19_z3v8).2))))))))))))))))))))
    have hc : ((50009.642409241700058 : ℝ) + ((49667.490055623872280 : ℝ) + ((49868.555828380012566 : ℝ) + ((49091.784413932402722 : ℝ) + ((49745.552449679298498 : ℝ) + ((50182.059056940515402 : ℝ) + ((50383.163133264029444 : ℝ) + ((50022.841135796289676 : ℝ) + ((49390.821092228838384 : ℝ) + ((49501.347808249419578 : ℝ) + ((50408.856652734484595 : ℝ) + ((51044.727826591991007 : ℝ) + ((49488.808630980632626 : ℝ) + ((50704.372297975347534 : ℝ) + ((49673.660382038438833 : ℝ) + ((49621.172893649838927 : ℝ) + ((49804.194777525647618 : ℝ) + ((50856.901649657304869 : ℝ) + ((49554.259824634487682 : ℝ) + (50172.158741978950506 : ℝ)))))))))))))))))))) ≤ (999192.371062 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
