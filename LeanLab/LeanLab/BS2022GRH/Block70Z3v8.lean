import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB70AZ3v8
import LeanLab.BS2022GRH.ChunksB70BZ3v8
import LeanLab.BS2022GRH.ChunksB70CZ3v8
import LeanLab.BS2022GRH.ChunksB70DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_70_z3v8 : (999494.881209 : ℝ) ≤
    ∑ p ∈ (Ico 70000000 71000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 70000000 71000000).filter Nat.Prime, log (p : ℝ)) ≤ 999494.881210 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70000000) (b := 70050000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70050000) (b := 70100000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70100000) (b := 70150000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70150000) (b := 70200000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70200000) (b := 70250000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70250000) (b := 70300000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70300000) (b := 70350000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70350000) (b := 70400000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70400000) (b := 70450000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70450000) (b := 70500000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70500000) (b := 70550000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70550000) (b := 70600000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70600000) (b := 70650000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70650000) (b := 70700000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70700000) (b := 70750000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70750000) (b := 70800000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70800000) (b := 70850000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70850000) (b := 70900000) (c := 71000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 70900000) (b := 70950000) (c := 71000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_70_0_z3v8).1) (add_le_add ((win_70_1_z3v8).1) (add_le_add ((win_70_2_z3v8).1) (add_le_add ((win_70_3_z3v8).1) (add_le_add ((win_70_4_z3v8).1) (add_le_add ((win_70_5_z3v8).1) (add_le_add ((win_70_6_z3v8).1) (add_le_add ((win_70_7_z3v8).1) (add_le_add ((win_70_8_z3v8).1) (add_le_add ((win_70_9_z3v8).1) (add_le_add ((win_70_10_z3v8).1) (add_le_add ((win_70_11_z3v8).1) (add_le_add ((win_70_12_z3v8).1) (add_le_add ((win_70_13_z3v8).1) (add_le_add ((win_70_14_z3v8).1) (add_le_add ((win_70_15_z3v8).1) (add_le_add ((win_70_16_z3v8).1) (add_le_add ((win_70_17_z3v8).1) (add_le_add ((win_70_18_z3v8).1) ((win_70_19_z3v8).1))))))))))))))))))))
    have hc : (999494.881209 : ℝ) ≤ ((50056.356720883075043 : ℝ) + ((49877.689119226833429 : ℝ) + ((49500.263058440899030 : ℝ) + ((50730.741500046684705 : ℝ) + ((50046.208541321769402 : ℝ) + ((50246.914504746938921 : ℝ) + ((49706.820549981498798 : ℝ) + ((50052.093983154724970 : ℝ) + ((50668.436136987257767 : ℝ) + ((50796.940566355354892 : ℝ) + ((49786.932211806920348 : ℝ) + ((50059.958663176278237 : ℝ) + ((48706.434061642563303 : ℝ) + ((49919.281465247113193 : ℝ) + ((50535.770284458106443 : ℝ) + ((48802.541818184653283 : ℝ) + ((49708.233160833566408 : ℝ) + ((50397.078488363368862 : ℝ) + ((49947.125639736163390 : ℝ) + (49949.060735322707757 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_70_0_z3v8).2) (add_le_add ((win_70_1_z3v8).2) (add_le_add ((win_70_2_z3v8).2) (add_le_add ((win_70_3_z3v8).2) (add_le_add ((win_70_4_z3v8).2) (add_le_add ((win_70_5_z3v8).2) (add_le_add ((win_70_6_z3v8).2) (add_le_add ((win_70_7_z3v8).2) (add_le_add ((win_70_8_z3v8).2) (add_le_add ((win_70_9_z3v8).2) (add_le_add ((win_70_10_z3v8).2) (add_le_add ((win_70_11_z3v8).2) (add_le_add ((win_70_12_z3v8).2) (add_le_add ((win_70_13_z3v8).2) (add_le_add ((win_70_14_z3v8).2) (add_le_add ((win_70_15_z3v8).2) (add_le_add ((win_70_16_z3v8).2) (add_le_add ((win_70_17_z3v8).2) (add_le_add ((win_70_18_z3v8).2) ((win_70_19_z3v8).2))))))))))))))))))))
    have hc : ((50056.356720883077181 : ℝ) + ((49877.689119226835559 : ℝ) + ((49500.263058440901143 : ℝ) + ((50730.741500046686871 : ℝ) + ((50046.208541321771539 : ℝ) + ((50246.914504746941066 : ℝ) + ((49706.820549981500920 : ℝ) + ((50052.093983154727107 : ℝ) + ((50668.436136987259930 : ℝ) + ((50796.940566355357061 : ℝ) + ((49786.932211806922473 : ℝ) + ((50059.958663176280374 : ℝ) + ((48706.434061642565382 : ℝ) + ((49919.281465247115323 : ℝ) + ((50535.770284458108599 : ℝ) + ((48802.541818184655366 : ℝ) + ((49708.233160833568530 : ℝ) + ((50397.078488363371013 : ℝ) + ((49947.125639736165522 : ℝ) + (49949.060735322709888 : ℝ)))))))))))))))))))) ≤ (999494.881210 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
