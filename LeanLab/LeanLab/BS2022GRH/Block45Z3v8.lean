import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB45AZ3v8
import LeanLab.BS2022GRH.ChunksB45BZ3v8
import LeanLab.BS2022GRH.ChunksB45CZ3v8
import LeanLab.BS2022GRH.ChunksB45DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_45_z3v8 : (1003204.847886 : ℝ) ≤
    ∑ p ∈ (Ico 45000000 46000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 45000000 46000000).filter Nat.Prime, log (p : ℝ)) ≤ 1003204.847887 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45000000) (b := 45050000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45050000) (b := 45100000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45100000) (b := 45150000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45150000) (b := 45200000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45200000) (b := 45250000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45250000) (b := 45300000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45300000) (b := 45350000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45350000) (b := 45400000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45400000) (b := 45450000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45450000) (b := 45500000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45500000) (b := 45550000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45550000) (b := 45600000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45600000) (b := 45650000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45650000) (b := 45700000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45700000) (b := 45750000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45750000) (b := 45800000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45800000) (b := 45850000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45850000) (b := 45900000) (c := 46000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 45900000) (b := 45950000) (c := 46000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_45_0_z3v8).1) (add_le_add ((win_45_1_z3v8).1) (add_le_add ((win_45_2_z3v8).1) (add_le_add ((win_45_3_z3v8).1) (add_le_add ((win_45_4_z3v8).1) (add_le_add ((win_45_5_z3v8).1) (add_le_add ((win_45_6_z3v8).1) (add_le_add ((win_45_7_z3v8).1) (add_le_add ((win_45_8_z3v8).1) (add_le_add ((win_45_9_z3v8).1) (add_le_add ((win_45_10_z3v8).1) (add_le_add ((win_45_11_z3v8).1) (add_le_add ((win_45_12_z3v8).1) (add_le_add ((win_45_13_z3v8).1) (add_le_add ((win_45_14_z3v8).1) (add_le_add ((win_45_15_z3v8).1) (add_le_add ((win_45_16_z3v8).1) (add_le_add ((win_45_17_z3v8).1) (add_le_add ((win_45_18_z3v8).1) ((win_45_19_z3v8).1))))))))))))))))))))
    have hc : (1003204.847886 : ℝ) ≤ ((50242.396675605550717 : ℝ) + ((50668.507886606684752 : ℝ) + ((49913.848969305439023 : ℝ) + ((49176.698877699520290 : ℝ) + ((50783.850110633032722 : ℝ) + ((50522.606448777419594 : ℝ) + ((50860.726294880871173 : ℝ) + ((50158.680857177372074 : ℝ) + ((50302.899405543877600 : ℝ) + ((50094.407354461285180 : ℝ) + ((50203.343310251614049 : ℝ) + ((50329.927923375462175 : ℝ) + ((49997.956066059468336 : ℝ) + ((50106.893057223202050 : ℝ) + ((50092.376817072180198 : ℝ) + ((49301.664636481463536 : ℝ) + ((49939.806883723459757 : ℝ) + ((50895.538343466144811 : ℝ) + ((50140.034872791383989 : ℝ) + (49472.683095634426352 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_45_0_z3v8).2) (add_le_add ((win_45_1_z3v8).2) (add_le_add ((win_45_2_z3v8).2) (add_le_add ((win_45_3_z3v8).2) (add_le_add ((win_45_4_z3v8).2) (add_le_add ((win_45_5_z3v8).2) (add_le_add ((win_45_6_z3v8).2) (add_le_add ((win_45_7_z3v8).2) (add_le_add ((win_45_8_z3v8).2) (add_le_add ((win_45_9_z3v8).2) (add_le_add ((win_45_10_z3v8).2) (add_le_add ((win_45_11_z3v8).2) (add_le_add ((win_45_12_z3v8).2) (add_le_add ((win_45_13_z3v8).2) (add_le_add ((win_45_14_z3v8).2) (add_le_add ((win_45_15_z3v8).2) (add_le_add ((win_45_16_z3v8).2) (add_le_add ((win_45_17_z3v8).2) (add_le_add ((win_45_18_z3v8).2) ((win_45_19_z3v8).2))))))))))))))))))))
    have hc : ((50242.396675605552834 : ℝ) + ((50668.507886606686887 : ℝ) + ((49913.848969305441125 : ℝ) + ((49176.698877699522361 : ℝ) + ((50783.850110633034861 : ℝ) + ((50522.606448777421721 : ℝ) + ((50860.726294880873315 : ℝ) + ((50158.680857177374186 : ℝ) + ((50302.899405543879718 : ℝ) + ((50094.407354461287289 : ℝ) + ((50203.343310251616162 : ℝ) + ((50329.927923375464294 : ℝ) + ((49997.956066059470440 : ℝ) + ((50106.893057223204159 : ℝ) + ((50092.376817072182307 : ℝ) + ((49301.664636481465610 : ℝ) + ((49939.806883723461859 : ℝ) + ((50895.538343466146952 : ℝ) + ((50140.034872791386099 : ℝ) + (49472.683095634428433 : ℝ)))))))))))))))))))) ≤ (1003204.847887 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
