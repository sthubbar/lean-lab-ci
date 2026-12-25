import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB92AZ3v8
import LeanLab.BS2022GRH.ChunksB92BZ3v8
import LeanLab.BS2022GRH.ChunksB92CZ3v8
import LeanLab.BS2022GRH.ChunksB92DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_92_z3v8 : (998650.587642 : ℝ) ≤
    ∑ p ∈ (Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 92000000 93000000).filter Nat.Prime, log (p : ℝ)) ≤ 998650.587643 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92000000) (b := 92050000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92050000) (b := 92100000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92100000) (b := 92150000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92150000) (b := 92200000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92200000) (b := 92250000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92250000) (b := 92300000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92300000) (b := 92350000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92350000) (b := 92400000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92400000) (b := 92450000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92450000) (b := 92500000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92500000) (b := 92550000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92550000) (b := 92600000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92600000) (b := 92650000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92650000) (b := 92700000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92700000) (b := 92750000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92750000) (b := 92800000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92800000) (b := 92850000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92850000) (b := 92900000) (c := 93000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 92900000) (b := 92950000) (c := 93000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_92_0_z3v8).1) (add_le_add ((win_92_1_z3v8).1) (add_le_add ((win_92_2_z3v8).1) (add_le_add ((win_92_3_z3v8).1) (add_le_add ((win_92_4_z3v8).1) (add_le_add ((win_92_5_z3v8).1) (add_le_add ((win_92_6_z3v8).1) (add_le_add ((win_92_7_z3v8).1) (add_le_add ((win_92_8_z3v8).1) (add_le_add ((win_92_9_z3v8).1) (add_le_add ((win_92_10_z3v8).1) (add_le_add ((win_92_11_z3v8).1) (add_le_add ((win_92_12_z3v8).1) (add_le_add ((win_92_13_z3v8).1) (add_le_add ((win_92_14_z3v8).1) (add_le_add ((win_92_15_z3v8).1) (add_le_add ((win_92_16_z3v8).1) (add_le_add ((win_92_17_z3v8).1) (add_le_add ((win_92_18_z3v8).1) ((win_92_19_z3v8).1))))))))))))))))))))
    have hc : (998650.587642 : ℝ) ≤ ((49951.552025275389673 : ℝ) + ((50154.746521694305202 : ℝ) + ((50137.891871807949860 : ℝ) + ((49955.991026634249144 : ℝ) + ((49480.623517884795027 : ℝ) + ((49848.890702961908579 : ℝ) + ((49226.772349533435294 : ℝ) + ((50383.739055850260102 : ℝ) + ((50000.048463958973851 : ℝ) + ((50294.996645999935962 : ℝ) + ((49819.567828899837533 : ℝ) + ((49307.403677864447194 : ℝ) + ((50758.039087873740332 : ℝ) + ((50154.168815257537545 : ℝ) + ((50540.885946895427657 : ℝ) + ((49661.779843602893028 : ℝ) + ((50892.433250482961960 : ℝ) + ((49572.969303193027786 : ℝ) + ((50088.136916774686486 : ℝ) + (48419.950790202698122 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_92_0_z3v8).2) (add_le_add ((win_92_1_z3v8).2) (add_le_add ((win_92_2_z3v8).2) (add_le_add ((win_92_3_z3v8).2) (add_le_add ((win_92_4_z3v8).2) (add_le_add ((win_92_5_z3v8).2) (add_le_add ((win_92_6_z3v8).2) (add_le_add ((win_92_7_z3v8).2) (add_le_add ((win_92_8_z3v8).2) (add_le_add ((win_92_9_z3v8).2) (add_le_add ((win_92_10_z3v8).2) (add_le_add ((win_92_11_z3v8).2) (add_le_add ((win_92_12_z3v8).2) (add_le_add ((win_92_13_z3v8).2) (add_le_add ((win_92_14_z3v8).2) (add_le_add ((win_92_15_z3v8).2) (add_le_add ((win_92_16_z3v8).2) (add_le_add ((win_92_17_z3v8).2) (add_le_add ((win_92_18_z3v8).2) ((win_92_19_z3v8).2))))))))))))))))))))
    have hc : ((49951.552025275391774 : ℝ) + ((50154.746521694307311 : ℝ) + ((50137.891871807951969 : ℝ) + ((49955.991026634251245 : ℝ) + ((49480.623517884797108 : ℝ) + ((49848.890702961910676 : ℝ) + ((49226.772349533437364 : ℝ) + ((50383.739055850262221 : ℝ) + ((50000.048463958975954 : ℝ) + ((50294.996645999938077 : ℝ) + ((49819.567828899839628 : ℝ) + ((49307.403677864449268 : ℝ) + ((50758.039087873742466 : ℝ) + ((50154.168815257539654 : ℝ) + ((50540.885946895429782 : ℝ) + ((49661.779843602895116 : ℝ) + ((50892.433250482964099 : ℝ) + ((49572.969303193029871 : ℝ) + ((50088.136916774688592 : ℝ) + (48419.950790202700158 : ℝ)))))))))))))))))))) ≤ (998650.587643 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
