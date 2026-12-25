import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB43AZ3v8
import LeanLab.BS2022GRH.ChunksB43BZ3v8
import LeanLab.BS2022GRH.ChunksB43CZ3v8
import LeanLab.BS2022GRH.ChunksB43DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_43_z3v8 : (999874.465444 : ℝ) ≤
    ∑ p ∈ (Ico 43000000 44000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 43000000 44000000).filter Nat.Prime, log (p : ℝ)) ≤ 999874.465445 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43000000) (b := 43050000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43050000) (b := 43100000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43100000) (b := 43150000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43150000) (b := 43200000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43200000) (b := 43250000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43250000) (b := 43300000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43300000) (b := 43350000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43350000) (b := 43400000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43400000) (b := 43450000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43450000) (b := 43500000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43500000) (b := 43550000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43550000) (b := 43600000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43600000) (b := 43650000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43650000) (b := 43700000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43700000) (b := 43750000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43750000) (b := 43800000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43800000) (b := 43850000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43850000) (b := 43900000) (c := 44000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 43900000) (b := 43950000) (c := 44000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_43_0_z3v8).1) (add_le_add ((win_43_1_z3v8).1) (add_le_add ((win_43_2_z3v8).1) (add_le_add ((win_43_3_z3v8).1) (add_le_add ((win_43_4_z3v8).1) (add_le_add ((win_43_5_z3v8).1) (add_le_add ((win_43_6_z3v8).1) (add_le_add ((win_43_7_z3v8).1) (add_le_add ((win_43_8_z3v8).1) (add_le_add ((win_43_9_z3v8).1) (add_le_add ((win_43_10_z3v8).1) (add_le_add ((win_43_11_z3v8).1) (add_le_add ((win_43_12_z3v8).1) (add_le_add ((win_43_13_z3v8).1) (add_le_add ((win_43_14_z3v8).1) (add_le_add ((win_43_15_z3v8).1) (add_le_add ((win_43_16_z3v8).1) (add_le_add ((win_43_17_z3v8).1) (add_le_add ((win_43_18_z3v8).1) ((win_43_19_z3v8).1))))))))))))))))))))
    have hc : (999874.465444 : ℝ) ≤ ((49146.109213625269309 : ℝ) + ((50889.628094209887155 : ℝ) + ((49943.685312542700803 : ℝ) + ((49929.382539456574232 : ℝ) + ((50126.072314711474281 : ℝ) + ((49373.312654702598694 : ℝ) + ((50537.114225694416513 : ℝ) + ((49960.102711547826321 : ℝ) + ((50490.988355005152354 : ℝ) + ((50037.011342648413171 : ℝ) + ((50462.403153703038742 : ℝ) + ((50025.929163320537181 : ℝ) + ((49220.017125413014717 : ℝ) + ((49135.257239116128276 : ℝ) + ((49719.021347111992812 : ℝ) + ((50232.495309170454674 : ℝ) + ((50024.628473639128736 : ℝ) + ((49587.932612944235852 : ℝ) + ((50048.716124027005201 : ℝ) + (50984.658131540568237 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_43_0_z3v8).2) (add_le_add ((win_43_1_z3v8).2) (add_le_add ((win_43_2_z3v8).2) (add_le_add ((win_43_3_z3v8).2) (add_le_add ((win_43_4_z3v8).2) (add_le_add ((win_43_5_z3v8).2) (add_le_add ((win_43_6_z3v8).2) (add_le_add ((win_43_7_z3v8).2) (add_le_add ((win_43_8_z3v8).2) (add_le_add ((win_43_9_z3v8).2) (add_le_add ((win_43_10_z3v8).2) (add_le_add ((win_43_11_z3v8).2) (add_le_add ((win_43_12_z3v8).2) (add_le_add ((win_43_13_z3v8).2) (add_le_add ((win_43_14_z3v8).2) (add_le_add ((win_43_15_z3v8).2) (add_le_add ((win_43_16_z3v8).2) (add_le_add ((win_43_17_z3v8).2) (add_le_add ((win_43_18_z3v8).2) ((win_43_19_z3v8).2))))))))))))))))))))
    have hc : ((49146.109213625271385 : ℝ) + ((50889.628094209889304 : ℝ) + ((49943.685312542702912 : ℝ) + ((49929.382539456576340 : ℝ) + ((50126.072314711476397 : ℝ) + ((49373.312654702600779 : ℝ) + ((50537.114225694418646 : ℝ) + ((49960.102711547828430 : ℝ) + ((50490.988355005154485 : ℝ) + ((50037.011342648415283 : ℝ) + ((50462.403153703040872 : ℝ) + ((50025.929163320539292 : ℝ) + ((49220.017125413016794 : ℝ) + ((49135.257239116130349 : ℝ) + ((49719.021347111994909 : ℝ) + ((50232.495309170456793 : ℝ) + ((50024.628473639130846 : ℝ) + ((49587.932612944237944 : ℝ) + ((50048.716124027007313 : ℝ) + (50984.658131540570388 : ℝ)))))))))))))))))))) ≤ (999874.465445 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
