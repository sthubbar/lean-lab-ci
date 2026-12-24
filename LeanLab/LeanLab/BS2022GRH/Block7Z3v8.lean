import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB7AZ3v8
import LeanLab.BS2022GRH.ChunksB7BZ3v8
import LeanLab.BS2022GRH.ChunksB7CZ3v8
import LeanLab.BS2022GRH.ChunksB7DZ3v8
import LeanLab.BS2022GRH.ChunksB7EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_7_z3v8 : (999305.247756 : ℝ) ≤
    ∑ p ∈ (Ico 7000000 8000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 7000000 8000000).filter Nat.Prime, log (p : ℝ)) ≤ 999305.247757 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7000000) (b := 7050000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7050000) (b := 7100000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7100000) (b := 7150000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7150000) (b := 7200000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7200000) (b := 7250000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7250000) (b := 7300000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7300000) (b := 7350000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7350000) (b := 7400000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7400000) (b := 7450000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7450000) (b := 7500000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7500000) (b := 7550000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7550000) (b := 7600000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7600000) (b := 7650000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7650000) (b := 7700000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7700000) (b := 7750000) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7750000) (b := 7777777) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7777777) (b := 7827777) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7827777) (b := 7877777) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7877777) (b := 7927777) (c := 8000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 7927777) (b := 7977777) (c := 8000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_7_0_z3v8).1) (add_le_add ((win_7_1_z3v8).1) (add_le_add ((win_7_2_z3v8).1) (add_le_add ((win_7_3_z3v8).1) (add_le_add ((win_7_4_z3v8).1) (add_le_add ((win_7_5_z3v8).1) (add_le_add ((win_7_6_z3v8).1) (add_le_add ((win_7_7_z3v8).1) (add_le_add ((win_7_8_z3v8).1) (add_le_add ((win_7_9_z3v8).1) (add_le_add ((win_7_10_z3v8).1) (add_le_add ((win_7_11_z3v8).1) (add_le_add ((win_7_12_z3v8).1) (add_le_add ((win_7_13_z3v8).1) (add_le_add ((win_7_14_z3v8).1) (add_le_add ((win_7_15_z3v8).1) (add_le_add ((win_7_16_z3v8).1) (add_le_add ((win_7_17_z3v8).1) (add_le_add ((win_7_18_z3v8).1) (add_le_add ((win_7_19_z3v8).1) ((win_7_20_z3v8).1)))))))))))))))))))))
    have hc : (999305.247756 : ℝ) ≤ ((50700.306892802699290 : ℝ) + ((49697.872379496539150 : ℝ) + ((49735.712383461721177 : ℝ) + ((49757.827233633949747 : ℝ) + ((50142.986818341431860 : ℝ) + ((50117.466070543860644 : ℝ) + ((49491.063726644986162 : ℝ) + ((50049.971026482480037 : ℝ) + ((50387.925731707413114 : ℝ) + ((49285.544477681741171 : ℝ) + ((49971.362363556993870 : ℝ) + ((49865.501863619988229 : ℝ) + ((50314.006194633038803 : ℝ) + ((50255.566806787715128 : ℝ) + ((49419.642931935872559 : ℝ) + ((27557.476414897258726 : ℝ) + ((49879.358145566350121 : ℝ) + ((50470.942893905628029 : ℝ) + ((50205.233885755606567 : ℝ) + ((49986.910126826893653 : ℝ) + (22012.569388188304325 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_7_0_z3v8).2) (add_le_add ((win_7_1_z3v8).2) (add_le_add ((win_7_2_z3v8).2) (add_le_add ((win_7_3_z3v8).2) (add_le_add ((win_7_4_z3v8).2) (add_le_add ((win_7_5_z3v8).2) (add_le_add ((win_7_6_z3v8).2) (add_le_add ((win_7_7_z3v8).2) (add_le_add ((win_7_8_z3v8).2) (add_le_add ((win_7_9_z3v8).2) (add_le_add ((win_7_10_z3v8).2) (add_le_add ((win_7_11_z3v8).2) (add_le_add ((win_7_12_z3v8).2) (add_le_add ((win_7_13_z3v8).2) (add_le_add ((win_7_14_z3v8).2) (add_le_add ((win_7_15_z3v8).2) (add_le_add ((win_7_16_z3v8).2) (add_le_add ((win_7_17_z3v8).2) (add_le_add ((win_7_18_z3v8).2) (add_le_add ((win_7_19_z3v8).2) ((win_7_20_z3v8).2)))))))))))))))))))))
    have hc : ((50700.306892802701469 : ℝ) + ((49697.872379496541237 : ℝ) + ((49735.712383461723249 : ℝ) + ((49757.827233633951814 : ℝ) + ((50142.986818341433941 : ℝ) + ((50117.466070543862722 : ℝ) + ((49491.063726644988214 : ℝ) + ((50049.971026482482111 : ℝ) + ((50387.925731707415201 : ℝ) + ((49285.544477681743211 : ℝ) + ((49971.362363556995938 : ℝ) + ((49865.501863619990292 : ℝ) + ((50314.006194633040884 : ℝ) + ((50255.566806787717206 : ℝ) + ((49419.642931935874601 : ℝ) + ((27557.476414897259865 : ℝ) + ((49879.358145566352183 : ℝ) + ((50470.942893905630116 : ℝ) + ((50205.233885755608642 : ℝ) + ((49986.910126826895718 : ℝ) + (22012.569388188305235 : ℝ))))))))))))))))))))) ≤ (999305.247757 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
