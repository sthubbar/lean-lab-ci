import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB58AZ3v8
import LeanLab.BS2022GRH.ChunksB58BZ3v8
import LeanLab.BS2022GRH.ChunksB58CZ3v8
import LeanLab.BS2022GRH.ChunksB58DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_58_z3v8 : (1001139.598443 : ℝ) ≤
    ∑ p ∈ (Ico 58000000 59000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 58000000 59000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001139.598444 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58000000) (b := 58050000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58050000) (b := 58100000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58100000) (b := 58150000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58150000) (b := 58200000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58200000) (b := 58250000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58250000) (b := 58300000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58300000) (b := 58350000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58350000) (b := 58400000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58400000) (b := 58450000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58450000) (b := 58500000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58500000) (b := 58550000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58550000) (b := 58600000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58600000) (b := 58650000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58650000) (b := 58700000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58700000) (b := 58750000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58750000) (b := 58800000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58800000) (b := 58850000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58850000) (b := 58900000) (c := 59000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 58900000) (b := 58950000) (c := 59000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_58_0_z3v8).1) (add_le_add ((win_58_1_z3v8).1) (add_le_add ((win_58_2_z3v8).1) (add_le_add ((win_58_3_z3v8).1) (add_le_add ((win_58_4_z3v8).1) (add_le_add ((win_58_5_z3v8).1) (add_le_add ((win_58_6_z3v8).1) (add_le_add ((win_58_7_z3v8).1) (add_le_add ((win_58_8_z3v8).1) (add_le_add ((win_58_9_z3v8).1) (add_le_add ((win_58_10_z3v8).1) (add_le_add ((win_58_11_z3v8).1) (add_le_add ((win_58_12_z3v8).1) (add_le_add ((win_58_13_z3v8).1) (add_le_add ((win_58_14_z3v8).1) (add_le_add ((win_58_15_z3v8).1) (add_le_add ((win_58_16_z3v8).1) (add_le_add ((win_58_17_z3v8).1) (add_le_add ((win_58_18_z3v8).1) ((win_58_19_z3v8).1))))))))))))))))))))
    have hc : (1001139.598443 : ℝ) ≤ ((50339.904200231174055 : ℝ) + ((50378.072978549983065 : ℝ) + ((49862.044704727767440 : ℝ) + ((49757.163624089521579 : ℝ) + ((50027.753878342426670 : ℝ) + ((49958.616383271881394 : ℝ) + ((49782.216732928020317 : ℝ) + ((50750.237600180648933 : ℝ) + ((49214.718341966148628 : ℝ) + ((50003.973453160917627 : ℝ) + ((50346.166382187919437 : ℝ) + ((50545.319900298462920 : ℝ) + ((50315.205566838127892 : ℝ) + ((49459.009658033139972 : ℝ) + ((50373.674065447665254 : ℝ) + ((50483.404428498036010 : ℝ) + ((50485.784307340403424 : ℝ) + ((50309.288254097233758 : ℝ) + ((49524.429796658933734 : ℝ) + (49222.614186947132375 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_58_0_z3v8).2) (add_le_add ((win_58_1_z3v8).2) (add_le_add ((win_58_2_z3v8).2) (add_le_add ((win_58_3_z3v8).2) (add_le_add ((win_58_4_z3v8).2) (add_le_add ((win_58_5_z3v8).2) (add_le_add ((win_58_6_z3v8).2) (add_le_add ((win_58_7_z3v8).2) (add_le_add ((win_58_8_z3v8).2) (add_le_add ((win_58_9_z3v8).2) (add_le_add ((win_58_10_z3v8).2) (add_le_add ((win_58_11_z3v8).2) (add_le_add ((win_58_12_z3v8).2) (add_le_add ((win_58_13_z3v8).2) (add_le_add ((win_58_14_z3v8).2) (add_le_add ((win_58_15_z3v8).2) (add_le_add ((win_58_16_z3v8).2) (add_le_add ((win_58_17_z3v8).2) (add_le_add ((win_58_18_z3v8).2) ((win_58_19_z3v8).2))))))))))))))))))))
    have hc : ((50339.904200231176146 : ℝ) + ((50378.072978549985157 : ℝ) + ((49862.044704727769510 : ℝ) + ((49757.163624089523645 : ℝ) + ((50027.753878342428747 : ℝ) + ((49958.616383271883468 : ℝ) + ((49782.216732928022384 : ℝ) + ((50750.237600180651040 : ℝ) + ((49214.718341966150671 : ℝ) + ((50003.973453160919702 : ℝ) + ((50346.166382187921526 : ℝ) + ((50545.319900298465018 : ℝ) + ((50315.205566838129980 : ℝ) + ((49459.009658033142025 : ℝ) + ((50373.674065447667345 : ℝ) + ((50483.404428498038105 : ℝ) + ((50485.784307340405519 : ℝ) + ((50309.288254097235846 : ℝ) + ((49524.429796658935789 : ℝ) + (49222.614186947134417 : ℝ)))))))))))))))))))) ≤ (1001139.598444 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
