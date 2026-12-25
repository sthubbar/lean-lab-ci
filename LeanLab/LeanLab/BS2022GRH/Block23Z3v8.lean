import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB23AZ3v8
import LeanLab.BS2022GRH.ChunksB23BZ3v8
import LeanLab.BS2022GRH.ChunksB23CZ3v8
import LeanLab.BS2022GRH.ChunksB23DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_23_z3v8 : (999692.131078 : ℝ) ≤
    ∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 23000000 24000000).filter Nat.Prime, log (p : ℝ)) ≤ 999692.131079 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23000000) (b := 23050000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23050000) (b := 23100000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23100000) (b := 23150000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23150000) (b := 23200000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23200000) (b := 23250000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23250000) (b := 23300000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23300000) (b := 23350000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23350000) (b := 23400000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23400000) (b := 23450000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23450000) (b := 23500000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23500000) (b := 23550000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23550000) (b := 23600000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23600000) (b := 23650000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23650000) (b := 23700000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23700000) (b := 23750000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23750000) (b := 23800000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23800000) (b := 23850000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23850000) (b := 23900000) (c := 24000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 23900000) (b := 23950000) (c := 24000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_23_0_z3v8).1) (add_le_add ((win_23_1_z3v8).1) (add_le_add ((win_23_2_z3v8).1) (add_le_add ((win_23_3_z3v8).1) (add_le_add ((win_23_4_z3v8).1) (add_le_add ((win_23_5_z3v8).1) (add_le_add ((win_23_6_z3v8).1) (add_le_add ((win_23_7_z3v8).1) (add_le_add ((win_23_8_z3v8).1) (add_le_add ((win_23_9_z3v8).1) (add_le_add ((win_23_10_z3v8).1) (add_le_add ((win_23_11_z3v8).1) (add_le_add ((win_23_12_z3v8).1) (add_le_add ((win_23_13_z3v8).1) (add_le_add ((win_23_14_z3v8).1) (add_le_add ((win_23_15_z3v8).1) (add_le_add ((win_23_16_z3v8).1) (add_le_add ((win_23_17_z3v8).1) (add_le_add ((win_23_18_z3v8).1) ((win_23_19_z3v8).1))))))))))))))))))))
    have hc : (999692.131078 : ℝ) ≤ ((50822.339069786592486 : ℝ) + ((49591.201342873415304 : ℝ) + ((49563.628779920972112 : ℝ) + ((50061.682549261727113 : ℝ) + ((49711.926869695094644 : ℝ) + ((50634.216358367563004 : ℝ) + ((50012.892245046909068 : ℝ) + ((49866.471316953547853 : ℝ) + ((49804.952514529017628 : ℝ) + ((50473.060268988169918 : ℝ) + ((50106.032778934305382 : ℝ) + ((49670.917385133538735 : ℝ) + ((49609.163752219370929 : ℝ) + ((50566.210879980601198 : ℝ) + ((49230.951053389799729 : ℝ) + ((49967.345887787410172 : ℝ) + ((49311.035836044958563 : ℝ) + ((50404.418587924986792 : ℝ) + ((50444.579503018834542 : ℝ) + (49839.104099052842193 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_23_0_z3v8).2) (add_le_add ((win_23_1_z3v8).2) (add_le_add ((win_23_2_z3v8).2) (add_le_add ((win_23_3_z3v8).2) (add_le_add ((win_23_4_z3v8).2) (add_le_add ((win_23_5_z3v8).2) (add_le_add ((win_23_6_z3v8).2) (add_le_add ((win_23_7_z3v8).2) (add_le_add ((win_23_8_z3v8).2) (add_le_add ((win_23_9_z3v8).2) (add_le_add ((win_23_10_z3v8).2) (add_le_add ((win_23_11_z3v8).2) (add_le_add ((win_23_12_z3v8).2) (add_le_add ((win_23_13_z3v8).2) (add_le_add ((win_23_14_z3v8).2) (add_le_add ((win_23_15_z3v8).2) (add_le_add ((win_23_16_z3v8).2) (add_le_add ((win_23_17_z3v8).2) (add_le_add ((win_23_18_z3v8).2) ((win_23_19_z3v8).2))))))))))))))))))))
    have hc : ((50822.339069786594624 : ℝ) + ((49591.201342873417391 : ℝ) + ((49563.628779920974198 : ℝ) + ((50061.682549261729219 : ℝ) + ((49711.926869695096735 : ℝ) + ((50634.216358367565133 : ℝ) + ((50012.892245046911171 : ℝ) + ((49866.471316953549950 : ℝ) + ((49804.952514529019721 : ℝ) + ((50473.060268988172039 : ℝ) + ((50106.032778934307488 : ℝ) + ((49670.917385133540822 : ℝ) + ((49609.163752219373013 : ℝ) + ((50566.210879980603322 : ℝ) + ((49230.951053389801797 : ℝ) + ((49967.345887787412271 : ℝ) + ((49311.035836044960633 : ℝ) + ((50404.418587924988908 : ℝ) + ((50444.579503018836660 : ℝ) + (49839.104099052844286 : ℝ)))))))))))))))))))) ≤ (999692.131079 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
