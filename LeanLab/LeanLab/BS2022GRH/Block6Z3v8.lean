import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB6AZ3v8
import LeanLab.BS2022GRH.ChunksB6BZ3v8
import LeanLab.BS2022GRH.ChunksB6CZ3v8
import LeanLab.BS2022GRH.ChunksB6DZ3v8
import LeanLab.BS2022GRH.ChunksB6EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_6_z3v8 : (1000768.206536 : ℝ) ≤
    ∑ p ∈ (Ico 6000000 7000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 6000000 7000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000768.206537 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6000000) (b := 6050000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6050000) (b := 6100000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6100000) (b := 6150000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6150000) (b := 6200000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6200000) (b := 6250000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6250000) (b := 6300000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6300000) (b := 6350000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6350000) (b := 6400000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6400000) (b := 6450000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6450000) (b := 6500000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6500000) (b := 6550000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6550000) (b := 6600000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6600000) (b := 6650000) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6650000) (b := 6666666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6666666) (b := 6716666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6716666) (b := 6766666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6766666) (b := 6816666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6816666) (b := 6866666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6866666) (b := 6916666) (c := 7000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 6916666) (b := 6966666) (c := 7000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_6_0_z3v8).1) (add_le_add ((win_6_1_z3v8).1) (add_le_add ((win_6_2_z3v8).1) (add_le_add ((win_6_3_z3v8).1) (add_le_add ((win_6_4_z3v8).1) (add_le_add ((win_6_5_z3v8).1) (add_le_add ((win_6_6_z3v8).1) (add_le_add ((win_6_7_z3v8).1) (add_le_add ((win_6_8_z3v8).1) (add_le_add ((win_6_9_z3v8).1) (add_le_add ((win_6_10_z3v8).1) (add_le_add ((win_6_11_z3v8).1) (add_le_add ((win_6_12_z3v8).1) (add_le_add ((win_6_13_z3v8).1) (add_le_add ((win_6_14_z3v8).1) (add_le_add ((win_6_15_z3v8).1) (add_le_add ((win_6_16_z3v8).1) (add_le_add ((win_6_17_z3v8).1) (add_le_add ((win_6_18_z3v8).1) (add_le_add ((win_6_19_z3v8).1) ((win_6_20_z3v8).1)))))))))))))))))))))
    have hc : (1000768.206536 : ℝ) ≤ ((49815.888456484610146 : ℝ) + ((50076.689721242516271 : ℝ) + ((50056.091920188395666 : ℝ) + ((50019.602045028870998 : ℝ) + ((49560.462953635963082 : ℝ) + ((50978.879909008809773 : ℝ) + ((49986.713196361702546 : ℝ) + ((49275.557155351379004 : ℝ) + ((49409.778668105255884 : ℝ) + ((50108.573521504242689 : ℝ) + ((50180.258334848116550 : ℝ) + ((50298.910603074706976 : ℝ) + ((49914.724956230252949 : ℝ) + ((16402.687420627949058 : ℝ) + ((50339.632506571410291 : ℝ) + ((50206.145778480826462 : ℝ) + ((49757.861193760944182 : ℝ) + ((50662.440734219857168 : ℝ) + ((49898.447283062663127 : ℝ) + ((50646.062353712283198 : ℝ) + (33172.797825069903747 : ℝ))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_6_0_z3v8).2) (add_le_add ((win_6_1_z3v8).2) (add_le_add ((win_6_2_z3v8).2) (add_le_add ((win_6_3_z3v8).2) (add_le_add ((win_6_4_z3v8).2) (add_le_add ((win_6_5_z3v8).2) (add_le_add ((win_6_6_z3v8).2) (add_le_add ((win_6_7_z3v8).2) (add_le_add ((win_6_8_z3v8).2) (add_le_add ((win_6_9_z3v8).2) (add_le_add ((win_6_10_z3v8).2) (add_le_add ((win_6_11_z3v8).2) (add_le_add ((win_6_12_z3v8).2) (add_le_add ((win_6_13_z3v8).2) (add_le_add ((win_6_14_z3v8).2) (add_le_add ((win_6_15_z3v8).2) (add_le_add ((win_6_16_z3v8).2) (add_le_add ((win_6_17_z3v8).2) (add_le_add ((win_6_18_z3v8).2) (add_le_add ((win_6_19_z3v8).2) ((win_6_20_z3v8).2)))))))))))))))))))))
    have hc : ((49815.888456484612308 : ℝ) + ((50076.689721242518390 : ℝ) + ((50056.091920188397769 : ℝ) + ((50019.602045028873096 : ℝ) + ((49560.462953635965158 : ℝ) + ((50978.879909008811907 : ℝ) + ((49986.713196361704637 : ℝ) + ((49275.557155351381065 : ℝ) + ((49409.778668105257950 : ℝ) + ((50108.573521504244782 : ℝ) + ((50180.258334848118646 : ℝ) + ((50298.910603074709076 : ℝ) + ((49914.724956230255032 : ℝ) + ((16402.687420627949742 : ℝ) + ((50339.632506571412390 : ℝ) + ((50206.145778480828555 : ℝ) + ((49757.861193760946255 : ℝ) + ((50662.440734219859278 : ℝ) + ((49898.447283062665204 : ℝ) + ((50646.062353712285304 : ℝ) + (33172.797825069905127 : ℝ))))))))))))))))))))) ≤ (1000768.206537 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
