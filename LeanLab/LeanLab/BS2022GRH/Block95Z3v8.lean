import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB95AZ3v8
import LeanLab.BS2022GRH.ChunksB95BZ3v8
import LeanLab.BS2022GRH.ChunksB95CZ3v8
import LeanLab.BS2022GRH.ChunksB95DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_95_z3v8 : (1000535.845344 : ℝ) ≤
    ∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 95000000 96000000).filter Nat.Prime, log (p : ℝ)) ≤ 1000535.845345 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95000000) (b := 95050000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95050000) (b := 95100000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95100000) (b := 95150000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95150000) (b := 95200000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95200000) (b := 95250000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95250000) (b := 95300000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95300000) (b := 95350000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95350000) (b := 95400000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95400000) (b := 95450000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95450000) (b := 95500000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95500000) (b := 95550000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95550000) (b := 95600000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95600000) (b := 95650000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95650000) (b := 95700000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95700000) (b := 95750000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95750000) (b := 95800000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95800000) (b := 95850000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95850000) (b := 95900000) (c := 96000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 95900000) (b := 95950000) (c := 96000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_95_0_z3v8).1) (add_le_add ((win_95_1_z3v8).1) (add_le_add ((win_95_2_z3v8).1) (add_le_add ((win_95_3_z3v8).1) (add_le_add ((win_95_4_z3v8).1) (add_le_add ((win_95_5_z3v8).1) (add_le_add ((win_95_6_z3v8).1) (add_le_add ((win_95_7_z3v8).1) (add_le_add ((win_95_8_z3v8).1) (add_le_add ((win_95_9_z3v8).1) (add_le_add ((win_95_10_z3v8).1) (add_le_add ((win_95_11_z3v8).1) (add_le_add ((win_95_12_z3v8).1) (add_le_add ((win_95_13_z3v8).1) (add_le_add ((win_95_14_z3v8).1) (add_le_add ((win_95_15_z3v8).1) (add_le_add ((win_95_16_z3v8).1) (add_le_add ((win_95_17_z3v8).1) (add_le_add ((win_95_18_z3v8).1) ((win_95_19_z3v8).1))))))))))))))))))))
    have hc : (1000535.845344 : ℝ) ≤ ((49616.424525956140169 : ℝ) + ((49489.252619077613143 : ℝ) + ((50060.164562743321069 : ℝ) + ((50098.343233496274467 : ℝ) + ((50209.997641492117630 : ℝ) + ((49843.994505594063682 : ℝ) + ((49974.023438262421532 : ℝ) + ((49975.461659335970877 : ℝ) + ((50436.220347486687035 : ℝ) + ((50345.780760240697493 : ℝ) + ((50714.716949326612621 : ℝ) + ((49374.755785799130350 : ℝ) + ((49449.665961521854188 : ℝ) + ((50149.378945750263267 : ℝ) + ((48956.303371244293073 : ℝ) + ((50188.986845443424536 : ℝ) + ((50429.328993478644765 : ℝ) + ((50338.861272159071956 : ℝ) + ((49935.946637453554915 : ℝ) + (50948.237289137152044 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_95_0_z3v8).2) (add_le_add ((win_95_1_z3v8).2) (add_le_add ((win_95_2_z3v8).2) (add_le_add ((win_95_3_z3v8).2) (add_le_add ((win_95_4_z3v8).2) (add_le_add ((win_95_5_z3v8).2) (add_le_add ((win_95_6_z3v8).2) (add_le_add ((win_95_7_z3v8).2) (add_le_add ((win_95_8_z3v8).2) (add_le_add ((win_95_9_z3v8).2) (add_le_add ((win_95_10_z3v8).2) (add_le_add ((win_95_11_z3v8).2) (add_le_add ((win_95_12_z3v8).2) (add_le_add ((win_95_13_z3v8).2) (add_le_add ((win_95_14_z3v8).2) (add_le_add ((win_95_15_z3v8).2) (add_le_add ((win_95_16_z3v8).2) (add_le_add ((win_95_17_z3v8).2) (add_le_add ((win_95_18_z3v8).2) ((win_95_19_z3v8).2))))))))))))))))))))
    have hc : ((49616.424525956142252 : ℝ) + ((49489.252619077615221 : ℝ) + ((50060.164562743323171 : ℝ) + ((50098.343233496276571 : ℝ) + ((50209.997641492119738 : ℝ) + ((49843.994505594065775 : ℝ) + ((49974.023438262423630 : ℝ) + ((49975.461659335972975 : ℝ) + ((50436.220347486689153 : ℝ) + ((50345.780760240699607 : ℝ) + ((50714.716949326614750 : ℝ) + ((49374.755785799132422 : ℝ) + ((49449.665961521856263 : ℝ) + ((50149.378945750265372 : ℝ) + ((48956.303371244295128 : ℝ) + ((50188.986845443426643 : ℝ) + ((50429.328993478646882 : ℝ) + ((50338.861272159074069 : ℝ) + ((49935.946637453557010 : ℝ) + (50948.237289137154182 : ℝ)))))))))))))))))))) ≤ (1000535.845345 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
