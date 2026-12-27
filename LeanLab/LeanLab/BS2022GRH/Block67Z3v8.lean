import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB67AZ3v8
import LeanLab.BS2022GRH.ChunksB67BZ3v8
import LeanLab.BS2022GRH.ChunksB67CZ3v8
import LeanLab.BS2022GRH.ChunksB67DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_67_z3v8 : (1001885.521931 : ℝ) ≤
    ∑ p ∈ (Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 67000000 68000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001885.521932 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67000000) (b := 67050000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67050000) (b := 67100000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67100000) (b := 67150000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67150000) (b := 67200000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67200000) (b := 67250000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67250000) (b := 67300000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67300000) (b := 67350000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67350000) (b := 67400000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67400000) (b := 67450000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67450000) (b := 67500000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67500000) (b := 67550000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67550000) (b := 67600000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67600000) (b := 67650000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67650000) (b := 67700000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67700000) (b := 67750000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67750000) (b := 67800000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67800000) (b := 67850000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67850000) (b := 67900000) (c := 68000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 67900000) (b := 67950000) (c := 68000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_67_0_z3v8).1) (add_le_add ((win_67_1_z3v8).1) (add_le_add ((win_67_2_z3v8).1) (add_le_add ((win_67_3_z3v8).1) (add_le_add ((win_67_4_z3v8).1) (add_le_add ((win_67_5_z3v8).1) (add_le_add ((win_67_6_z3v8).1) (add_le_add ((win_67_7_z3v8).1) (add_le_add ((win_67_8_z3v8).1) (add_le_add ((win_67_9_z3v8).1) (add_le_add ((win_67_10_z3v8).1) (add_le_add ((win_67_11_z3v8).1) (add_le_add ((win_67_12_z3v8).1) (add_le_add ((win_67_13_z3v8).1) (add_le_add ((win_67_14_z3v8).1) (add_le_add ((win_67_15_z3v8).1) (add_le_add ((win_67_16_z3v8).1) (add_le_add ((win_67_17_z3v8).1) (add_le_add ((win_67_18_z3v8).1) ((win_67_19_z3v8).1))))))))))))))))))))
    have hc : (1001885.521931 : ℝ) ≤ ((49989.087471346557198 : ℝ) + ((49648.748028754739536 : ℝ) + ((49182.206102444396602 : ℝ) + ((50391.773289708809054 : ℝ) + ((50447.924795721582609 : ℝ) + ((50630.256989381871886 : ℝ) + ((49857.247225050921566 : ℝ) + ((50490.218510811071010 : ℝ) + ((50203.872646754432880 : ℝ) + ((50674.643131492617486 : ℝ) + ((49739.275242702137690 : ℝ) + ((50606.696963096116323 : ℝ) + ((49490.954677518541484 : ℝ) + ((49907.667351622089915 : ℝ) + ((50955.513486330279367 : ℝ) + ((49010.177063257620459 : ℝ) + ((49967.893484369688179 : ℝ) + ((50150.263571601924915 : ℝ) + ((50440.851566985392270 : ℝ) + (50100.250332460307923 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_67_0_z3v8).2) (add_le_add ((win_67_1_z3v8).2) (add_le_add ((win_67_2_z3v8).2) (add_le_add ((win_67_3_z3v8).2) (add_le_add ((win_67_4_z3v8).2) (add_le_add ((win_67_5_z3v8).2) (add_le_add ((win_67_6_z3v8).2) (add_le_add ((win_67_7_z3v8).2) (add_le_add ((win_67_8_z3v8).2) (add_le_add ((win_67_9_z3v8).2) (add_le_add ((win_67_10_z3v8).2) (add_le_add ((win_67_11_z3v8).2) (add_le_add ((win_67_12_z3v8).2) (add_le_add ((win_67_13_z3v8).2) (add_le_add ((win_67_14_z3v8).2) (add_le_add ((win_67_15_z3v8).2) (add_le_add ((win_67_16_z3v8).2) (add_le_add ((win_67_17_z3v8).2) (add_le_add ((win_67_18_z3v8).2) ((win_67_19_z3v8).2))))))))))))))))))))
    have hc : ((49989.087471346559338 : ℝ) + ((49648.748028754741661 : ℝ) + ((49182.206102444398707 : ℝ) + ((50391.773289708811211 : ℝ) + ((50447.924795721584768 : ℝ) + ((50630.256989381874052 : ℝ) + ((49857.247225050923700 : ℝ) + ((50490.218510811073171 : ℝ) + ((50203.872646754435028 : ℝ) + ((50674.643131492619654 : ℝ) + ((49739.275242702139818 : ℝ) + ((50606.696963096118489 : ℝ) + ((49490.954677518543602 : ℝ) + ((49907.667351622092050 : ℝ) + ((50955.513486330281547 : ℝ) + ((49010.177063257622555 : ℝ) + ((49967.893484369690316 : ℝ) + ((50150.263571601927060 : ℝ) + ((50440.851566985394427 : ℝ) + (50100.250332460310066 : ℝ)))))))))))))))))))) ≤ (1001885.521932 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
