import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB80AZ3v8
import LeanLab.BS2022GRH.ChunksB80BZ3v8
import LeanLab.BS2022GRH.ChunksB80CZ3v8
import LeanLab.BS2022GRH.ChunksB80DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_80_z3v8 : (1001698.698834 : ℝ) ≤
    ∑ p ∈ (Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 80000000 81000000).filter Nat.Prime, log (p : ℝ)) ≤ 1001698.698835 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80000000) (b := 80050000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80050000) (b := 80100000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80100000) (b := 80150000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80150000) (b := 80200000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80200000) (b := 80250000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80250000) (b := 80300000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80300000) (b := 80350000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80350000) (b := 80400000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80400000) (b := 80450000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80450000) (b := 80500000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80500000) (b := 80550000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80550000) (b := 80600000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80600000) (b := 80650000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80650000) (b := 80700000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80700000) (b := 80750000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80750000) (b := 80800000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80800000) (b := 80850000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80850000) (b := 80900000) (c := 81000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 80900000) (b := 80950000) (c := 81000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_80_0_z3v8).1) (add_le_add ((win_80_1_z3v8).1) (add_le_add ((win_80_2_z3v8).1) (add_le_add ((win_80_3_z3v8).1) (add_le_add ((win_80_4_z3v8).1) (add_le_add ((win_80_5_z3v8).1) (add_le_add ((win_80_6_z3v8).1) (add_le_add ((win_80_7_z3v8).1) (add_le_add ((win_80_8_z3v8).1) (add_le_add ((win_80_9_z3v8).1) (add_le_add ((win_80_10_z3v8).1) (add_le_add ((win_80_11_z3v8).1) (add_le_add ((win_80_12_z3v8).1) (add_le_add ((win_80_13_z3v8).1) (add_le_add ((win_80_14_z3v8).1) (add_le_add ((win_80_15_z3v8).1) (add_le_add ((win_80_16_z3v8).1) (add_le_add ((win_80_17_z3v8).1) (add_le_add ((win_80_18_z3v8).1) ((win_80_19_z3v8).1))))))))))))))))))))
    have hc : (1001698.698834 : ℝ) ≤ ((49370.779739237538318 : ℝ) + ((50646.364769900813543 : ℝ) + ((49683.535627820039545 : ℝ) + ((49266.642830967044436 : ℝ) + ((50633.368417568741908 : ℝ) + ((50944.514072200200078 : ℝ) + ((49763.150843275402687 : ℝ) + ((49874.072668413017186 : ℝ) + ((50276.225403414277284 : ℝ) + ((50514.590947781155450 : ℝ) + ((49460.473734299581347 : ℝ) + ((49826.256770071439408 : ℝ) + ((49882.578622916039091 : ℝ) + ((50102.750037315125462 : ℝ) + ((49885.978205066104337 : ℝ) + ((50816.229405934693788 : ℝ) + ((49980.410015586071680 : ℝ) + ((50582.970223927529981 : ℝ) + ((49910.962441070991746 : ℝ) + (50276.844057698811188 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_80_0_z3v8).2) (add_le_add ((win_80_1_z3v8).2) (add_le_add ((win_80_2_z3v8).2) (add_le_add ((win_80_3_z3v8).2) (add_le_add ((win_80_4_z3v8).2) (add_le_add ((win_80_5_z3v8).2) (add_le_add ((win_80_6_z3v8).2) (add_le_add ((win_80_7_z3v8).2) (add_le_add ((win_80_8_z3v8).2) (add_le_add ((win_80_9_z3v8).2) (add_le_add ((win_80_10_z3v8).2) (add_le_add ((win_80_11_z3v8).2) (add_le_add ((win_80_12_z3v8).2) (add_le_add ((win_80_13_z3v8).2) (add_le_add ((win_80_14_z3v8).2) (add_le_add ((win_80_15_z3v8).2) (add_le_add ((win_80_16_z3v8).2) (add_le_add ((win_80_17_z3v8).2) (add_le_add ((win_80_18_z3v8).2) ((win_80_19_z3v8).2))))))))))))))))))))
    have hc : ((49370.779739237540411 : ℝ) + ((50646.364769900815690 : ℝ) + ((49683.535627820041650 : ℝ) + ((49266.642830967046524 : ℝ) + ((50633.368417568744054 : ℝ) + ((50944.514072200202237 : ℝ) + ((49763.150843275404796 : ℝ) + ((49874.072668413019299 : ℝ) + ((50276.225403414279415 : ℝ) + ((50514.590947781157590 : ℝ) + ((49460.473734299583442 : ℝ) + ((49826.256770071441519 : ℝ) + ((49882.578622916041204 : ℝ) + ((50102.750037315127585 : ℝ) + ((49885.978205066106451 : ℝ) + ((50816.229405934695941 : ℝ) + ((49980.410015586073797 : ℝ) + ((50582.970223927532124 : ℝ) + ((49910.962441070993860 : ℝ) + (50276.844057698813317 : ℝ)))))))))))))))))))) ≤ (1001698.698835 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
