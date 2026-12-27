import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB71AZ3v8
import LeanLab.BS2022GRH.ChunksB71BZ3v8
import LeanLab.BS2022GRH.ChunksB71CZ3v8
import LeanLab.BS2022GRH.ChunksB71DZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_71_z3v8 : (999839.751854 : ℝ) ≤
    ∑ p ∈ (Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 71000000 72000000).filter Nat.Prime, log (p : ℝ)) ≤ 999839.751855 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71000000) (b := 71050000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71050000) (b := 71100000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71100000) (b := 71150000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71150000) (b := 71200000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71200000) (b := 71250000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71250000) (b := 71300000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71300000) (b := 71350000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71350000) (b := 71400000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71400000) (b := 71450000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71450000) (b := 71500000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71500000) (b := 71550000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71550000) (b := 71600000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71600000) (b := 71650000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71650000) (b := 71700000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71700000) (b := 71750000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71750000) (b := 71800000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71800000) (b := 71850000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71850000) (b := 71900000) (c := 72000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 71900000) (b := 71950000) (c := 72000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_71_0_z3v8).1) (add_le_add ((win_71_1_z3v8).1) (add_le_add ((win_71_2_z3v8).1) (add_le_add ((win_71_3_z3v8).1) (add_le_add ((win_71_4_z3v8).1) (add_le_add ((win_71_5_z3v8).1) (add_le_add ((win_71_6_z3v8).1) (add_le_add ((win_71_7_z3v8).1) (add_le_add ((win_71_8_z3v8).1) (add_le_add ((win_71_9_z3v8).1) (add_le_add ((win_71_10_z3v8).1) (add_le_add ((win_71_11_z3v8).1) (add_le_add ((win_71_12_z3v8).1) (add_le_add ((win_71_13_z3v8).1) (add_le_add ((win_71_14_z3v8).1) (add_le_add ((win_71_15_z3v8).1) (add_le_add ((win_71_16_z3v8).1) (add_le_add ((win_71_17_z3v8).1) (add_le_add ((win_71_18_z3v8).1) ((win_71_19_z3v8).1))))))))))))))))))))
    have hc : (999839.751854 : ℝ) ≤ ((49480.958949005372512 : ℝ) + ((50639.968637579809940 : ℝ) + ((50750.430232798972183 : ℝ) + ((48835.852337246381389 : ℝ) + ((50284.239470969296177 : ℝ) + ((50105.374861029210761 : ℝ) + ((49619.085038848583632 : ℝ) + ((49765.667647318757288 : ℝ) + ((51630.266150298773002 : ℝ) + ((49932.281233473515986 : ℝ) + ((50404.446918360151899 : ℝ) + ((50478.749738434073211 : ℝ) + ((50010.430336612072078 : ℝ) + ((49741.046726224840491 : ℝ) + ((49652.536947655001553 : ℝ) + ((48352.029727969659048 : ℝ) + ((50633.191203686208617 : ℝ) + ((49947.700659171364743 : ℝ) + ((50130.526119448602857 : ℝ) + (49444.968918573848939 : ℝ)))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_71_0_z3v8).2) (add_le_add ((win_71_1_z3v8).2) (add_le_add ((win_71_2_z3v8).2) (add_le_add ((win_71_3_z3v8).2) (add_le_add ((win_71_4_z3v8).2) (add_le_add ((win_71_5_z3v8).2) (add_le_add ((win_71_6_z3v8).2) (add_le_add ((win_71_7_z3v8).2) (add_le_add ((win_71_8_z3v8).2) (add_le_add ((win_71_9_z3v8).2) (add_le_add ((win_71_10_z3v8).2) (add_le_add ((win_71_11_z3v8).2) (add_le_add ((win_71_12_z3v8).2) (add_le_add ((win_71_13_z3v8).2) (add_le_add ((win_71_14_z3v8).2) (add_le_add ((win_71_15_z3v8).2) (add_le_add ((win_71_16_z3v8).2) (add_le_add ((win_71_17_z3v8).2) (add_le_add ((win_71_18_z3v8).2) ((win_71_19_z3v8).2))))))))))))))))))))
    have hc : ((49480.958949005374623 : ℝ) + ((50639.968637579812100 : ℝ) + ((50750.430232798974348 : ℝ) + ((48835.852337246383472 : ℝ) + ((50284.239470969298322 : ℝ) + ((50105.374861029212898 : ℝ) + ((49619.085038848585749 : ℝ) + ((49765.667647318759411 : ℝ) + ((51630.266150298775204 : ℝ) + ((49932.281233473518115 : ℝ) + ((50404.446918360154049 : ℝ) + ((50478.749738434075364 : ℝ) + ((50010.430336612074211 : ℝ) + ((49741.046726224842612 : ℝ) + ((49652.536947655003670 : ℝ) + ((48352.029727969661110 : ℝ) + ((50633.191203686210776 : ℝ) + ((49947.700659171366873 : ℝ) + ((50130.526119448604995 : ℝ) + (49444.968918573851047 : ℝ)))))))))))))))))))) ≤ (999839.751855 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
