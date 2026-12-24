import LeanLab.BS2022GRH.SchoenfeldThetaWinZ3v8
import LeanLab.BS2022GRH.ChunksB2AZ3v8
import LeanLab.BS2022GRH.ChunksB2BZ3v8
import LeanLab.BS2022GRH.ChunksB2CZ3v8
import LeanLab.BS2022GRH.ChunksB2DZ3v8
import LeanLab.BS2022GRH.ChunksB2EZ3v8

namespace LeanLab.BS2022GRH.SchoenfeldXiBlocksS76

open Finset Real

theorem thetaBlock_2_z3v8 : (999519.808314 : ℝ) ≤
    ∑ p ∈ (Ico 2000000 3000000).filter Nat.Prime, log (p : ℝ) ∧
    (∑ p ∈ (Ico 2000000 3000000).filter Nat.Prime, log (p : ℝ)) ≤ 999519.808315 := by
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2000000) (b := 2050000) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2050000) (b := 2100000) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2100000) (b := 2150000) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2150000) (b := 2200000) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2200000) (b := 2222222) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2222222) (b := 2272222) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2272222) (b := 2322222) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2322222) (b := 2372222) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2372222) (b := 2422222) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2422222) (b := 2469135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2469135) (b := 2519135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2519135) (b := 2569135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2569135) (b := 2619135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2619135) (b := 2669135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2669135) (b := 2719135) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2719135) (b := 2743483) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2743483) (b := 2793483) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2793483) (b := 2843483) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2843483) (b := 2893483) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2893483) (b := 2943483) (c := 3000000) (by decide) (by decide)]
  rw [← sum_filter_Ico_add_z3v8 (f := fun p : ℕ => log (p : ℝ)) (q := Nat.Prime) (a := 2943483) (b := 2993483) (c := 3000000) (by decide) (by decide)]
  constructor
  · have hLo := (add_le_add ((win_2_0_z3v8).1) (add_le_add ((win_2_1_z3v8).1) (add_le_add ((win_2_2_z3v8).1) (add_le_add ((win_2_3_z3v8).1) (add_le_add ((win_2_4_z3v8).1) (add_le_add ((win_2_5_z3v8).1) (add_le_add ((win_2_6_z3v8).1) (add_le_add ((win_2_7_z3v8).1) (add_le_add ((win_2_8_z3v8).1) (add_le_add ((win_2_9_z3v8).1) (add_le_add ((win_2_10_z3v8).1) (add_le_add ((win_2_11_z3v8).1) (add_le_add ((win_2_12_z3v8).1) (add_le_add ((win_2_13_z3v8).1) (add_le_add ((win_2_14_z3v8).1) (add_le_add ((win_2_15_z3v8).1) (add_le_add ((win_2_16_z3v8).1) (add_le_add ((win_2_17_z3v8).1) (add_le_add ((win_2_18_z3v8).1) (add_le_add ((win_2_19_z3v8).1) (add_le_add ((win_2_20_z3v8).1) ((win_2_21_z3v8).1))))))))))))))))))))))
    have hc : (999519.808314 : ℝ) ≤ ((50082.789026100748838 : ℝ) + ((49788.897299635823240 : ℝ) + ((50190.986200564215865 : ℝ) + ((49789.279208527012202 : ℝ) + ((21957.191341972802222 : ℝ) + ((50778.799299451874505 : ℝ) + ((49317.019384962495735 : ℝ) + ((49727.005591255385929 : ℝ) + ((50106.908996157186099 : ℝ) + ((46718.449139069251610 : ℝ) + ((49829.663444455497554 : ℝ) + ((50103.229447062908871 : ℝ) + ((50272.679236048631678 : ℝ) + ((50145.622438381214207 : ℝ) + ((50401.882622351003058 : ℝ) + ((23786.655751380458506 : ℝ) + ((49752.567974019119115 : ℝ) + ((51015.615326506830949 : ℝ) + ((49410.657823747617941 : ℝ) + ((49646.571329889097503 : ℝ) + ((50031.206182860959530 : ℝ) + (6666.131249982029894 : ℝ)))))))))))))))))))))) := by norm_num
    exact le_trans hc hLo
  · have hHi := (add_le_add ((win_2_0_z3v8).2) (add_le_add ((win_2_1_z3v8).2) (add_le_add ((win_2_2_z3v8).2) (add_le_add ((win_2_3_z3v8).2) (add_le_add ((win_2_4_z3v8).2) (add_le_add ((win_2_5_z3v8).2) (add_le_add ((win_2_6_z3v8).2) (add_le_add ((win_2_7_z3v8).2) (add_le_add ((win_2_8_z3v8).2) (add_le_add ((win_2_9_z3v8).2) (add_le_add ((win_2_10_z3v8).2) (add_le_add ((win_2_11_z3v8).2) (add_le_add ((win_2_12_z3v8).2) (add_le_add ((win_2_13_z3v8).2) (add_le_add ((win_2_14_z3v8).2) (add_le_add ((win_2_15_z3v8).2) (add_le_add ((win_2_16_z3v8).2) (add_le_add ((win_2_17_z3v8).2) (add_le_add ((win_2_18_z3v8).2) (add_le_add ((win_2_19_z3v8).2) (add_le_add ((win_2_20_z3v8).2) ((win_2_21_z3v8).2))))))))))))))))))))))
    have hc : ((50082.789026100751074 : ℝ) + ((49788.897299635825384 : ℝ) + ((50190.986200564218022 : ℝ) + ((49789.279208527014339 : ℝ) + ((21957.191341972803164 : ℝ) + ((50778.799299451876756 : ℝ) + ((49317.019384962497846 : ℝ) + ((49727.005591255388052 : ℝ) + ((50106.908996157188235 : ℝ) + ((46718.449139069253599 : ℝ) + ((49829.663444455499748 : ℝ) + ((50103.229447062911001 : ℝ) + ((50272.679236048633810 : ℝ) + ((50145.622438381216330 : ℝ) + ((50401.882622351005190 : ℝ) + ((23786.655751380459512 : ℝ) + ((49752.567974019121221 : ℝ) + ((51015.615326506833101 : ℝ) + ((49410.657823747620023 : ℝ) + ((49646.571329889099592 : ℝ) + ((50031.206182860961632 : ℝ) + (6666.131249982030174 : ℝ)))))))))))))))))))))) ≤ (999519.808315 : ℝ) := by norm_num
    exact le_trans hHi hc

end LeanLab.BS2022GRH.SchoenfeldXiBlocksS76
